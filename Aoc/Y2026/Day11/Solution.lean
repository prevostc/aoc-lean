import Aoc.Lib.Runner

/-! https://adventofcode.com/2026/day/11

* The text is read straight from its bytes, skipping the words that carry no information.
* Every value `acc` is stored as the natural number `acc + bias`, where `bias` is larger than
  anything the program can reach. Lean keeps naturals below 2⁶³ unboxed, whereas integers beyond
  32 bits are heap-allocated bignums.
* Part 2 meets in the middle. Going backwards from 2026, the set of values that reach it is a
  union of intervals, small for most of the program but doubling on its first instructions. So
  the backward walk stops `split` instructions from the top, and those are run forwards on whole
  intervals of starting values: each resulting piece is counted by binary search. -/

namespace Aoc.Y2026.Day11

/-! # Reading -/

inductive Kind | always | less | greater

/-- One line: `acc = x - acc` if `flip`, else `acc = acc + x`, with its condition on `y`.
`x` and `y` are kept as a sign and a magnitude. -/
structure Line where
  flip : Bool
  xNeg : Bool
  x : Nat
  kind : Kind
  yNeg : Bool
  y : Nat

def peek (b : ByteArray) (i : Nat) : UInt8 := if h : i < b.size then b[i] else 0

/-- Reads the digits from position `i`: their value (after `acc`) and where they stop. -/
def readNat (b : ByteArray) (i acc : Nat) : Nat × Nat :=
  if h : i < b.size then
    let d := b[i] - 48
    if d < 10 then readNat b (i + 1) (acc * 10 + d.toNat) else (acc, i)
  else (acc, i)
termination_by b.size - i

structure Number where
  neg : Bool
  mag : Nat
  stop : Nat

@[inline] def readNumber (b : ByteArray) (i : Nat) : Number :=
  if peek b i == 45 then
    let r := readNat b (i + 1) 0
    ⟨true, r.1, r.2⟩
  else
    let r := readNat b i 0
    ⟨false, r.1, r.2⟩

/-- Reads the line starting at `i`: the line and the position right after it. -/
def readLine (b : ByteArray) (i : Nat) : Line × Nat :=
  -- after "acc = " comes either "acc + X" or "X - acc"
  let flip := peek b (i + 6) != 97
  let x := readNumber b (if flip then i + 6 else i + 12)
  let after := if flip then x.stop + 6 else x.stop
  if peek b after == 32 then
    -- " if acc < Y"
    let y := readNumber b (after + 10)
    let kind := if peek b (after + 8) == 60 then Kind.less else Kind.greater
    (⟨flip, x.neg, x.mag, kind, y.neg, y.mag⟩, y.stop)
  else (⟨flip, x.neg, x.mag, .always, false, 0⟩, after)

/-- Reads all the lines from position `i`, skipping empty ones. -/
def readLines (b : ByteArray) (i : Nat) (lines : Array Line) : Array Line :=
  if h : i < b.size then
    if b[i] == 10 then readLines b (i + 1) lines
    else
      let r := readLine b i
      -- `max` only serves to show that the position increases
      readLines b (max r.2 (i + 1)) (lines.push r.1)
  else lines
termination_by b.size - i

def parse (input : String) : List Line := (readLines input.toUTF8 0 #[]).toList

/-! # Biased instructions -/

/-- Bounds every value met when starting from, or arriving at, 2026. -/
def reach (lines : List Line) : Nat := lines.foldl (fun r l => r + l.x) 2026

def biasOf (reach : Nat) : Nat := 4 * reach

/-- An instruction on biased values: it runs on `v` if `t ≤ v` (when `above`) or `v < t`
(otherwise), and then gives `k - v` (when `flip`) or `v + k - bias`. -/
structure Op where
  flip : Bool
  above : Bool
  k : Nat
  t : Nat

@[inline] def compile (bias : Nat) (l : Line) : Op :=
  let base := if l.flip then 2 * bias else bias
  let k := if l.xNeg then base - l.x else base + l.x
  match l.kind with
  | .always => ⟨l.flip, true, k, 0⟩
  | .less => ⟨l.flip, false, k, if l.yNeg then bias - l.y else bias + l.y⟩
  | .greater => ⟨l.flip, true, k, if l.yNeg then bias + 1 - l.y else bias + 1 + l.y⟩

@[inline] def Op.runs (o : Op) (v : Nat) : Bool :=
  if o.above then decide (o.t ≤ v) else decide (v < o.t)

@[inline] def Op.move (bias : Nat) (o : Op) (v : Nat) : Nat :=
  if o.flip then o.k - v else v + o.k - bias

@[inline] def Op.apply (bias : Nat) (o : Op) (v : Nat) : Nat :=
  if o.runs v then o.move bias v else v

/-! # Part 1 -/

def part1 (input : String) : Int :=
  let lines := parse input
  let bias := biasOf (reach lines)
  let v := lines.foldl (fun v l => (compile bias l).apply bias v) (bias + 2026)
  (v : Int) - bias

/-! # Sets of values

A set is the increasing array of its boundaries: `#[a, b, c, d]` is `[a, b) ∪ [c, d)`. So `v`
belongs to it when an odd number of boundaries are `≤ v`. -/

/-- Binary search: the first `i` in `[lo, hi)` where `p i` is false, `p` being true then false. -/
@[specialize] def search (p : Nat → Bool) (lo hi : Nat) : Nat :=
  if h : lo < hi then
    let mid := (lo + hi) / 2
    if p mid then search p (mid + 1) hi else search p lo mid
  else lo
termination_by hi - lo

/-- Pushes `g i`, `g (i + 1)`, …, `g (j - 1)` onto `out`. -/
@[specialize] def pushFromTo (g : Nat → Nat) (i j : Nat) (out : Array Nat) : Array Nat :=
  if h : i < j then pushFromTo g (i + 1) j (out.push (g i)) else out
termination_by j - i

/-- The boundary `x` of a set, as a boundary of the set of values that `o` moves into it. -/
@[inline] def Op.pull (bias : Nat) (o : Op) (x : Nat) : Nat :=
  if o.flip then o.k + 1 - x else x + bias - o.k

/-- The `i`-th boundary, in increasing order, of the set of values that `o` moves into `s`.
(A subtraction reverses the order.) -/
@[inline] def Op.pulled (bias : Nat) (o : Op) (s : Array Nat) (i : Nat) : Nat :=
  o.pull bias s[if o.flip then s.size - 1 - i else i]!

/-- The set whose boundaries are those of `low` below `t` and those of `high` above `t`, where
both are given as `n` increasing boundaries. -/
@[inline] def glue (low high : Nat → Nat) (n t : Nat) : Array Nat :=
  let i := search (fun i => decide (low i < t)) 0 n
  let j := search (fun j => decide (high j ≤ t)) 0 n
  let out := pushFromTo low 0 i (Array.mkEmpty (i + (n - j) + 1))
  -- a boundary at `t`, if membership differs on its two sides
  let out := if i % 2 == j % 2 then out else out.push t
  pushFromTo high j n out

/-- The values that `o` sends into `s`: where it runs, those it moves into `s`; elsewhere,
those of `s`. -/
def undo (bias : Nat) (s : Array Nat) (o : Op) : Array Nat :=
  if o.above then glue (fun i => s[i]!) (o.pulled bias s) s.size o.t
  else glue (o.pulled bias s) (fun i => s[i]!) s.size o.t

/-! # Counting -/

/-- `sums[i]` is the total length of the first `i` intervals of `s`. -/
def prefixSums (s : Array Nat) (i total : Nat) (sums : Array Nat) : Array Nat :=
  if h : 2 * i + 1 < s.size then
    prefixSums s (i + 1) (total + (s[2 * i + 1] - s[2 * i]'(by omega))) (sums.push total)
  else sums.push total
termination_by s.size - 2 * i

/-- The number of elements of the set `s` below `x`. -/
@[inline] def below (s sums : Array Nat) (x : Nat) : Nat :=
  let j := search (fun i => decide (s[i]! ≤ x)) 0 s.size
  if j % 2 == 1 then sums[j / 2]! + (x - s[j - 1]!) else sums[j / 2]!

/-- The number of `v` in `[lo, hi)` that `ops` sends into the set `s`. -/
def count (bias : Nat) (s sums : Array Nat) : List Op → Nat → Nat → Nat
  | [], lo, hi => if lo < hi then below s sums hi - below s sums lo else 0
  | o :: ops, lo, hi =>
    if lo < hi then
      let mid := max lo (min o.t hi)
      -- `[a, b)` is where `o` runs, `[c, d)` where it doesn't
      let a := if o.above then mid else lo
      let b := if o.above then hi else mid
      let c := if o.above then lo else mid
      let d := if o.above then mid else hi
      let ran :=
        if a < b then
          if o.flip then count bias s sums ops (o.k + 1 - b) (o.k + 1 - a)
          else count bias s sums ops (a + o.k - bias) (b + o.k - bias)
        else 0
      ran + count bias s sums ops c d
    else 0

/-! # Part 2 -/

/-- How many instructions, from the top, are run forwards. Any value is correct. -/
def split : Nat := 19

def part2 (input : String) : Int :=
  let lines := parse input
  let r := reach lines
  let bias := biasOf r
  let ops := lines.map (compile bias)
  let target := bias + 2026
  let s := (ops.drop split).foldr (fun o s => undo bias s o) #[target, target + 1]
  let sums := prefixSums s 0 0 (Array.mkEmpty (s.size / 2 + 1))
  Int.ofNat (count bias s sums (ops.take split) (bias - r) (bias + r + 1))

end Aoc.Y2026.Day11

def main : List String → IO UInt32 := Aoc.run Aoc.Y2026.Day11.part1 Aoc.Y2026.Day11.part2

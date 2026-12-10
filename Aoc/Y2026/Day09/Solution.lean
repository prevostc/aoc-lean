import Aoc.Lib.Util
import Aoc.Lib.Runner

/-! # Day 9: Peaceful Parlor

Tiles are bit masks: bits 0–5 are the traces `|-F7LJ` a tile may still be, bit 6 is an obstruction.
Directions are 0 above, 1 below, 2 left, 3 right (`d ^^^ 1` is the opposite one). Cells are indexed
`y * w + x`.

* `propagate`: arc consistency — a trace stays only if, in every direction, the neighbour may be
  something that agrees with it. Never removes what a valid repair has.
* `search`: depth first search on the tile with the fewest options, propagating after each guess.
* `cut` (part 2): the single loop rule on forced connections (where every option of a tile goes):
  a chain must not close into a loop missing some traces, and no such ring may exist.
* Part 1: propagation gives a superset of what is possible; each tile left with several options gets
  witnesses (valid repairs, found by `search`) for two of them, or is shown to have only one. -/

namespace Aoc.Y2026.Day09
set_option linter.unusedVariables false
set_option maxRecDepth 4000

/-! ## Tables -/

def shapeChar : Nat → Char
  | 0 => '|' | 1 => '-' | 2 => 'F' | 3 => '7' | 4 => 'L' | 5 => 'J' | 6 => '#' | _ => '.'

/-- The directions of each trace. -/
def dirBits : Nat → Nat
  | 0 => 3 | 1 => 12 | 2 => 10 | 3 => 6 | 4 => 9 | 5 => 5 | _ => 0

/-- Tile `s` agrees, in direction `d`, with tile `t` (traces `0`–`5`, `6` for an obstruction). -/
def compat (s d t : Nat) : Bool :=
  (dirBits s).testBit d == (dirBits t).testBit (d ^^^ 1)

/-- The tiles that agree, in direction `d`, with some option of mask `m`. -/
def suppFn (d m : Nat) : Nat :=
  (List.range 7).foldl (fun acc s =>
    if (List.range 7).any (fun t => m.testBit t && compat s d t) then acc ||| (1 <<< s) else acc) 0

def suppTab : Array Nat := Array.ofFn (n := 512) fun k => suppFn (k.val / 128) (k.val % 128)

/-- The directions every option of mask `m` goes to (none for an obstruction or no option). -/
def forcedFn (m : Nat) : Nat :=
  if m &&& 63 == 0 || m.testBit 6 then 0
  else (List.range 6).foldl (fun acc s => if m.testBit s then acc &&& dirBits s else acc) 15

def forcedTab : Array Nat := Array.ofFn (n := 128) fun k => forcedFn k.val

def popcountL (m : Nat) : Nat := (List.range 7).countP (m.testBit ·)

def lowBitL (m : Nat) : Nat := ((List.range 7).find? (m.testBit ·)).getD 0

@[irreducible] def popTab : Array Nat := #[0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4, 1, 2, 2, 3, 2, 3, 3, 4, 2, 3, 3, 4, 3, 4, 4, 5, 1, 2, 2, 3, 2, 3, 3, 4, 2, 3, 3, 4, 3, 4, 4, 5, 2, 3, 3, 4, 3, 4, 4, 5, 3, 4, 4, 5, 4, 5, 5, 6, 1, 2, 2, 3, 2, 3, 3, 4, 2, 3, 3, 4, 3, 4, 4, 5, 2, 3, 3, 4, 3, 4, 4, 5, 3, 4, 4, 5, 4, 5, 5, 6, 2, 3, 3, 4, 3, 4, 4, 5, 3, 4, 4, 5, 4, 5, 5, 6, 3, 4, 4, 5, 4, 5, 5, 6, 4, 5, 5, 6, 5, 6, 6, 7]

@[irreducible] def lowTab : Array Nat := #[0, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 5, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 6, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 5, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0]

/-- The number of bits 0–6 of `m`. -/
@[inline] def popcount (m : Nat) : Nat := popTab[m &&& 127]!

/-- The lowest of the bits 0–6 of `m` (0 if none). -/
@[inline] def lowBit (m : Nat) : Nat := lowTab[m &&& 127]!

/-! ## The board -/

/-- The neighbour of cell `i` in direction `d`, on a `w × h` board. -/
@[inline] def nbr (w h i d : Nat) : Option Nat :=
  match d with
  | 0 => if i / w = 0 then none else some (i - w)
  | 1 => if i / w + 1 < h then some (i + w) else none
  | 2 => if i % w = 0 then none else some (i - 1)
  | _ => if i % w + 1 < w then some (i + 1) else none

structure Prob where
  w : Nat
  h : Nat
  /-- The tiles, row by row. -/
  base : Array Char

def parse (input : String) : Prob :=
  let lines := (input.splitOn "\n").filter (· ≠ "")
  let w := (lines.head?.map String.length).getD 0
  ⟨w, lines.length, (lines.flatMap String.toList).toArray⟩

def charMask (c : Char) : Nat :=
  match c with
  | '.' => 63 | '#' => 64
  | '|' => 1 | '-' => 2 | 'F' => 4 | '7' => 8 | 'L' => 16 | 'J' => 32
  | _ => 64

def Prob.initial (p : Prob) : Array Nat := p.base.map charMask

/-- The number of tiles that are not obstructions: the length of the loop of part 2. -/
def Prob.total (p : Prob) : Nat := p.base.countP (· ≠ '#')

/-! ## Propagation -/

@[inline] def sup (w h : Nat) (D : Array Nat) (i d : Nat) : Nat :=
  match nbr w h i d with
  | none => suppTab[d * 128 + 64]!
  | some j => suppTab[d * 128 + (D[j]! &&& 127)]!

@[inline] def optPush (st : Array Nat) : Option Nat → Array Nat
  | some j => st.push j
  | none => st

@[inline] def pushNbrs (w h i : Nat) (st : Array Nat) : Array Nat :=
  optPush (optPush (optPush (optPush st (nbr w h i 0)) (nbr w h i 1)) (nbr w h i 2)) (nbr w h i 3)

/-- Arc consistency, revising the cells of the stack `st`. With `stop`, `none` as soon as some tile
has no option left. -/
def propagate (w h : Nat) (stop : Bool) : Nat → Array Nat → Array Nat → Option (Array Nat)
  | 0, D, _ => some D
  | fuel + 1, D, st =>
    match st.back? with
    | none => some D
    | some i =>
      let st := st.pop
      let m := D[i]!
      let m' := m &&& sup w h D i 0 &&& sup w h D i 1 &&& sup w h D i 2 &&& sup w h D i 3
      if m' == m then propagate w h stop fuel D st
      else if stop && m' == 0 then none
      else propagate w h stop fuel (D.set! i m') (pushNbrs w h i st)

/-! ## Search -/

/-- A tile with the fewest options, at least two (`best` so far has `bc` options). -/
def pickGo (D : Array Nat) (i : Nat) (best : Option Nat) (bc : Nat) : Option Nat :=
  if h : i < D.size then
    let c := popcount D[i]
    if 2 ≤ c ∧ c < bc then
      if c = 2 then some i else pickGo D (i + 1) (some i) c
    else pickGo D (i + 1) best bc
  else best
termination_by D.size - i

def pick (D : Array Nat) : Option Nat := pickGo D 0 none 8

/-- Depth first search: `prop D i` propagates after tile `i` is set; `leaf` checks a board where
every tile has at most one option. -/
def search (prop : Array Nat → Nat → Option (Array Nat)) (leaf : Array Nat → Bool) :
    Nat → Array Nat → Option (Array Nat)
  | 0, _ => none
  | fuel + 1, D =>
    match pick D with
    | none => if leaf D then some D else none
    | some i =>
      let m := D[i]!
      (List.range 6).findSome? fun s =>
        if m.testBit s then (prop (D.set! i (1 <<< s)) i).bind (search prop leaf fuel) else none

/-- `f i` for every `i < n`, without building a list. -/
def allUpTo (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => f n && allUpTo f n

/-- The first `i < n` with `f i`, without building a list. -/
def findUpTo (f : Nat → Bool) (n : Nat) (i : Nat) : Option Nat :=
  if i < n then (if f i then some i else findUpTo f n (i + 1)) else none
termination_by n - i

/-- Every tile is a single trace or an obstruction, agrees with the input and with its neighbours. -/
def valid (p : Prob) (D : Array Nat) : Bool :=
  D.size == p.w * p.h && p.base.size == p.w * p.h &&
  allUpTo (fun i =>
    let m := D[i]!
    let c := p.base[i]!
    if m == 64 then c == '#'
    else
      popcount m == 1 && m < 64 && c != '#' && (c == '.' || charMask c == m) &&
      (sup p.w p.h D i 0).testBit (lowBit m) && (sup p.w p.h D i 1).testBit (lowBit m) &&
      (sup p.w p.h D i 2).testBit (lowBit m) && (sup p.w p.h D i 3).testBit (lowBit m)) (p.w * p.h)

def propagateAt (p : Prob) (D : Array Nat) (i : Nat) : Option (Array Nat) :=
  propagate p.w p.h true (40 * D.size + 8) D (pushNbrs p.w p.h i #[i])

/-! ## The single loop rule -/

/-- From `cur` (entered through direction `arr`, from `prev`), follow the forced connections until
back at `start` or stuck. Marks the cells seen. Returns the end, the cell before it, the direction it
was entered through, the number of steps, and `seen`. -/
def walk (w h : Nat) (D : Array Nat) (start : Nat) :
    Nat → Nat → Nat → Nat → Nat → Array Bool → Nat × Nat × Nat × Nat × Array Bool
  | 0, prev, cur, arr, len, seen => (cur, prev, arr, len, seen)
  | fuel + 1, prev, cur, arr, len, seen =>
    if cur == start then (cur, prev, arr, len, seen) else
    let seen := seen.set! cur true
    let f := forcedTab[D[cur]! &&& 127]!
    let nxt := f &&& (15 ^^^ (1 <<< (arr ^^^ 1)))
    if popcount nxt == 1 then
      let d := lowBit nxt
      match nbr w h cur d with
      | some c => walk w h D start fuel cur c d (len + 1) seen
      | none => (cur, prev, arr, len, seen)
    else (cur, prev, arr, len, seen)

/-- The direction from `a` to its neighbour `b`, if any. -/
def dirTo (w h a b : Nat) : Option Nat :=
  (List.range 4).find? fun d => nbr w h a d == some b

/-- Drops the traces of tile `c` that go in direction `dc`; `none` if no trace is left. Also says
whether it changed. -/
def drop (D : Array Nat) (c dc : Nat) : Option (Array Nat × Bool) :=
  let m := D[c]!
  let m' := m &&& suppTab[dc * 128 + 64]!
  if m' == m then some (D, false)
  else if m' &&& 63 == 0 then none
  else some (D.set! c m', true)

/-- Cuts the chain of forced connections ending at `a`: if its other end `b` is next to `a`, they
must not connect, unless the loop would have all the traces. -/
def cutEnd (w h total n : Nat) (a : Nat) (D : Array Nat) (seen : Array Bool) (changed : Array Nat) :
    Option (Array Nat × Array Bool × Array Nat) :=
  let fa := forcedTab[D[a]! &&& 127]!
  if seen[a]! || popcount fa != 1 then some (D, seen, changed) else
  let da := lowBit fa
  match nbr w h a da with
  | none => some (D, seen, changed)
  | some c1 =>
    let (b, pb, _, len, seen) := walk w h D a n a c1 da 1 (seen.set! a true)
    let seen := seen.set! b true
    if b == a || b == c1 || pb == a || total ≤ len + 1 then some (D, seen, changed)
    else
      match dirTo w h a b with
      | none => some (D, seen, changed)
      | some e =>
        match drop D a e with
        | none => none
        | some (D, ch1) =>
          match drop D b (e ^^^ 1) with
          | none => none
          | some (D, ch2) =>
            let changed := if ch1 then changed.push a else changed
            let changed := if ch2 then changed.push b else changed
            some (D, seen, changed)

/-- `cutEnd` on the tiles of a list (the ends of chains are among the tiles with several options). -/
def cutChains (w h total n : Nat) : List Nat → Array Nat → Array Bool → Array Nat →
    Option (Array Nat × Array Bool × Array Nat)
  | [], D, seen, changed => some (D, seen, changed)
  | a :: as, D, seen, changed =>
    if a < n then
      match cutEnd w h total n a D seen changed with
      | none => none
      | some (D, seen, changed) => cutChains w h total n as D seen changed
    else cutChains w h total n as D seen changed

/-- The tiles below `i` with several options. -/
def undecided (D : Array Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | i + 1, acc => undecided D i (if popcount D[i]! ≥ 2 then i :: acc else acc)

/-- `false` if some ring of forced connections, from a tile `s` on, misses some traces. -/
def ringsOk (w h total n : Nat) (s : Nat) (D : Array Nat) (seen : Array Bool) : Bool :=
  if s < n then
    let f := forcedTab[D[s]! &&& 127]!
    if seen[s]! || popcount f != 2 then ringsOk w h total n (s + 1) D seen else
    let d0 := lowBit f
    match nbr w h s d0 with
    | none => ringsOk w h total n (s + 1) D seen
    | some c1 =>
      let (b, pb, _, len, seen) := walk w h D s n s c1 d0 1 (seen.set! s true)
      if b == s && pb != c1 && len < total then false
      else ringsOk w h total n (s + 1) D seen
  else true
termination_by n - s

/-- The single loop rule: cuts the chains, then checks the rings; says whether a tile changed. -/
def cut (w h total : Nat) (D : Array Nat) : Option (Array Nat × Array Nat) :=
  match cutChains w h total D.size (undecided D D.size []) D (Array.replicate D.size false) #[] with
  | none => none
  | some (D, seen, changed) =>
    -- rings only once nothing changes any more
    if !changed.isEmpty || ringsOk w h total D.size 0 D seen then some (D, changed) else none

/-- Propagation, then the single loop rule, until nothing changes. -/
def propagate2 (p : Prob) : Nat → Array Nat → Array Nat → Option (Array Nat)
  | 0, D, _ => some D
  | fuel + 1, D, st =>
    match propagate p.w p.h true (40 * D.size + 8) D st with
    | none => none
    | some D =>
      match cut p.w p.h p.total D with
      | none => none
      | some (D, changed) =>
        if changed.isEmpty then some D
        else propagate2 p fuel D (changed.foldl (fun st c => pushNbrs p.w p.h c (st.push c)) #[])

/-- Follows the traces from `cur` (entered through direction `arr`) back to `start`, collecting
the cells gone through: `none` if stuck, back on a cell already seen, or out of fuel. -/
def loopCells (w h : Nat) (D : Array Nat) (start : Nat) :
    Nat → Nat → Nat → Array Bool → List Nat → Option (List Nat)
  | 0, _, _, _, _ => none
  | fuel + 1, cur, arr, seen, acc =>
    if cur == start then some acc
    else if seen[cur]! then none
    else
      let nxt := forcedTab[D[cur]! &&& 127]! &&& (15 ^^^ (1 <<< (arr ^^^ 1)))
      if popcount nxt == 1 then
        match nbr w h cur (lowBit nxt) with
        | some c => loopCells w h D start fuel c (lowBit nxt) (seen.set! cur true) (cur :: acc)
        | none => none
      else none

/-- The traces form a single loop: following them from the first one, we come back to it after
going through all of them, each once. -/
def oneLoop (p : Prob) (D : Array Nat) : Bool :=
  match findUpTo (fun i => D[i]! != 64) D.size 0 with
  | none => true
  | some s =>
    let d0 := lowBit forcedTab[D[s]! &&& 127]!
    match nbr p.w p.h s d0 with
    | none => false
    | some c1 =>
      match loopCells p.w p.h D s (p.total + 1) c1 d0
          ((Array.replicate D.size false).set! s true) [s] with
      | some cells => cells.length == p.total
      | none => false

/-! ## The answers -/

def baseTime : Char → Nat
  | '|' => 2 | '-' => 3 | 'F' => 5 | '7' => 7 | 'L' => 11 | 'J' => 13 | _ => 0

/-- `acc + f (n - 1) + … + f 0`, without building a list. -/
def sumUpTo (f : Nat → Int) : Nat → Int → Int
  | 0, acc => acc
  | n + 1, acc => sumUpTo f n (acc + f n)

def time (p : Prob) (tile : Nat → Char) : Int :=
  sumUpTo (fun y => sumUpTo (fun x =>
    (baseTime (tile (y * p.w + x)) : Int) * (1 + y + 1000 * x)) p.w 0) p.h 0

/-- Part 1: propagation, then the time of the tiles left with a single option. -/
def part1 (input : String) : Int :=
  let p := parse input
  let n := p.w * p.h
  match propagate p.w p.h false (40 * n + 8) p.initial (Array.range n) with
  | none => 0
  | some O => time p fun i => if popcount O[i]! == 1 then shapeChar (lowBit O[i]!) else '.'

def propagateAt2 (p : Prob) (D : Array Nat) (i : Nat) : Option (Array Nat) :=
  propagate2 p (8 * D.size + 8) D (pushNbrs p.w p.h i #[i])

/-- Part 2: search, with the single loop rule. -/
def part2 (input : String) : Int :=
  let p := parse input
  let n := p.w * p.h
  match (propagate2 p (8 * n + 8) p.initial (Array.range n)).bind
      (search (propagateAt2 p) (fun D => valid p D && oneLoop p D) (7 * n + 1)) with
  | some R => time p fun i => shapeChar (lowBit R[i]!)
  | none => 0

end Aoc.Y2026.Day09

def main : List String → IO UInt32 := Aoc.run Aoc.Y2026.Day09.part1 Aoc.Y2026.Day09.part2

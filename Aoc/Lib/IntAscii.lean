/-! # Natural numbers in ASCII text

Fast reading of the numbers of a text, straight from its bytes (no `String` or `List`
allocated per number), with the theorems that say what it reads.

* `nums` is the **specification**: the maximal runs of ASCII digits of a byte string, read
  in decimal. It is a plain recursive function on a list, easy to reason about, and slow.
* `foldNats` is the **fast way** to consume the numbers: a single pass over the bytes.
* `foldNats_eq` ties them together: `foldNats f init bytes` is just `List.foldl f init`
  over `nums bytes`. So to prove something about a solution built on `foldNats`, reason
  about the list `nums bytes`, then rewrite with this theorem.

Usage, on `input : String`:
```
IntAscii.foldNats (fun sum n => sum + n) 0 input.toUTF8      -- sum of the numbers
IntAscii.natArray input.toUTF8                                -- all of them, as an array
```
`toUTF8` copies the text once into a `ByteArray`, which is cheap next to the pass itself.

Only runs of digits count: a `-` sign, spaces, newlines, letters are separators. A number
is read in full, however long (`Nat` has no overflow). -/

namespace Aoc.IntAscii

/-- Specification. The numbers of the bytes `bs`, given that a number `cur` is already being
read when `bs` starts if `inNum` (and none otherwise).

For each byte `b`:
* a digit extends the current number: `cur * 10 + digit`;
* anything else ends the current number, if there is one, and emits it.

At the end of the bytes, a number still being read is emitted too.

(`UInt8` subtraction wraps around: a byte below `'0'` (48) gives a huge value, so
`b - 48 < 10` is exactly "`b` is an ASCII digit". One comparison instead of two.) -/
def numsAux : List UInt8 → Nat → Bool → List Nat
  | [], cur, inNum => if inNum then [cur] else []
  | b :: bs, cur, inNum =>
    if b - 48 < 10 then numsAux bs (cur * 10 + (b - 48).toNat) true
    else if inNum then cur :: numsAux bs 0 false
    else numsAux bs 0 false

/-- The numbers of a byte string: its maximal runs of ASCII digits, read in decimal. -/
def nums (bytes : ByteArray) : List Nat := numsAux bytes.data.toList 0 false

/-- Folds `f` over the numbers of `bytes[i:]`, `cur` being the number already read if
`inNum`; `acc` is the accumulator. It follows `numsAux` byte for byte, but instead of
building a list it applies `f` as soon as a number is complete.

Why it is written this way, and not with a `for` loop and `let mut`: a loop with several
mutable variables allocates a fresh state object on every iteration, which cost more than
all the rest. Here all the state is in the arguments of a tail call, which the compiler
turns into a plain loop on unboxed scalars.

`@[specialize]` makes the compiler copy the function for each `f` it is called with, so
`f` is inlined instead of called through a closure at every number. -/
@[specialize] def foldNatsFrom {α : Type} (f : α → Nat → α) (bytes : ByteArray)
    (i cur : Nat) (inNum : Bool) (acc : α) : α :=
  if h : i < bytes.size then
    let d := bytes[i] - 48
    if d < 10 then foldNatsFrom f bytes (i + 1) (cur * 10 + d.toNat) true acc
    else if inNum then foldNatsFrom f bytes (i + 1) 0 false (f acc cur)
    else foldNatsFrom f bytes (i + 1) 0 false acc
  else if inNum then f acc cur else acc
termination_by bytes.size - i

/-- Folds `f` over the numbers of `bytes`, left to right. -/
@[inline] def foldNats {α : Type} (f : α → Nat → α) (init : α) (bytes : ByteArray) : α :=
  foldNatsFrom f bytes 0 0 false init

/-- The numbers of `bytes`, as an array. -/
@[inline] def natArray (bytes : ByteArray) : Array Nat :=
  foldNats (fun a n => a.push n) #[] bytes

/-! ## Theorems

The goal is `foldNats_eq`. The rest is what it takes to prove it, plus a few facts users
of the module will want. -/

/-- Reading `bytes[i]` is taking the head of `bytes.data.toList.drop i`: the link between
the array indices of the fast loop and the list of the specification. -/
theorem drop_cons (bytes : ByteArray) (i : Nat) (h : i < bytes.size) :
    bytes.data.toList.drop i = bytes[i] :: bytes.data.toList.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using h)]
  simp
  rfl

/-- The loop is the specification, from any position and any state. Proved by following the
recursion of `foldNatsFrom`: one case per branch of the loop (digit; separator ending a
number; separator outside a number; end of the bytes with or without a number pending). -/
theorem foldNatsFrom_eq {α : Type} (f : α → Nat → α) (bytes : ByteArray)
    (i cur : Nat) (inNum : Bool) (acc : α) :
    foldNatsFrom f bytes i cur inNum acc =
      (numsAux (bytes.data.toList.drop i) cur inNum).foldl f acc := by
  induction i, cur, inNum, acc using foldNatsFrom.induct (f := f) (bytes := bytes) with
  | case1 i cur inNum acc h d hd ih =>
    have hd' : bytes[i] - 48 < 10 := hd
    rw [foldNatsFrom, dite_eq_left h, drop_cons bytes i h]
    simp only [numsAux, hd', ↓reduceIte]
    exact ih
  | case2 i cur acc h d hd ih =>
    have hd' : ¬ bytes[i] - 48 < 10 := hd
    rw [foldNatsFrom, dite_eq_left h, drop_cons bytes i h]
    simp only [numsAux, hd', ↓reduceIte]
    rw [ih]
    rfl
  | case3 i cur inNum acc h d hd hn ih =>
    have hd' : ¬ bytes[i] - 48 < 10 := hd
    rw [foldNatsFrom, dite_eq_left h, drop_cons bytes i h]
    simp only [numsAux, hd', ↓reduceIte, hn]
    simpa using ih
  | case4 i cur acc h =>
    rw [foldNatsFrom, dite_eq_right h, List.drop_of_length_le (by simpa using Nat.le_of_not_lt h)]
    simp [numsAux]
  | case5 i cur inNum acc h hn =>
    rw [foldNatsFrom, dite_eq_right h, List.drop_of_length_le (by simpa using Nat.le_of_not_lt h)]
    simp [numsAux, hn]

/-- `foldNats` is `List.foldl` over the specification. -/
theorem foldNats_eq {α : Type} (f : α → Nat → α) (init : α) (bytes : ByteArray) :
    foldNats f init bytes = (nums bytes).foldl f init := by
  unfold foldNats nums
  rw [foldNatsFrom_eq, List.drop_zero]

/-- `natArray` lists exactly the numbers of the specification, in order. -/
theorem natArray_toList (bytes : ByteArray) : (natArray bytes).toList = nums bytes := by
  -- pushing the elements of `l` one by one onto `a` appends `l` to it
  have key : ∀ (l : List Nat) (a : Array Nat), (l.foldl (fun a n => a.push n) a).toList = a.toList ++ l := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih => intro a; simp [List.foldl]
  unfold natArray
  rw [foldNats_eq, key]
  simp

/-- There are never more numbers than bytes plus one (really: at most half the bytes, since
numbers are separated, but this crude bound is all the callers need). Useful to bound counts,
for instance to pick a value above every possible number of occurrences. -/
theorem length_nums_le (bytes : ByteArray) : (nums bytes).length ≤ bytes.size + 1 := by
  -- the same, for the auxiliary function, by induction on the bytes
  have key : ∀ (bs : List UInt8) (cur : Nat) (inNum : Bool),
      (numsAux bs cur inNum).length ≤ bs.length + 1 := by
    intro bs
    induction bs with
    | nil => intro cur inNum; simp [numsAux]; split <;> simp
    | cons b bs ih =>
      intro cur inNum
      simp only [numsAux]
      split
      · have := ih (cur * 10 + (b - 48).toNat) true; simp; omega
      · split
        · have := ih 0 false; simp; omega
        · have := ih 0 false; simp; omega
  have := key bytes.data.toList 0 false
  simpa [nums] using this

end Aoc.IntAscii

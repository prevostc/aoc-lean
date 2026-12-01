import Aoc.Y2026.Day01.Proofs

namespace Aoc.Y2026.Day01.Spec

export Aoc.Y2026.Day01 (part1 part2)

/-- `xs` is the list of the numbers of `input`. -/
structure InputSpec (input : String) (xs : List Nat) : Prop where
  /-- All of them, repetitions included. -/
  parsed : xs = IntAscii.nums input.toUTF8
  /-- At least three different ones. -/
  three_distinct : ∃ a ∈ xs, ∃ b ∈ xs, ∃ c ∈ xs, a ≠ b ∧ a ≠ c ∧ b ≠ c

/-- `n` is the product of `r`, the 3 most frequent numbers of `xs`. -/
structure Part1Spec (xs r : List Nat) (n : Nat) : Prop where
  /-- `r` is made of numbers of `xs`... -/
  mem : ∀ x ∈ r, x ∈ xs
  /-- ...three different ones. -/
  nodup : r.Nodup
  length : r.length = 3
  /-- No other number is more frequent than one of `r`. -/
  maximal : ∀ x ∈ r, ∀ y ∈ xs, y ∉ r → xs.count y ≤ xs.count x
  result : n = r.prod

theorem part1_correct (input : String) (xs : List Nat) (h : InputSpec input xs) :
    ∃ r, Part1Spec xs r (part1 input) := by from_proofs Proofs.part1_ok

/-- `n` is the product of `r`, the 3 least frequent numbers of `xs`. -/
structure Part2Spec (xs r : List Nat) (n : Nat) : Prop where
  /-- `r` is made of numbers of `xs`... -/
  mem : ∀ x ∈ r, x ∈ xs
  /-- ...three different ones. -/
  nodup : r.Nodup
  length : r.length = 3
  /-- No other number is less frequent than one of `r`. -/
  minimal : ∀ x ∈ r, ∀ y ∈ xs, y ∉ r → xs.count x ≤ xs.count y
  result : n = r.prod

theorem part2_correct (input : String) (xs : List Nat) (h : InputSpec input xs) :
    ∃ r, Part2Spec xs r (part2 input) := by from_proofs Proofs.part2_ok

end Aoc.Y2026.Day01.Spec

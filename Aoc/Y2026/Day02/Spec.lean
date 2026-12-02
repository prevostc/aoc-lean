import Aoc.Y2026.Day02.Proofs

/-! What the solutions guarantee: the only file to read. `aoc check 2` lists its
theorems, ✓ once proved without `sorry`. -/

namespace Aoc.Y2026.Day02.Spec

export Aoc.Y2026.Day02 (part1 part2)

/-- `xs` is what `input` holds. TODO: describe the input (and what the puzzle promises). -/
structure InputSpec (input : String) (xs : List Nat) : Prop where
  /-- Its numbers, in order, repetitions included. -/
  parsed : xs = IntAscii.nums input.toUTF8

/-- `n` is the answer to part 1 for `xs`. TODO: say what the puzzle asks. -/
structure Part1Spec (xs : List Nat) (n : Nat) : Prop where
  /-- TODO -/
  result : True

theorem part1_correct (input : String) (xs : List Nat) (h : InputSpec input xs) :
    Part1Spec xs (part1 input) := by from_proofs Proofs.part1_ok

/-- `n` is the answer to part 2 for `xs`. TODO: say what the puzzle asks. -/
structure Part2Spec (xs : List Nat) (n : Nat) : Prop where
  /-- TODO -/
  result : True

theorem part2_correct (input : String) (xs : List Nat) (h : InputSpec input xs) :
    Part2Spec xs (part2 input) := by from_proofs Proofs.part2_ok

end Aoc.Y2026.Day02.Spec

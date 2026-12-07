import Aoc.Y2026.Day07.Proofs

/-! What `part1` and `part2` guarantee: the only file to read. `aoc check 7` lists its
theorems, ✓ once proved without `sorry`. -/

namespace Aoc.Y2026.Day07.Spec

export Aoc.Y2026.Day07 (part1 part2)

inductive Instruction : Type
  | absolute (x y : Int)
  | relative (dx dy : Int) (r : String)
  | between (a b : String)

abbrev Line := String × Instruction

def signed (v : Int) : String := if v < 0 then toString v else s!"+{v}"
def Line.words : Line → List String
  | (n, .absolute x y) => [n, "is", "at", s!"{x},{y}"]
  | (n, .relative dx dy r) => [n, "is", s!"{signed dx},{signed dy}", "from", r]
  | (n, .between a b) => [n, "is", "between", a, "and", b]

/-- `pos` agrees with every line. -/
def Solution (lines : List Line) (pos : String → Rat × Rat) : Prop :=
  ∀ l ∈ lines, match l with
    | (n, .absolute x y) => pos n = (↑x, ↑y)
    | (n, .relative dx dy r) => pos n = ((pos r).1 + dx, (pos r).2 + dy)
    | (n, .between a b) => pos n = (((pos a).1 + (pos b).1) / 2, ((pos a).2 + (pos b).2) / 2)

/-- The lines force `n` to be at `p`: every solution `pos` has `pos n = p` -/
def Places (lines : List Line) (n : String) (p : Rat × Rat) : Prop :=
  ∀ pos, Solution lines pos → pos n = p

structure InputSpec (input : String) (lines : List Line) : Prop where
  parsed : (input.splitOn "\n").map (·.splitOn " ") = lines.map Line.words ++ [[""]]
  /-- The lines have a solution (without one, `Places` would hold for every point). -/
  consistent : ∀ n p q, Places lines n p → Places lines n q → p = q
  shovel : ∃ x y : Int, Places lines "SHOVEL" (x, y)
  x : ∃ x y : Int, Places lines "X" (x, y)

structure Part1Spec (lines : List Line) (answer : String) : Prop where
  shovel : ∃ x y : Int, Places lines "SHOVEL" (x, y) ∧ answer = s!"{x},{y}"

theorem part1_correct (input : String) (lines : List Line) (h : InputSpec input lines) :
    Part1Spec lines (part1 input) := by from_proofs1

structure Part2Spec (lines : List Line) (answer : String) : Prop where
  x : ∃ x y : Int, Places lines "X" (x, y) ∧ answer = s!"{x},{y}"

theorem part2_correct (input : String) (lines : List Line) (h : InputSpec input lines) :
    Part2Spec lines (part2 input) := by from_proofs2

end Aoc.Y2026.Day07.Spec

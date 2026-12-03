import Aoc.Y2026.Day03.Proofs

namespace Aoc.Y2026.Day03.Spec

export Aoc.Y2026.Day03 (part1 part2)

/-- `input` is the rows of `grid`, of `#` (tree) and `.`, all the same length. -/
structure InputSpec (input : String) (grid : List (List Char)) : Prop where
  parsed : input.toList = (grid.map (· ++ ['\n'])).flatten
  rectangular : ∀ r ∈ grid, ∀ r' ∈ grid, r.length = r'.length
  cells : ∀ r ∈ grid, ∀ c ∈ r, c = '#' ∨ c = '.'

/-- Column `x`, row `y`. -/
abbrev Pos := Int × Int

def trees (grid : List (List Char)) : List Pos :=
  grid.zipIdx.flatMap fun (row, y) =>
    row.zipIdx.flatMap fun (c, x) => if c = '#' then [(↑x, ↑y)] else []

def dist2 (p q : Pos) : Int := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- Four distinct corners, in order: equal sides, equal diagonals. -/
def isSquare (p q r s : Pos) : Prop :=
  [p, q, r, s].Nodup ∧
    dist2 p q = dist2 q r ∧ dist2 q r = dist2 r s ∧ dist2 r s = dist2 s p ∧ dist2 p r = dist2 q s

instance : Decidable (isSquare p q r s) := by unfold isSquare; infer_instance

def picks (l : List Pos) : List (Pos × Pos × Pos × Pos) :=
  l.flatMap fun a => l.flatMap fun b => l.flatMap fun c => l.map fun d => (a, b, c, d)

/-! Each square is picked 8 times: 4 starting corners, 2 directions. -/

/-- Grid-aligned squares. -/
structure Part1Spec (grid : List (List Char)) (n : Nat) : Prop where
  result : (picks (trees grid)).countP
    (fun (a, b, c, d) => isSquare a b c d ∧ (a.1 = b.1 ∨ a.2 = b.2)) = 8 * n

theorem part1_correct (input : String) (grid : List (List Char)) (h : InputSpec input grid) :
    Part1Spec grid (part1 input) := by from_proofs Proofs.part1_ok

/-- Squares at any rotation. -/
structure Part2Spec (grid : List (List Char)) (n : Nat) : Prop where
  result : (picks (trees grid)).countP (fun (a, b, c, d) => isSquare a b c d) = 8 * n

theorem part2_correct (input : String) (grid : List (List Char)) (h : InputSpec input grid) :
    Part2Spec grid (part2 input) := by from_proofs Proofs.part2_ok

end Aoc.Y2026.Day03.Spec

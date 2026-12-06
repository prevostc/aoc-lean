import Aoc.Y2026.Day06.Proofs

namespace Aoc.Y2026.Day06.Spec

export Aoc.Y2026.Day06 (part1 part2)

abbrev Line := Nat × List Nat

def Line.label (l : Line) : String := toString l.1 ++ "-" ++ ",".intercalate (l.2.map toString)

def Light (lines : List Line) (i : Nat) : Prop :=
  ∃ a bs, (a, bs) ∈ lines ∧ (i = a ∨ i ∈ bs)

def Linked (lines : List Line) (i j : Nat) : Prop :=
  ∃ a bs, (a, bs) ∈ lines ∧ (a = i ∧ j ∈ bs ∨ a = j ∧ i ∈ bs)

/-! The grid, drawn in any orientation, as a list of rows:

```
4--9--2        [[4, 9, 2],
|  |  |         [1, 6, 5],
1--6--5    =    [3, 8, 7]]
|  |  |
3--8--7
```
-/

def At (rows : List (List Nat)) (left top : Int) (i : Nat) (x y : Int) : Prop :=
  ∃ c r : Nat, (∃ row, rows[r]? = some row ∧ row[c]? = some i) ∧ x = left + c ∧ y = top + r

abbrev At0 (rows : List (List Nat)) := At rows 0 0

structure Layout (lines : List Line) (rows : List (List Nat)) : Prop where
  square : ∀ row ∈ rows, row.length = rows.length
  lights : ∀ i, Light lines i ↔ i ∈ rows.flatten
  once : rows.flatten.Nodup
  wires : ∀ i j x y x' y', At0 rows i x y → At0 rows j x' y' →
    (Linked lines i j ↔ (x - x').natAbs + (y - y').natAbs = 1)

/-- The grid has a middle: its side is odd. -/
structure InputSpec (input : String) (lines : List Line) : Prop where
  parsed : input = "\n".intercalate (lines.map Line.label) ∨
    input = "\n".intercalate (lines.map Line.label) ++ "\n"
  listed : ∀ l ∈ lines, l.2 ≠ []
  grid : ∃ rows, Layout lines rows ∧ rows.length % 2 = 1

structure Part1Spec (lines : List Line) (n : Nat) : Prop where
  middle : ∀ rows, Layout lines rows → At0 rows n (rows.length / 2) (rows.length / 2)

theorem part1_correct (input : String) (lines : List Line) (h : InputSpec input lines) :
    Part1Spec lines (part1 input) := by from_proofs1

/-- Not the example of the puzzle, which has other numbers. -/
structure Part2Spec (lines : List Line) (answer : String) : Prop where
  place : Light lines 2026 → ∀ rows left top, Layout lines rows →
    At rows left top 1 47 30 → At rows left top 2 29 59 → At rows left top 3 56 35 →
    ∃ x y, At rows left top 2026 x y ∧ answer = s!"{x},{y}"

theorem part2_correct (input : String) (lines : List Line) (h : InputSpec input lines) :
    Part2Spec lines (part2 input) := by from_proofs2

end Aoc.Y2026.Day06.Spec

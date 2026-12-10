import Aoc.Y2026.Day10.Proofs
import Aoc.Lib.Pos

/-! What the solutions guarantee: the only file to read. `aoc check 10` lists its
theorems, ✓ once proved without `sorry`. -/

namespace Aoc.Y2026.Day10.Spec

export Aoc.Y2026.Day10 (part1 part2)

/-! # The map -/

structure Region where
  width : Nat
  height : Nat
  tile : Pos → Char

def Region.cells (reg : Region) : List Pos :=
  (List.range reg.height).flatMap fun (y : Nat) =>
    (List.range reg.width).map fun (x : Nat) => ⟨x, y⟩

def Region.robots (reg : Region) : List Pos := reg.cells.filter (reg.tile · = '@')

def Region.shelters (reg : Region) : List Pos := reg.cells.filter (reg.tile · = 'S')

def Region.IsOpen (reg : Region) (p : Pos) : Prop :=
  0 ≤ p.x ∧ p.x < reg.width ∧ 0 ≤ p.y ∧ p.y < reg.height ∧ reg.tile p ≠ '#'

instance (reg : Region) (p : Pos) : Decidable (reg.IsOpen p) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

/-! # Moving -/

inductive Dir | up | down | left | right

def Dir.offset : Dir → Pos
  | .up => ⟨0, -1⟩
  | .down => ⟨0, 1⟩
  | .left => ⟨-1, 0⟩
  | .right => ⟨1, 0⟩

def Region.move (reg : Region) (d : Dir) (p : Pos) : Pos :=
  if reg.IsOpen (p + d.offset) then p + d.offset else p

def Region.AllSheltered (reg : Region) (robots : List Pos) : Prop :=
  (∀ p ∈ robots, p ∈ reg.shelters) ∧ robots.Nodup

structure Fewest {Instruction : Type} (works : List Instruction → Prop) (n : Nat) : Prop where
  enough : ∃ instructions, works instructions ∧ instructions.length = n
  needed : ∀ instructions, works instructions → n ≤ instructions.length

/-! # The input -/

def Region.lines (reg : Region) : List String :=
  (List.range reg.height).map fun (y : Nat) =>
    String.ofList ((List.range reg.width).map fun (x : Nat) => reg.tile ⟨x, y⟩)

def Region.Reachable (reg : Region) (p q : Pos) : Prop :=
  ∃ walk : List Dir, walk.foldl (fun p d => reg.move d p) p = q

/-- Not in the puzzle text, but true of the inputs: each robot is walled in an area of its
own, with exactly one shelter. So two robots can never meet. -/
structure Region.Isolated (reg : Region) : Prop where
  alone : ∀ a ∈ reg.robots, ∀ b ∈ reg.robots, reg.Reachable a b → a = b
  has_shelter : ∀ a ∈ reg.robots, ∃ s ∈ reg.shelters, reg.Reachable a s
  only_one : ∀ a ∈ reg.robots, ∀ s ∈ reg.shelters, ∀ t ∈ reg.shelters,
    reg.Reachable a s → reg.Reachable a t → s = t
  no_spare : ∀ s ∈ reg.shelters, ∃ a ∈ reg.robots, reg.Reachable a s

structure InputSpec (input : String) (regions : List Region) : Prop where
  parsed : (input.splitOn "\n\n").map (fun block => (block.splitOn "\n").filter (· ≠ "")) =
    regions.map Region.lines
  tiles : ∀ reg ∈ regions, ∀ p ∈ reg.cells, reg.tile p ∈ ['.', '#', '@', 'S']
  isolated : ∀ reg ∈ regions, reg.Isolated

/-! # Part 1 -/

/-- Moves robot number `n` only, unless another robot is in the way. -/
def Region.send (reg : Region) (robots : List Pos) : Nat × Dir → List Pos
  | (n, d) => robots.modify n fun p =>
    if robots.contains (reg.move d p) then p else reg.move d p

def Region.SolvedBy (reg : Region) (instructions : List (Nat × Dir)) : Prop :=
  reg.AllSheltered (instructions.foldl reg.send reg.robots)

structure Part1Spec (regions : List Region) (answer : Nat) : Prop where
  product : ∃ fewest : Region → Nat,
    (∀ reg ∈ regions, Fewest reg.SolvedBy (fewest reg)) ∧
    answer = (regions.map fewest).foldl (· * ·) 1

theorem part1_correct (input : String) (regions : List Region) (h : InputSpec input regions) :
    Part1Spec regions (part1 input) := by
  from_proofs1

/-! # Part 2 -/

def Region.broadcast (reg : Region) (robots : List Pos) (d : Dir) : List Pos :=
  robots.map (reg.move d)

def Region.SolvedByBroadcast (reg : Region) (dirs : List Dir) : Prop :=
  reg.AllSheltered (dirs.foldl reg.broadcast reg.robots)

structure Part2Spec (regions : List Region) (answer : Nat) : Prop where
  product : ∃ fewest : Region → Nat,
    (∀ reg ∈ regions, Fewest reg.SolvedByBroadcast (fewest reg)) ∧
    answer = (regions.map fewest).foldl (· * ·) 1

theorem part2_correct (input : String) (regions : List Region) (h : InputSpec input regions)
    (solvable : ∀ reg ∈ regions, ∃ dirs, reg.SolvedByBroadcast dirs) :
    Part2Spec regions (part2 input) := by
  from_proofs2

end Aoc.Y2026.Day10.Spec

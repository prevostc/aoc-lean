import Aoc.Y2026.Day09.Proofs
import Aoc.Lib.Pos

namespace Aoc.Y2026.Day09.Spec

export Aoc.Y2026.Day09 (part1 part2)

inductive Dir | above | below | left | right

def Dir.opposite : Dir → Dir
  | .above => .below
  | .below => .above
  | .left => .right
  | .right => .left

def move (p : Pos) : Dir → Pos
  | .above => ⟨p.x, p.y - 1⟩
  | .below => ⟨p.x, p.y + 1⟩
  | .left => ⟨p.x - 1, p.y⟩
  | .right => ⟨p.x + 1, p.y⟩

def traces : List Char := ['|', '-', 'F', '7', 'L', 'J']

def directions : Char → List Dir
  | '|' => [.above, .below]
  | '-' => [.left, .right]
  | 'F' => [.below, .right]
  | '7' => [.below, .left]
  | 'L' => [.above, .right]
  | 'J' => [.above, .left]
  | _ => []

/-! # Board -/

structure Board where
  width : Nat
  height : Nat
  tile : Pos → Char

def Board.inside (b : Board) (p : Pos) : Prop :=
  0 ≤ p.x ∧ p.x < b.width ∧ 0 ≤ p.y ∧ p.y < b.height

def Board.cells (b : Board) : List Pos :=
  (List.range b.height).flatMap fun (y : Nat)
    => (List.range b.width).map fun (x : Nat) => ⟨x, y⟩

abbrev Board.Cell (b : Board) := { p : Pos // b.inside p }

def Compatible (c : Char) (d : Dir) (c' : Char) : Prop :=
  d ∈ directions c ↔ d.opposite ∈ directions c'

def Complete (b : Board) : Prop :=
  ∀ p : b.Cell, b.tile p = '#' ∨ b.tile p ∈ traces

structure Connected (b : Board) : Prop where
  compatible : ∀ (p q : b.Cell) (d : Dir), move p d = q → Compatible (b.tile p) d (b.tile q)
  borders : ∀ (p : b.Cell), ∀ d ∈ directions (b.tile p), b.inside (move p d)

structure ValidBoard (w : Board) : Prop where
  complete : Complete w
  connected : Connected w

structure DamagedBoard (w b : Board) : Prop where
  sameSize : w.width = b.width ∧ w.height = b.height
  masked : ∀ p : b.Cell, b.tile p = w.tile p ∨ (b.tile p = '.' ∧ w.tile p ∈ traces)

/-! # Print time -/

def baseTime : Char → Nat
  | '|' => 2 | '-' => 3 | 'F' => 5 | '7' => 7 | 'L' => 11 | 'J' => 13
  | _ => 0

def positionFactor (p : Pos) : Int := 1 + p.y + 1000 * p.x

def printTime (b : Board) : Int :=
  (b.cells.map fun p => baseTime (b.tile p) * positionFactor p).sum

/-! # The input -/

structure InputSpec (input : String) (b : Board) : Prop where
  parsed : (input.splitOn "\n").filter (· ≠ "") =
    (List.range b.height).map fun (y : Nat) => String.ofList ((List.range b.width).map fun (x : Nat) => b.tile ⟨x, y⟩)

/-! # Part 1  -/

/-- What is still possible at each tile. -/
abbrev Possible := Pos → List Char

def initial (b : Board) : Possible :=
  fun p => if b.tile p = '.' then traces else [b.tile p]

def Fits (b : Board) (o : Possible) (p : Pos) (c : Char) : Prop :=
  ∀ d : Dir,
    let q := move p d
    (¬b.inside q → d ∉ directions c) ∧
    (b.inside q → ∃ c' ∈ o q, Compatible c d c')

/-- What is left possible at each tile after deducing as much as possible. -/
structure Deduced (b : Board) (o : Possible) : Prop where
  valid : ∀ p : b.Cell, o p ⊆ initial b p
  nodup : ∀ p : b.Cell, (o p).Nodup
  fit : ∀ p : b.Cell, ∀ c ∈ o p, Fits b o p c
  /-- `o` is as large as possible: any other valid `o'` ⊆ `o`. -/
  largest : ∀ o' : Possible, (∀ p : b.Cell, o' p ⊆ initial b p) →
    (∀ p : b.Cell, ∀ c ∈ o' p, Fits b o' p c) → ∀ p : b.Cell, o' p ⊆ o p

structure Part1Spec (b : Board) (n : Int) : Prop where
  /-- The time of `b` where the tiles with a single possibility left get it. -/
  time : ∃ o, Deduced b o ∧
    n = printTime { b with tile := fun p => match o p with | [c] => c | _ => '.' }

theorem part1_correct (input : String) (b : Board) (h : InputSpec input b) :
    Part1Spec b (part1 input) := by
  from_proofs1

/-! ## Part 2 . -/

def Board.Linked (b : Board) (p q : Pos) : Prop :=
  ∃ d ∈ directions (b.tile p), move p d = q ∧ d.opposite ∈ directions (b.tile q)

def SingleLoop (b : Board) : Prop :=
  ∃ loop : List Pos,
    loop.Nodup ∧
    (∀ p : b.Cell, b.tile p ∈ traces ↔ p.val ∈ loop) ∧
    ∀ i (h : i < loop.length), b.Linked loop[i] loop[(i + 1) % loop.length]!


structure Part2Spec (b : Board) (n : Int) : Prop where
  time : ∃ w, ValidBoard w ∧ SingleLoop w ∧ DamagedBoard w b ∧ n = printTime w

theorem part2_correct (input : String) (b : Board) (h : InputSpec input b)
    (damaged : ∃ w, ValidBoard w ∧ SingleLoop w ∧ DamagedBoard w b) :
    Part2Spec b (part2 input) := by
  from_proofs2

end Aoc.Y2026.Day09.Spec

import Aoc.Y2026.Day08.Proofs

/-! What the solutions guarantee: the only file to read. `aoc check 8` lists its
theorems, ✓ once proved without `sorry`. Quotes are from the puzzle text. -/

namespace Aoc.Y2026.Day08.Spec

export Aoc.Y2026.Day08 (part1 part2)

structure Puzzle where
  seed : List Char
  start : Nat
  length : Nat

structure InputSpec (input : String) (p : Puzzle) : Prop where
  parsed : (input.splitOn "\n").filter (· ≠ "") =
    [s!"Seed: {String.ofList p.seed}",
     s!"Password start: {p.start + 1}",
     s!"Password length: {p.length}"]
  letters : ∀ c ∈ p.seed, c.isAlpha
  two_letters : 2 ≤ p.seed.length

def IsPassword (p : Puzzle) (password : String) : Prop :=
  let slice (s : List Char) (i n : Nat) := (s.drop i).take n -- the n letters from index i
  let step (s : List Char) (N : Nat) := s ++ (slice s N (N + 1)).reverse
  ∃ n,
    let extended := (List.range n).foldl step p.seed -- the seed after steps 0 … n-1
    let longEnough := p.start + p.length ≤ extended.length
    let readsPwd := password = String.ofList (slice extended p.start p.length)
    longEnough ∧ readsPwd

structure Part1Spec (p : Puzzle) (answer : String) : Prop where
  password : IsPassword p answer

theorem part1_correct (input : String) (p : Puzzle) (h : InputSpec input p) :
    Part1Spec p (part1 input) := by from_proofs

structure Part2Spec (p : Puzzle) (answer : String) : Prop where
  password : IsPassword { p with start := p.start + 100000000000000 } answer

theorem part2_correct (input : String) (p : Puzzle) (h : InputSpec input p) :
    Part2Spec p (part2 input) := by from_proofs

end Aoc.Y2026.Day08.Spec

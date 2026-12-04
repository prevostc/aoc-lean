import Aoc.Y2026.Day04.Proofs

/-! What the solutions guarantee: the only file to read. `aoc check 4` lists its
theorems, ✓ once proved without `sorry`. -/

namespace Aoc.Y2026.Day04.Spec

export Aoc.Y2026.Day04 (part1 part2)

def colors : List Char := ['r', 'o', 'y', 'g', 'b', 'v']

abbrev Color := { c : Char // c ∈ colors }

structure InputSpec (input : String) (bars : List (List Char)) : Prop where
  parsed : input.toList = (bars.map (· ++ ['\n'])).flatten
  some : bars ≠ []
  nonempty : ∀ bar ∈ bars, bar ≠ []
  colored : ∀ bar ∈ bars, ∀ c ∈ bar, c ∈ colors ∨ c = '?'

def Matches (inst : List Color) (bar : List Char) : Prop :=
  let ribbon := (List.replicate bar.length inst).flatten -- print
  inst ≠ [] ∧ ∀ want got, (want, got) ∈ bar.zip ribbon → want = '?' ∨ want = got

def Fewest (bar : List Char) (n : Nat) : Prop :=
  (∃ inst, inst.length = n ∧ Matches inst bar) ∧ ∀ inst, Matches inst bar → n ≤ inst.length

structure Part1Spec (bars : List (List Char)) (n : Nat) : Prop where
  result : ∃ ns, List.Forall₂ Fewest bars ns ∧ n = ns.sum

theorem part1_correct (input : String) (bars : List (List Char)) (h : InputSpec input bars) :
    Part1Spec bars (part1 input) := by from_proofs Proofs.part1_ok

structure Part2Spec (bars : List (List Char)) (n : Nat) : Prop where
  result : Fewest bars.flatten n

theorem part2_correct (input : String) (bars : List (List Char)) (h : InputSpec input bars) :
    Part2Spec bars (part2 input) := by from_proofs Proofs.part2_ok

end Aoc.Y2026.Day04.Spec

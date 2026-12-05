import Aoc.Y2026.Day05.Proofs

/-! What the solutions guarantee: the only file to read. `aoc check 5` lists its
theorems, ✓ once proved without `sorry`. -/

namespace Aoc.Y2026.Day05.Spec

export Aoc.Y2026.Day05 (part1 part2)

inductive Button : Type
  | append (a : Fin 10)
  | mul (k : Nat)
  | div (k : Nat)
  | replace (a b : Fin 10)
  | oct
  | bksp

def screen (v : Nat) : List Char := Nat.toDigits 10 v
def value (ds : List Char) : Nat := Nat.ofDigitChars 10 ds 0

def press (v : Nat) : Button → Nat
  | .append a => value (screen v ++ [Nat.digitChar a])
  | .mul k => v * k
  | .div k => v / k
  | .replace a b =>
    value ((screen v).map fun c => if c = Nat.digitChar a then Nat.digitChar b else c)
  | .oct => value (Nat.toDigits 8 v)
  | .bksp => value (screen v).dropLast

def Button.label : Button → String
  | .append a => s!"[{a}]"
  | .mul k => s!"[*{k}]"
  | .div k => s!"[/{k}]"
  | .replace a b => s!"[{a}->{b}]"
  | .oct => "[oct]"
  | .bksp => "[bksp]"

/-- `Fin 10` assumes that `[a]` and `[a->b]` only use single digits. -/
structure InputSpec (input : String) (buttons : List Button) : Prop where
  parsed : input = " ".intercalate (buttons.map Button.label) ∨
    input = " ".intercalate (buttons.map Button.label) ++ "\n"

/-- `n` is the sum of the numbers reached in at most three presses. -/
structure Part1Spec (buttons : List Button) (reached : List Nat) (n : Nat) : Prop where
  mem : ∀ v, v ∈ reached ↔
    ∃ presses : List Button, presses ⊆ buttons ∧ presses.length ≤ 3 ∧ presses.foldl press 0 = v
  nodup : reached.Nodup
  result : n = reached.sum

theorem part1_correct (input : String) (buttons : List Button) (h : InputSpec input buttons) :
    ∃ reached, Part1Spec buttons reached (part1 input) := by from_proofs1

inductive Reachable (buttons : List Button) : Nat → Prop
  | start : Reachable buttons 0
  | step {v b} : Reachable buttons v → b ∈ buttons → press v b ≤ 9999 →
      Reachable buttons (press v b)

/-- `n` is the sum of the numbers reachable on a four-digit screen. -/
structure Part2Spec (buttons : List Button) (reached : List Nat) (n : Nat) : Prop where
  mem : ∀ v, v ∈ reached ↔ Reachable buttons v
  nodup : reached.Nodup
  result : n = reached.sum

theorem part2_correct (input : String) (buttons : List Button) (h : InputSpec input buttons) :
    ∃ reached, Part2Spec buttons reached (part2 input) := by from_proofs2

end Aoc.Y2026.Day05.Spec

import Aoc.Y2026.Day11.Proofs

/-! What the solutions guarantee: the only file to read. `aoc check 11` lists its
theorems, ✓ once proved without `sorry`. -/

namespace Aoc.Y2026.Day11.Spec

export Aoc.Y2026.Day11 (part1 part2)

inductive Operation
  | add (x : Int)          -- acc = acc + x
  | subtractFrom (x : Int) -- acc = x - acc

inductive Condition
  | always
  | lessThan (y : Int)
  | greaterThan (y : Int)

structure Instruction where
  operation : Operation
  condition : Condition

def Condition.holds (acc : Int) : Condition → Bool
  | .always => true
  | .lessThan y => acc < y
  | .greaterThan y => acc > y

def Instruction.execute (acc : Int) (i : Instruction) : Int :=
  if i.condition.holds acc then
    match i.operation with
    | .add x => acc + x
    | .subtractFrom x => x - acc
  else acc

def run (software : List Instruction) (acc : Int) : Int :=
  software.foldl Instruction.execute acc

def Instruction.text (i : Instruction) : String :=
  let operation := match i.operation with
    | .add x => s!"acc = acc + {x}"
    | .subtractFrom x => s!"acc = {x} - acc"
  let condition := match i.condition with
    | .always => ""
    | .lessThan y => s!" if acc < {y}"
    | .greaterThan y => s!" if acc > {y}"
  operation ++ condition

/-- The input is the software, one instruction per line. -/
def InputSpec (input : String) (software : List Instruction) : Prop :=
  (input.splitOn "\n").filter (· ≠ "") = software.map Instruction.text

/-- The location ID of item 2026. -/
theorem part1_correct (input : String) (software : List Instruction)
    (h : InputSpec input software) :
    part1 input = run software 2026 := by
  from_proofs1

/-- The number of location IDs that hold item 2026. -/
theorem part2_correct (input : String) (software : List Instruction)
    (h : InputSpec input software) :
    ∃ locations : List Int,
      (∀ id, id ∈ locations ↔ run software id = 2026) ∧
      locations.Nodup ∧
      part2 input = locations.length := by
  from_proofs2

end Aoc.Y2026.Day11.Spec

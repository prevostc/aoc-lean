import Aoc.Y2026.Day11.Proofs.Solve

/-! The proofs behind `Spec.lean`. Nothing to read here unless you are curious: the statements
worth reading are in that file.

* `Proofs/Parse.lean`: reading the bytes gives back the instructions the input was written from.
* `Proofs/Sets.lean`: sets given by their boundaries, binary search and counting.
* `Proofs/Solve.lean`: both parts.

What remains here is the glue: `Spec.lean`'s instructions are those of `Proofs/Parse.lean`. -/

set_option hygiene false in
/-- The instructions of `Spec.lean`, as those of the proofs. -/
macro "spec_defs" : tactic =>
  `(tactic| (
    let toIns : Instruction → Aoc.Y2026.Day11.Proofs.Ins := fun i =>
      ⟨match i.operation with | .add _ => false | .subtractFrom _ => true,
       match i.operation with | .add x => x | .subtractFrom x => x,
       match i.condition with
        | .always => .always | .lessThan _ => .less | .greaterThan _ => .greater,
       match i.condition with | .always => 0 | .lessThan y => y | .greaterThan y => y⟩
    have text : ∀ i, (toIns i).text = i.text := by
      rintro ⟨operation, condition⟩
      cases operation <;> cases condition <;> rfl
    have exec : ∀ a i, Aoc.Y2026.Day11.Proofs.Ins.exec a (toIns i) = i.execute a := by
      rintro a ⟨operation, condition⟩
      cases operation <;> cases condition <;> rfl
    have parsed : (input.splitOn "\n").filter (fun s => decide (s ≠ ""))
        = (software.map toIns).map Aoc.Y2026.Day11.Proofs.Ins.text := by
      rw [List.map_map, show Aoc.Y2026.Day11.Proofs.Ins.text ∘ toIns = Instruction.text from
        funext text]
      exact h
    have same : ∀ a, (software.map toIns).foldl Aoc.Y2026.Day11.Proofs.Ins.exec a
        = run software a := by
      intro a
      rw [List.foldl_map]
      unfold run
      congr 1
      funext b i
      exact exec b i))

set_option hygiene false in
/-- Closes the goal of `Spec.part1_correct`. -/
macro "from_proofs1" : tactic =>
  `(tactic| (
    spec_defs
    rw [← same]
    exact Aoc.Y2026.Day11.Proofs.part1_ok input _ parsed))

set_option hygiene false in
/-- Closes the goal of `Spec.part2_correct`. -/
macro "from_proofs2" : tactic =>
  `(tactic| (
    spec_defs
    simp only [← same]
    exact Aoc.Y2026.Day11.Proofs.part2_ok input _ parsed))

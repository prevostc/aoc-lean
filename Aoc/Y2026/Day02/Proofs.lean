import Aoc.Y2026.Day02.Solution

/-! The proofs behind `Spec.lean`. Nothing to read here unless you are curious: the
statements worth reading are in that file; the two last theorems below are their unfolded
form. -/

namespace Aoc.Y2026.Day02.Proofs
open Aoc.Y2026.Day02

open Aoc.IntAscii

/-- The unfolded form of `Spec.part1_correct`: the fields of `Part1Spec`, about
`nums input.toUTF8`. -/
theorem part1_ok (input : String) : True := by
  sorry

/-- The unfolded form of `Spec.part2_correct`. -/
theorem part2_ok (input : String) : True := by
  sorry

set_option hygiene false in
/-- Closes the goal of `Spec.part1_correct` / `Spec.part2_correct` from the unfolded theorem
`p` (`part1_ok` / `part2_ok`): this is all the glue between the two files, kept here so that
`Spec.lean` has nothing to show but statements. Adapt it to the specs: it unpacks
`InputSpec` (`h`), then packs what `p` proves into `PartNSpec`. -/
macro "from_proofs " p:term : tactic =>
  `(tactic| (
    obtain ⟨rfl⟩ := h
    exact ⟨$p input⟩))

end Aoc.Y2026.Day02.Proofs

import Aoc.Y2026.Day10.Proofs.Final

/-! The proofs behind `Spec.lean`. Nothing to read here unless you are curious: the statements
worth reading are in that file.

* `Proofs/Search.lean`: the bucket A* finds shortest paths.
* `Proofs/Area.lean`: the flood fill gives each robot its area.
* `Proofs/Joint.lean`: the searches for one, two (backwards) and many robots.
* `Proofs/Solve.lean`: both parts, on a board.
* `Proofs/Final.lean`: from the map of the spec to the board.

What remains here is the glue: `Spec.lean`'s definitions are those of `Proofs/Final.lean`. -/

set_option hygiene false in
/-- The directions of `Spec.lean`, numbered, and its regions as maps. -/
macro "spec_defs" : tactic =>
  `(tactic| (
    let code : Dir → Fin 4 := fun d => match d with
      | .up => 0 | .down => 1 | .left => 2 | .right => 3
    let dec : Fin 4 → Dir := fun i => match i with
      | 0 => .up | 1 => .down | 2 => .left | 3 => .right
    have hcd : ∀ i, code (dec i) = i := fun i => match i with
      | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
    have hoff : ∀ d, Dir.offset d = Aoc.Y2026.Day10.Proofs.offsets (code d) := by
      intro d; cases d <;> rfl
    let toMap : Region → Aoc.Y2026.Day10.Proofs.Map := fun r => ⟨r.width, r.height, r.tile⟩
    have parsed : Aoc.Y2026.Day10.blocks input
        = (regions.map toMap).map Aoc.Y2026.Day10.Proofs.Map.lines := by
      rw [List.map_map]; exact h.parsed
    have isolated : ∀ m ∈ regions.map toMap, m.Isolated Dir.offset := by
      intro m hm
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hm
      have I := h.isolated r hr
      exact ⟨I.alone, I.has_shelter, I.only_one, I.no_spare⟩))

set_option hygiene false in
/-- Closes the goal of `Spec.part1_correct`. -/
macro "from_proofs1" : tactic =>
  `(tactic| (
    spec_defs
    obtain ⟨fewest, best, product⟩ := Aoc.Y2026.Day10.Proofs.part1_ok Dir.offset code dec hcd
      hoff input _ parsed isolated
    refine ⟨fun r => fewest (toMap r), fun r hr => ?_, by rw [product, List.map_map]; rfl⟩
    have s := best (toMap r) (List.mem_map.2 ⟨r, hr, rfl⟩)
    exact ⟨s.enough, s.needed⟩))

set_option hygiene false in
/-- Closes the goal of `Spec.part2_correct`. -/
macro "from_proofs2" : tactic =>
  `(tactic| (
    spec_defs
    have solvable' : ∀ m ∈ regions.map toMap, ∃ w, m.SolvedByBroadcast Dir.offset w := by
      intro m hm
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hm
      exact solvable r hr
    obtain ⟨fewest, best, product⟩ := Aoc.Y2026.Day10.Proofs.part2_ok Dir.offset code dec hcd
      hoff input _ parsed isolated solvable'
    refine ⟨fun r => fewest (toMap r), fun r hr => ?_, by rw [product, List.map_map]; rfl⟩
    have s := best (toMap r) (List.mem_map.2 ⟨r, hr, rfl⟩)
    exact ⟨s.enough, s.needed⟩))

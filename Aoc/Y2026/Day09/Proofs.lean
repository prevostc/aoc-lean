import Aoc.Y2026.Day09.Proofs.Final

/-! The proofs behind `Spec.lean`. -/

namespace Aoc.Y2026.Day09.Proofs
open Aoc.Y2026.Day09

theorem part1_ok {Dir : Type} (opp : Dir → Dir) (mv : Pos → Dir → Pos) (dirs : Char → List Dir)
    (code : Dir → Nat) (hD : DirOK opp mv dirs code)
    (input : String) (W H : Nat) (tile : Pos → Char) (hp : GParsed input W H tile) :
    ∃ o, GDeduced opp mv dirs W H tile o ∧
      part1 input = gprintTime W H (fun p => match o p with | [c] => c | _ => '.') := by
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · exact part1_empty opp mv dirs input W tile hp
  · exact part1_main opp mv dirs code hD input W H tile hp hH

theorem part2_ok {Dir : Type} (opp : Dir → Dir) (mv : Pos → Dir → Pos) (dirs : Char → List Dir)
    (code : Dir → Nat) (hD : DirOK opp mv dirs code)
    (input : String) (W H : Nat) (tile : Pos → Char) (hp : GParsed input W H tile)
    (hdam : ∃ Ww Hw tw, GValid opp mv dirs Ww Hw tw ∧ GSingleLoop opp mv dirs Ww Hw tw ∧
      GDamaged Ww Hw tw W H tile) :
    ∃ Ww Hw tw, GValid opp mv dirs Ww Hw tw ∧ GSingleLoop opp mv dirs Ww Hw tw ∧
      GDamaged Ww Hw tw W H tile ∧ part2 input = gprintTime Ww Hw tw := by
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · exact part2_empty opp mv dirs input W tile hp hdam
  · exact part2_main opp mv dirs code hD input W H tile hp hH hdam

set_option hygiene false in
/-- `Spec.lean`'s directions satisfy `DirOK`, numbered 0 above, 1 below, 2 left, 3 right. -/
macro "spec_dirs" : tactic =>
  `(tactic| (
    have hD : Aoc.Y2026.Day09.Proofs.DirOK Dir.opposite move directions
        (fun d => match d with | .above => 0 | .below => 1 | .left => 2 | .right => 3) := {
      code_lt := by intro d; cases d <;> decide
      code_inj := by intro d d'; cases d <;> cases d' <;> simp
      code_surj := by
        intro k hk
        match k, hk with
        | 0, _ => exact ⟨.above, rfl⟩
        | 1, _ => exact ⟨.below, rfl⟩
        | 2, _ => exact ⟨.left, rfl⟩
        | 3, _ => exact ⟨.right, rfl⟩
      mv_eq := by intro p d; cases d <;> rfl
      opp_eq := by intro d; cases d <;> rfl
      dirs_eq := by
        intro c d
        simp only [directions, Aoc.Y2026.Day09.Proofs.cdirs]
        split <;> cases d <;> simp_all <;> decide }))

set_option hygiene false in
/-- Closes the goal of `Spec.part1_correct` from `part1_ok`. -/
macro "from_proofs1" : tactic =>
  `(tactic| (
    spec_dirs
    obtain ⟨o, ⟨h1, h2, h3, h4⟩, hn⟩ := Aoc.Y2026.Day09.Proofs.part1_ok _ _ _ _ hD input
      b.width b.height b.tile h.parsed
    exact ⟨⟨o, ⟨h1, h2, h3, h4⟩, hn⟩⟩))

set_option hygiene false in
/-- Closes the goal of `Spec.part2_correct` from `part2_ok`. -/
macro "from_proofs2" : tactic =>
  `(tactic| (
    spec_dirs
    obtain ⟨w, hv, hl, hd⟩ := damaged
    obtain ⟨Ww, Hw, tw, ⟨hc, hco, hb⟩, hl', ⟨hs, hm⟩, hn⟩ :=
      Aoc.Y2026.Day09.Proofs.part2_ok _ _ _ _ hD input b.width b.height b.tile h.parsed
        ⟨w.width, w.height, w.tile, ⟨hv.complete, hv.connected.compatible, hv.connected.borders⟩,
          hl, ⟨hd.sameSize, hd.masked⟩⟩
    exact ⟨⟨⟨Ww, Hw, tw⟩, ⟨hc, ⟨hco, hb⟩⟩, hl', ⟨hs, hm⟩, hn⟩⟩))

end Aoc.Y2026.Day09.Proofs

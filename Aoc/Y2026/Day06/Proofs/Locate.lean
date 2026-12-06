import Aoc.Y2026.Day06.Proofs.Parts

/-! `locate`: the turn that `turns.find?` picks puts the light `q` where the true one does. -/

namespace Aoc.Y2026.Day06.Proofs
open Aoc.Y2026.Day06

theorem locate_spec (f : Frame) (U W : Int × Int) (hUW : (U, W) ∈ turns)
    (h2 : f.place (47, 30) U W 2 = (29, 59)) (h3 : f.place (47, 30) U W 3 = (56, 35))
    (q : Nat) :
    locate f (47, 30) (29, 59) (56, 35) q =
      s!"{(f.place (47, 30) U W q).1},{(f.place (47, 30) U W q).2}" := by
  have hP : (turns.find? fun (u, w) =>
      f.place (47, 30) u w 2 == (29, 59) && f.place (47, 30) u w 3 == (56, 35)).isSome := by
    rw [List.find?_isSome]
    exact ⟨(U, W), hUW, by simp [h2, h3]⟩
  obtain ⟨⟨u, w⟩, hfind⟩ := Option.isSome_iff_exists.1 hP
  have hu := List.find?_some hfind
  have hmem := List.mem_of_find?_eq_some hfind
  have key : f.place (47, 30) u w q = f.place (47, 30) U W q := by
    simp only [Bool.and_eq_true, beq_iff_eq] at hu
    obtain ⟨hu2, hu3⟩ := hu
    simp only [turns, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem hUW
    simp only [Frame.place, Prod.mk.injEq] at hu2 hu3 h2 h3 ⊢
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hUW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (dsimp only at hu2 hu3 h2 h3 ⊢; omega)
  unfold locate
  rw [hfind]
  dsimp only
  rw [key]

end Aoc.Y2026.Day06.Proofs

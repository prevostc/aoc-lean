import Aoc.Y2026.Day09.Proofs.Cut

/-! # The search

Sound: what it returns passes `leaf`. Complete: if some invariant holds at every leaf it reaches,
and at a branching one of the choices keeps it and lowers a measure, it returns something. -/

namespace Aoc.Y2026.Day09.Proofs
open Aoc.Y2026.Day09

set_option linter.deprecated false

theorem popcount_le7 (m : Nat) : popcount m ≤ 7 := by
  rw [popcount_eq]; exact Nat.le_trans List.countP_le_length (by simp)

theorem pickGo_some (D : Array Nat) (i : Nat) (best : Option Nat) (bc : Nat) (j : Nat)
    (hb : ∀ j', best = some j' → j' < D.size ∧ 2 ≤ popcount D[j']!)
    (e : pickGo D i best bc = some j) : j < D.size ∧ 2 ≤ popcount D[j]! := by
  rw [pickGo] at e
  split at e
  · rename_i hi
    simp only at e
    split at e
    · rename_i hc
      split at e
      · cases e; rw [getElem!_pos D i hi]; exact ⟨hi, hc.1⟩
      · exact pickGo_some D (i + 1) (some i) _ j (fun j' e' => by
          cases e'; rw [getElem!_pos D i hi]; exact ⟨hi, hc.1⟩) e
    · exact pickGo_some D (i + 1) best bc j hb e
  · exact hb j e
termination_by D.size - i

theorem pickGo_none (D : Array Nat) (i : Nat) (best : Option Nat) (bc : Nat)
    (hb : best = none → bc = 8 ∧ ∀ j < i, j < D.size → popcount D[j]! < 2)
    (e : pickGo D i best bc = none) : ∀ j < D.size, popcount D[j]! < 2 := by
  rw [pickGo] at e
  split at e
  · rename_i hi
    simp only at e
    split at e
    · split at e
      · simp at e
      · exact pickGo_none D (i + 1) (some i) _ (fun h => by simp at h) e
    · rename_i hc
      refine pickGo_none D (i + 1) best bc (fun h => ?_) e
      obtain ⟨hbc, hj⟩ := hb h
      refine ⟨hbc, fun j hj1 hj2 => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj1 with h1 | rfl
      · exact hj j h1 hj2
      · subst hbc
        rw [getElem!_pos D j hj2]
        have := popcount_le7 D[j]
        exact Classical.byContradiction fun h' => hc ⟨by omega, by omega⟩
  · intro j hj
    cases e
    obtain ⟨_, h⟩ := hb rfl
    exact h j (by omega) hj
termination_by D.size - i

theorem pick_some {D : Array Nat} {j : Nat} (e : pick D = some j) : j < D.size ∧ 2 ≤ popcount D[j]! :=
  pickGo_some D 0 none 8 j (fun _ h => by simp at h) e

theorem pick_none {D : Array Nat} (e : pick D = none) : ∀ j < D.size, popcount D[j]! < 2 :=
  pickGo_none D 0 none 8 (fun _ => ⟨rfl, fun _ h => absurd h (by omega)⟩) e

/-- What `search` returns passes `leaf`. -/
theorem search_sound {prop : Array Nat → Nat → Option (Array Nat)} {leaf : Array Nat → Bool} :
    ∀ fuel D R, search prop leaf fuel D = some R → leaf R = true := by
  intro fuel
  induction fuel with
  | zero => intro D R e; simp [search] at e
  | succ fuel ih =>
    intro D R e
    simp only [search] at e
    split at e
    · split at e
      · cases e; assumption
      · simp at e
    · obtain ⟨s, _, hs⟩ := List.exists_of_findSome?_eq_some e
      split at hs
      · obtain ⟨D', _, hD'⟩ := Option.bind_eq_some_iff.mp hs
        exact ih D' R hD'
      · simp at hs

/-- `search` finds something when one of the choices at each branching keeps an invariant and
lowers a measure, and the invariant makes leaves pass. -/
theorem search_complete {prop : Array Nat → Nat → Option (Array Nat)} {leaf : Array Nat → Bool}
    (Inv : Array Nat → Prop) (μ : Array Nat → Nat)
    (hleaf : ∀ D, Inv D → (∀ i < D.size, popcount D[i]! < 2) → leaf D = true)
    (hbranch : ∀ D i, Inv D → i < D.size → 2 ≤ popcount D[i]! →
      ∃ s < 6, D[i]!.testBit s = true ∧
        ∃ D', prop (D.set! i (1 <<< s)) i = some D' ∧ Inv D' ∧ μ D' < μ D) :
    ∀ fuel D, Inv D → μ D < fuel → search prop leaf fuel D ≠ none := by
  intro fuel
  induction fuel with
  | zero => intro D _ h; omega
  | succ fuel ih =>
    intro D hI hμ
    simp only [search]
    split
    · rename_i e
      rw [if_pos (hleaf D hI (pick_none e))]; simp
    · rename_i i e
      obtain ⟨hi, hpc⟩ := pick_some e
      obtain ⟨s, hs, hb, D', hp, hI', hμ'⟩ := hbranch D i hI hi hpc
      intro hnone
      rw [List.findSome?_eq_none_iff] at hnone
      have := hnone s (List.mem_range.mpr hs)
      rw [if_pos hb, hp] at this
      simp only [Option.bind_some] at this
      exact ih D' hI' (by omega) this

end Aoc.Y2026.Day09.Proofs

import Aoc.Y2026.Day06.Solution

/-! What the three searches of `Solution.lean` over the lights find: `firstCorner`,
`nearestCorner` and `firstMiddle`. -/

namespace Aoc.Y2026.Day06.Proofs
open Aoc.Y2026.Day06

theorem firstCorner_spec (adj : Array (Array Nat)) (k : Nat)
    (h : ∃ i, k ≤ i ∧ i < adj.size ∧ (adj[i]! : Array Nat).size = 2) :
    ∃ a, firstCorner adj k = some a ∧ a < adj.size ∧ (adj[a]! : Array Nat).size = 2 := by
  obtain ⟨i, hki, hi, hs⟩ := h
  have hk : k < adj.size := by omega
  rw [firstCorner, dite_eq_left hk]
  by_cases h2 : (adj[k].size == 2) = true
  · rw [ite_eq_left h2]
    refine ⟨k, rfl, hk, ?_⟩
    rw [getElem!_pos adj k hk]
    simpa using h2
  · rw [ite_eq_right h2]
    have hne : k ≠ i := by
      rintro rfl
      apply h2
      rw [getElem!_pos adj k hk] at hs
      simpa using hs
    exact firstCorner_spec adj (k + 1) ⟨i, by omega, hi, hs⟩
termination_by adj.size - k

/-- What `nearestCorner adj dA a k best` knows: `best` is the corner other than `a` closest to `a`
among the lights before `k` (none if there are none). -/
def NInv (adj : Array (Array Nat)) (dA : Array Nat) (a k : Nat) : Option Nat → Prop
  | none => ∀ j, j < k → j < adj.size → (adj[j]! : Array Nat).size = 2 → j ≠ a → False
  | some b => b < k ∧ b < adj.size ∧ (adj[b]! : Array Nat).size = 2 ∧ b ≠ a ∧
      ∀ j, j < k → j < adj.size → (adj[j]! : Array Nat).size = 2 → j ≠ a → dA[b]! ≤ dA[j]!

theorem nearestCorner_aux (adj : Array (Array Nat)) (dA : Array Nat) (a k : Nat)
    (best : Option Nat) (h : NInv adj dA a k best) :
    ∃ r, nearestCorner adj dA a k best = r ∧ NInv adj dA a adj.size r := by
  rw [nearestCorner.eq_def]
  by_cases hk : k < adj.size
  · rw [dite_eq_left hk]
    by_cases hc : (adj[k].size == 2 && k != a) = true
    · rw [ite_eq_left hc]
      have hs : (adj[k]! : Array Nat).size = 2 := by
        rw [getElem!_pos adj k hk]
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        exact hc.1
      have hka : k ≠ a := by
        simp only [Bool.and_eq_true, bne_iff_ne] at hc
        exact hc.2
      cases best with
      | none =>
        refine nearestCorner_aux adj dA a (k + 1) (some k) ⟨by omega, hk, hs, hka, ?_⟩
        intro j hj hjs hj2 hja
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact (h j hj hjs hj2 hja).elim
        · exact Nat.le_refl _
      | some b =>
        obtain ⟨hbk, hbs, hb2, hba, hmin⟩ := h
        by_cases hlt : dA[k]! < dA[b]!
        · simp only [hlt, ite_true]
          refine nearestCorner_aux adj dA a (k + 1) (some k) ⟨by omega, hk, hs, hka, ?_⟩
          intro j hj hjs hj2 hja
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
          · exact Nat.le_trans (Nat.le_of_lt hlt) (hmin j hj hjs hj2 hja)
          · exact Nat.le_refl _
        · simp only [hlt, ite_false]
          refine nearestCorner_aux adj dA a (k + 1) (some b) ⟨by omega, hbs, hb2, hba, ?_⟩
          intro j hj hjs hj2 hja
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
          · exact hmin j hj hjs hj2 hja
          · exact Nat.not_lt.1 hlt
    · rw [ite_eq_right hc]
      have skip : ∀ j, j = k → j < adj.size → (adj[j]! : Array Nat).size = 2 → j ≠ a → False := by
        rintro j rfl hjs hj2 hja
        apply hc
        rw [getElem!_pos adj j hjs] at hj2
        simp [hj2, hja]
      refine nearestCorner_aux adj dA a (k + 1) best ?_
      cases best with
      | none =>
        intro j hj hjs hj2 hja
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
        · exact h j hj hjs hj2 hja
        · exact skip j hj hjs hj2 hja
      | some b =>
        obtain ⟨hbk, hbs, hb2, hba, hmin⟩ := h
        refine ⟨by omega, hbs, hb2, hba, ?_⟩
        intro j hj hjs hj2 hja
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
        · exact hmin j hj hjs hj2 hja
        · exact (skip j hj hjs hj2 hja).elim
  · rw [dite_eq_right hk]
    refine ⟨best, rfl, ?_⟩
    cases best with
    | none => intro j hj hjs hj2 hja; exact h j (by omega) hjs hj2 hja
    | some b =>
      obtain ⟨hbk, hbs, hb2, hba, hmin⟩ := h
      exact ⟨hbs, hbs, hb2, hba, fun j hj hjs hj2 hja => hmin j (by omega) hjs hj2 hja⟩
termination_by adj.size - k

theorem nearestCorner_spec (adj : Array (Array Nat)) (dA : Array Nat) (a : Nat)
    (h : ∃ j, j < adj.size ∧ (adj[j]! : Array Nat).size = 2 ∧ j ≠ a) :
    ∃ b, nearestCorner adj dA a 0 none = some b ∧ b < adj.size ∧
      (adj[b]! : Array Nat).size = 2 ∧ b ≠ a ∧
      ∀ j, j < adj.size → (adj[j]! : Array Nat).size = 2 → j ≠ a → dA[b]! ≤ dA[j]! := by
  obtain ⟨r, hr, inv⟩ := nearestCorner_aux adj dA a 0 none (fun j hj => by omega)
  rw [hr]
  cases r with
  | none =>
    obtain ⟨j, hj, hj2, hja⟩ := h
    exact (inv j hj hj hj2 hja).elim
  | some b =>
    obtain ⟨_, hbs, hb2, hba, hmin⟩ := inv
    exact ⟨b, rfl, hbs, hb2, hba, fun j hj hj2 hja => hmin j hj hj hj2 hja⟩

theorem firstMiddle_spec (adj : Array (Array Nat)) (dA dB : Array Nat) (side k : Nat)
    (h : ∃ j, k ≤ j ∧ j < adj.size ∧ (adj[j]! : Array Nat).size ≠ 0 ∧
      dA[j]! = side ∧ dB[j]! = side) :
    ∃ m, firstMiddle adj dA dB side k = some m ∧ m < adj.size ∧
      (adj[m]! : Array Nat).size ≠ 0 ∧ dA[m]! = side ∧ dB[m]! = side := by
  obtain ⟨j, hkj, hj, hj0, hjA, hjB⟩ := h
  have hk : k < adj.size := by omega
  rw [firstMiddle, dite_eq_left hk]
  by_cases hc : (adj[k].size != 0 && dA[k]! == side && dB[k]! == side) = true
  · rw [ite_eq_left hc]
    refine ⟨k, rfl, hk, ?_⟩
    rw [getElem!_pos adj k hk]
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hc
    exact ⟨hc.1.1, hc.1.2, hc.2⟩
  · rw [ite_eq_right hc]
    have hne : k ≠ j := by
      rintro rfl
      apply hc
      rw [getElem!_pos adj k hk] at hj0
      simp [hj0, hjA, hjB]
    exact firstMiddle_spec adj dA dB side (k + 1) ⟨j, by omega, hj, hj0, hjA, hjB⟩
termination_by adj.size - k

end Aoc.Y2026.Day06.Proofs

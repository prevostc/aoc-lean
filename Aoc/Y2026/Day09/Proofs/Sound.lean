import Aoc.Y2026.Day09.Proofs.Chars

/-! # Soundness of `propagate`, for any set of protected bits

If the bits `S i k` are consistent (each one supported by protected bits around it) and all in `D`,
`propagate` keeps them all, and fails only if some cell has no protected bit. -/

namespace Aoc.Y2026.Day09.Proofs
open Aoc.Y2026.Day09

def SupportedP (w H : Nat) (S : Nat → Nat → Prop) (i k d : Nat) : Prop :=
  match nbr w H i d with
  | none => compat k d 6 = true
  | some j => ∃ t < 7, S j t ∧ compat k d t = true

def ConsP (w H : Nat) (S : Nat → Nat → Prop) : Prop :=
  ∀ i < w * H, ∀ k < 7, S i k → ∀ d < 4, SupportedP w H S i k d

def SubP (w H : Nat) (S : Nat → Nat → Prop) (D : Array Nat) : Prop :=
  ∀ i < w * H, ∀ k < 7, S i k → D[i]!.testBit k = true

theorem supportedP_mono {w H : Nat} {S : Nat → Nat → Prop} {D : Array Nat} (hs : SubP w H S D)
    {i k d : Nat} (hi : i < w * H) (hd : d < 4) (hsu : SupportedP w H S i k d) :
    Supported w H D i k d := by
  unfold SupportedP at hsu; unfold Supported
  rcases e : nbr w H i d with _ | j <;> simp only [e] at hsu ⊢
  · exact hsu
  · obtain ⟨t, ht, h1, h2⟩ := hsu
    exact ⟨t, ht, hs j (nbr_lt hi hd e) t ht h1, h2⟩

theorem propagate_soundP {w H : Nat} {S : Nat → Nat → Prop} (hS : ConsP w H S) {stop : Bool} :
    ∀ fuel D st, D.size = w * H → SubP w H S D →
      (∀ D', propagate w H stop fuel D st = some D' → SubP w H S D') ∧
      (propagate w H stop fuel D st = none → ∃ i < w * H, ∀ k < 7, ¬S i k) := by
  intro fuel
  induction fuel with
  | zero => intro D st _ hs; simp only [propagate]; exact ⟨fun D' e => by cases e; exact hs, by simp⟩
  | succ fuel ih =>
    intro D st hN hs
    cases hb : st.back? with
    | none => rw [propagate_none hb]; exact ⟨fun D' e => by cases e; exact hs, by simp⟩
    | some i =>
      have keep : i < w * H → ∀ k < 7, S i k → (rev w H D i).testBit k = true := by
        intro hi k hk hb
        rw [rev_testBit hk]
        exact ⟨hs i hi k hk hb, fun d hd => supportedP_mono hs hi hd (hS i hi k hk hb d hd)⟩
      rcases propagate_cases (fuel := fuel) (stop := stop) hb with
        ⟨_, e⟩ | ⟨hc, _, hz, e⟩ | ⟨_, _, e⟩
      · rw [e]; exact ih D _ hN hs
      · rw [e]
        refine ⟨fun D' e => by simp at e, fun _ => ?_⟩
        by_cases hi : i < w * H
        · refine ⟨i, hi, fun k hk hb' => ?_⟩
          have := keep hi k hk hb'
          rw [hz] at this; simp at this
        · exfalso
          have : D[i]! = 0 := getElem!_neg D i (by rw [hN]; exact hi)
          exact hc (by rw [this, rev_eq_zero_of_get this])
      · rw [e]
        apply ih _ _ (by rw [Array.size_set!]; exact hN)
        intro j hj k hk hb
        rw [get!_set!]
        split
        · rename_i e; obtain ⟨rfl, _⟩ := e; exact keep hj k hk hb
        · exact hs j hj k hk hb

theorem propagate_false_ne_none {w H : Nat} :
    ∀ fuel D st, propagate w H false fuel D st ≠ none := by
  intro fuel
  induction fuel with
  | zero => intro D st; simp [propagate]
  | succ fuel ih =>
    intro D st
    cases hb : st.back? with
    | none => rw [propagate_none hb]; simp
    | some i =>
      rcases propagate_cases (fuel := fuel) (stop := false) (D := D) hb with
        ⟨_, e⟩ | ⟨_, h, _, _⟩ | ⟨_, _, e⟩
      · rw [e]; exact ih _ _
      · simp at h
      · rw [e]; exact ih _ _

end Aoc.Y2026.Day09.Proofs

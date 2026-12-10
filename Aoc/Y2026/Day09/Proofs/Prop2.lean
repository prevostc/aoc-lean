import Aoc.Y2026.Day09.Proofs.Search

/-! # `propagate2`: propagation and the single loop rule

It keeps every working bit and never fails; it keeps the size and only clears bits. -/

namespace Aoc.Y2026.Day09.Proofs
open Aoc.Y2026.Day09

set_option linter.deprecated false

/-- `a`'s bits are among `b`'s. -/
def BitsLe (a b : Array Nat) : Prop := ∀ (i k : Nat), a[i]!.testBit k = true → b[i]!.testBit k = true

theorem bitsLe_refl (a : Array Nat) : BitsLe a a := fun _ _ h => h

theorem bitsLe_trans {a b c : Array Nat} (h1 : BitsLe a b) (h2 : BitsLe b c) : BitsLe a c :=
  fun i k h => h2 i k (h1 i k h)

theorem drop_shrink {D D' : Array Nat} {c dc : Nat} {ch : Bool} (e : drop D c dc = some (D', ch)) :
    BitsLe D' D ∧ D'.size = D.size := by
  unfold drop at e
  simp only at e
  split at e
  · cases e; exact ⟨bitsLe_refl _, rfl⟩
  · split at e
    · simp at e
    · cases e
      refine ⟨fun i k h => ?_, by simp⟩
      rw [get!_set!] at h
      split at h
      · rename_i hh; obtain ⟨rfl, _⟩ := hh
        rw [Nat.testBit_and] at h; simp only [Bool.and_eq_true] at h; exact h.1
      · exact h

theorem cutEnd_shrink (w H total n a : Nat) (D : Array Nat) (seen : Array Bool)
    (changed : Array Nat) (D' : Array Nat) (seen' : Array Bool) (ch : Array Nat)
    (e : cutEnd w H total n a D seen changed = some (D', seen', ch)) :
    BitsLe D' D ∧ D'.size = D.size := by
  unfold cutEnd at e
  simp only at e
  split at e
  · cases e; exact ⟨bitsLe_refl _, rfl⟩
  · split at e
    · cases e; exact ⟨bitsLe_refl _, rfl⟩
    · split at e
      · cases e; exact ⟨bitsLe_refl _, rfl⟩
      · split at e
        · cases e; exact ⟨bitsLe_refl _, rfl⟩
        · split at e
          · simp at e
          · rename_i D1 ch1 hd1
            split at e
            · simp at e
            · rename_i D2 ch2 hd2
              cases e
              obtain ⟨h1, s1⟩ := drop_shrink hd1
              obtain ⟨h2, s2⟩ := drop_shrink hd2
              exact ⟨bitsLe_trans h2 h1, by rw [s2, s1]⟩

theorem cutChains_shrink (w H total n : Nat) :
    ∀ (as : List Nat) (D : Array Nat) (seen : Array Bool) (changed : Array Nat)
      (D' : Array Nat) (seen' : Array Bool) (ch : Array Nat),
      cutChains w H total n as D seen changed = some (D', seen', ch) →
      BitsLe D' D ∧ D'.size = D.size := by
  intro as
  induction as with
  | nil => intro D seen changed D' seen' ch e; simp only [cutChains] at e; cases e;
           exact ⟨bitsLe_refl _, rfl⟩
  | cons a as ih =>
    intro D seen changed D' seen' ch e
    simp only [cutChains] at e
    split at e
    · split at e
      · simp at e
      · rename_i D1 seen1 ch1 h1
        obtain ⟨b1, s1⟩ := cutEnd_shrink _ _ _ _ _ _ _ _ _ _ _ h1
        obtain ⟨b2, s2⟩ := ih _ _ _ _ _ _ e
        exact ⟨bitsLe_trans b2 b1, by rw [s2, s1]⟩
    · exact ih _ _ _ _ _ _ e

theorem cut_shrink {w H total : Nat} {D D' : Array Nat} {ch : Array Nat} (e : cut w H total D = some (D', ch)) :
    BitsLe D' D ∧ D'.size = D.size := by
  unfold cut at e
  split at e
  · simp at e
  · rename_i D1 seen1 ch1 hc
    split at e
    · cases e; exact cutChains_shrink _ _ _ _ _ _ _ _ _ _ _ hc
    · simp at e

theorem propagate2_shrink (p : Prob) :
    ∀ fuel D st D', propagate2 p fuel D st = some D' → BitsLe D' D ∧ D'.size = D.size := by
  intro fuel
  induction fuel with
  | zero => intro D st D' e; simp only [propagate2] at e; cases e; exact ⟨bitsLe_refl _, rfl⟩
  | succ fuel ih =>
    intro D st D' e
    simp only [propagate2] at e
    split at e
    · simp at e
    · rename_i D1 h1
      have hs1 := propagate_shrink _ _ _ _ h1
      have hz1 := propagate_size _ _ _ _ h1
      split at e
      · simp at e
      · rename_i D2 ch h2
        obtain ⟨hs2, hz2⟩ := cut_shrink h2
        split at e
        · cases e; exact ⟨bitsLe_trans hs2 hs1, by rw [hz2, hz1]⟩
        · obtain ⟨hs3, hz3⟩ := ih _ _ _ e
          exact ⟨bitsLe_trans hs3 (bitsLe_trans hs2 hs1), by rw [hz3, hz2, hz1]⟩

theorem propagate2_sound {W H : Nat} {tw : Pos → Char} {L : List Nat} (hg : Good W H tw L)
    (p : Prob) (hw : p.w = W) (hh : p.h = H) (htot : L.length = p.total) :
    ∀ fuel D st, D.size = W * H → SubP W H (TB W tw) D →
      ∃ D', propagate2 p fuel D st = some D' ∧ SubP W H (TB W tw) D' := by
  intro fuel
  induction fuel with
  | zero => intro D st _ hs; exact ⟨D, rfl, hs⟩
  | succ fuel ih =>
    intro D st hN hs
    simp only [propagate2]
    rw [hw, hh]
    obtain ⟨hsome, hnone⟩ := propagate_soundP hg.cons (stop := true) (40 * D.size + 8) D st hN hs
    cases e : propagate W H true (40 * D.size + 8) D st with
    | none =>
      exfalso
      obtain ⟨i, hi, h⟩ := hnone e
      obtain ⟨⟨k, hk⟩, _⟩ := hg.comp i hi
      exact h k hk.1 hk
    | some D1 =>
      simp only
      have hs1 := hsome D1 e
      have hz1 : D1.size = W * H := by rw [propagate_size _ _ _ _ e, hN]
      obtain ⟨D2, ch, e2, hs2, hz2⟩ := cut_sound hg p.total htot D1 hz1 hs1
      rw [e2]
      simp only
      split
      · exact ⟨D2, rfl, hs2⟩
      · exact ih D2 _ hz2 hs2

end Aoc.Y2026.Day09.Proofs

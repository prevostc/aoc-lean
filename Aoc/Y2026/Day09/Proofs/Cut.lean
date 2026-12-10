import Aoc.Y2026.Day09.Proofs.Walk

/-! # The single loop rule is sound

On a board whose working bits are all still possible, `cut` drops none of them and never fails: a
chain it would close, or a ring it finds, would be a closed set of cells smaller than the loop. -/

namespace Aoc.Y2026.Day09.Proofs
open Aoc.Y2026.Day09

set_option linter.deprecated false

section
variable {W H : Nat} {tw : Pos → Char} {L : List Nat}

/-- What `cut` needs from the working board. -/
structure Good (W H : Nat) (tw : Pos → Char) (L : List Nat) : Prop where
  cons : ConsP W H (TB W tw)
  comp : ∀ i < W * H, (∃ k, TB W tw i k) ∧ wc W tw i ≠ '.'
  loop : LoopN W H tw L

theorem trace_mem_loop (hg : Good W H tw L) {i d : Nat} (hi : i < W * H) (h : Points W tw i d) :
    i ∈ L := (hg.loop.2.1 i).mpr ⟨hi, points_trace h⟩

theorem nbr_inj {i d d' j : Nat} (hi : i < W * H) (hd : d < 4) (hd' : d' < 4)
    (e : nbr W H i d = some j) (e' : nbr W H i d' = some j) : d = d' := by
  rw [nbr_spec hi hd] at e; rw [nbr_spec hi hd'] at e'
  split at e <;> split at e' <;> simp at e e'
  rename_i h1 h2
  have := idxOf_inj h1 h2 (e.trans e'.symm)
  revert this
  obtain _ | _ | _ | _ | d := d <;> obtain _ | _ | _ | _ | d' := d' <;>
    first | omega | (cases posOf W i; simp [moveN]) | skip
  all_goals omega

theorem drop_sound (hg : Good W H tw L) {D : Array Nat} (hs : SubP W H (TB W tw) D) {c dc : Nat}
    (hc : c < W * H) (hdc : dc < 4) (htr : wc W tw c ∈ gtraces) (hnp : ¬Points W tw c dc) :
    ∃ D' ch, drop D c dc = some (D', ch) ∧ SubP W H (TB W tw) D' ∧ D'.size = D.size := by
  obtain ⟨⟨t, ht⟩, hnd⟩ := hg.comp c hc
  have ht6 : t < 6 := by
    obtain ⟨s, hs6, e⟩ := mem_gtraces htr
    unfold TB at ht; rw [← e] at ht; rw [(allowed_shape hs6).mp ht]; exact hs6
  have hbt := hs c hc t ht.1 ht
  have hkeep : (D[c]! &&& suppTab[dc * 128 + 64]!).testBit t = true := by
    rw [Nat.testBit_and, hbt, suppTab_get hdc (by decide)]
    simp only [Bool.true_and]
    rw [suppFn_testBit hdc ht.1]
    refine ⟨6, by decide, by decide, ?_⟩
    rw [compat_six]
    have := cdirs_bitChar ht
    rw [bitChar_self ht hnd] at this
    unfold Points at hnp; rw [this] at hnp
    simpa using hnp
  unfold drop
  simp only
  split
  · exact ⟨D, false, rfl, hs, rfl⟩
  · split
    · rename_i _ h0
      exfalso
      simp only [beq_iff_eq] at h0
      have : (D[c]! &&& suppTab[dc * 128 + 64]! &&& 63).testBit t = true := by
        rw [Nat.testBit_and, hkeep]
        have : ∀ t < 6, (63 : Nat).testBit t = true := by decide
        simp [this t ht6]
      rw [h0] at this; simp at this
    · refine ⟨_, true, rfl, ?_, by simp⟩
      intro j hj k hk hb
      rw [get!_set!]
      split
      · rename_i e; obtain ⟨rfl, _⟩ := e
        have : k = t := by
          unfold TB at hb ht
          rcases char_cases (wc W tw c) with e | ⟨s, hs6, e⟩ | ⟨h1, h2⟩
          · exact absurd e hnd
          · rw [e] at hb ht; rw [(allowed_shape hs6).mp hb, (allowed_shape hs6).mp ht]
          · rw [(allowed_other h1 h2).mp hb, (allowed_other h1 h2).mp ht]
        subst this; exact hkeep
      · exact hs j hj k hk hb

theorem dirTo_spec {a b e : Nat} (h : dirTo W H a b = some e) : e < 4 ∧ nbr W H a e = some b := by
  unfold dirTo at h
  have := List.find?_some h
  have hm := List.mem_of_find?_eq_some h
  exact ⟨List.mem_range.mp hm, by simpa using this⟩

/-- `cutEnd` keeps every working bit. -/
theorem cutEnd_sound (hg : Good W H tw L) (total : Nat) (htot : L.length = total) (a : Nat)
    (ha : a < W * H) (D : Array Nat) (seen : Array Bool) (changed : Array Nat) (hN : D.size = W * H)
    (hs : SubP W H (TB W tw) D) :
    ∃ D' seen' ch, cutEnd W H total (W * H) a D seen changed = some (D', seen', ch) ∧
      SubP W H (TB W tw) D' ∧ D'.size = W * H := by
  unfold cutEnd
  · simp only
    split
    · exact ⟨_, _, _, rfl, hs, hN⟩
    · rename_i hcond
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hcond
      obtain ⟨hda4, hfda⟩ := popcount1_dir_all _ (forced_lt _) hcond.2
      have pda := target_forced hs hg.comp ha hda4 hfda
      split
      · exact ⟨_, _, _, rfl, hs, hN⟩
      · rename_i c1 ec1
        obtain ⟨path, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
          walk_sound hg.cons hg.comp hs a (W * H) a c1 (lowBit (forcedTab[D[a]! &&& 127]!)) 1
            (seen.set! a true) ha hda4 ec1 pda
        generalize walk W H D a (W * H) a c1 (lowBit (forcedTab[D[a]! &&& 127]!)) 1
          (seen.set! a true) = r at h2 h3 h5 h6 h7 h8 h9 h10 ⊢
        obtain ⟨b, pb, x, len, seen'⟩ := r
        simp only at h2 h3 h5 h6 h7 h8 h9 h10 ⊢
        split
        · exact ⟨_, _, _, rfl, hs, hN⟩
        · rename_i hc2
          simp only [Bool.or_eq_true, beq_iff_eq, not_or, decide_eq_true_eq, Nat.not_le] at hc2
          obtain ⟨⟨⟨hba, hbc1⟩, hpba⟩, hlen⟩ := hc2
          split
          · exact ⟨_, _, _, rfl, hs, hN⟩
          · rename_i e he
            obtain ⟨he4, hae⟩ := dirTo_spec he
            have hb := h4 b h2
            have pbb := target_back hg.cons hg.comp h8 h7 h9 h10
            -- the working board does not connect `a` and `b`
            have hnae : ¬Points W tw a e := by
              intro pe
              have pbe := target_back hg.cons hg.comp ha he4 hae pe
              have hda_e : lowBit (forcedTab[D[a]! &&& 127]!) ≠ e := by
                rintro h; rw [h] at ec1; rw [ec1] at hae; cases hae; exact hbc1 rfl
              have hne_b : x ^^^ 1 ≠ e ^^^ 1 := by
                intro h
                have e1 := nbr_symm h8 h7 h9
                have e2 := nbr_symm ha he4 hae
                rw [h] at e1; rw [e1] at e2; cases e2; exact hpba rfl
              have := loop_le_of_closed hg.loop (a :: path) a (by simp)
                (trace_mem_loop hg ha pda) (fun c hc j hj => by
                  rcases List.mem_cons.mp hc with rfl | hc
                  · rcases partners_two ha hda4 he4 hda_e pda pe hj with e' | e'
                    · rw [ec1] at e'; cases e'; simp [h1]
                    · rw [hae] at e'; cases e'; simp [h2]
                  · by_cases hcb : c = b
                    · subst hcb
                      rcases partners_two hb (xor1_lt h7) (xor1_lt he4) hne_b pbb pbe hj with e' | e'
                      · rw [nbr_symm h8 h7 h9] at e'; cases e'; exact h6
                      · rw [nbr_symm ha he4 hae] at e'; cases e'; simp
                    · exact h5 c hc hcb j hj)
              simp only [List.length_cons] at this
              omega
            have hnbe : ¬Points W tw b (e ^^^ 1) := by
              intro pbe
              have := target_back hg.cons hg.comp hb (xor1_lt he4) (nbr_symm ha he4 hae) pbe
              rw [xor1_xor1 he4] at this
              exact hnae this
            obtain ⟨D1, ch1, hd1, hs1, hsz1⟩ :=
              drop_sound hg hs ha he4 (points_trace pda) hnae
            rw [hd1]; simp only
            obtain ⟨D2, ch2, hd2, hs2, hsz2⟩ :=
              drop_sound hg hs1 hb (xor1_lt he4) (points_trace pbb) hnbe
            rw [hd2]; simp only
            exact ⟨_, _, _, rfl, hs2, by rw [hsz2, hsz1, hN]⟩

/-- `cutChains` keeps every working bit. -/
theorem cutChains_sound (hg : Good W H tw L) (total : Nat) (htot : L.length = total) :
    ∀ (as : List Nat) (D : Array Nat) (seen : Array Bool) (changed : Array Nat),
      D.size = W * H → SubP W H (TB W tw) D →
      ∃ D' seen' ch, cutChains W H total (W * H) as D seen changed = some (D', seen', ch) ∧
        SubP W H (TB W tw) D' ∧ D'.size = W * H := by
  intro as
  induction as with
  | nil => intro D seen changed hN hs; exact ⟨_, _, _, rfl, hs, hN⟩
  | cons a as ih =>
    intro D seen changed hN hs
    simp only [cutChains]
    split
    · rename_i ha
      obtain ⟨D1, seen1, ch1, e1, hs1, hN1⟩ := cutEnd_sound hg total htot a ha D seen changed hN hs
      rw [e1]
      exact ih D1 seen1 ch1 hN1 hs1
    · exact ih D seen changed hN hs

/-- `ringsOk` finds no ring smaller than the loop. -/
theorem ringsOk_true (hg : Good W H tw L) (total : Nat) (htot : L.length = total) (s : Nat)
    (D : Array Nat) (seen : Array Bool) (hs : SubP W H (TB W tw) D) :
    ringsOk W H total (W * H) s D seen = true := by
  rw [ringsOk]
  split
  · rename_i hsn
    simp only
    split
    · exact ringsOk_true hg total htot (s + 1) D seen hs
    · rename_i hcond
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hcond
      obtain ⟨hd04, hfd0⟩ := popcount2_dir_all _ (forced_lt _) hcond.2
      have pd0 := target_forced hs hg.comp hsn hd04 hfd0
      split
      · exact ringsOk_true hg total htot (s + 1) D seen hs
      · rename_i c1 ec1
        obtain ⟨path, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
          walk_sound hg.cons hg.comp hs s (W * H) s c1 (lowBit (forcedTab[D[s]! &&& 127]!)) 1
            (seen.set! s true) hsn hd04 ec1 pd0
        generalize walk W H D s (W * H) s c1 (lowBit (forcedTab[D[s]! &&& 127]!)) 1
          (seen.set! s true) = r at h2 h3 h5 h6 h7 h8 h9 h10 ⊢
        obtain ⟨b, pb, x, len, seen'⟩ := r
        simp only at h2 h3 h5 h6 h7 h8 h9 h10 ⊢
        split
        · rename_i hc2
          exfalso
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at hc2
          obtain ⟨⟨rfl, hpb⟩, hlen⟩ := hc2
          have pbb := target_back hg.cons hg.comp h8 h7 h9 h10
          have hne : lowBit (forcedTab[D[b]! &&& 127]!) ≠ x ^^^ 1 := by
            intro h
            have e1 := nbr_symm h8 h7 h9
            rw [← h, ec1] at e1; cases e1; exact hpb rfl
          have := loop_le_of_closed hg.loop path b h2 (trace_mem_loop hg hsn pd0) (fun c hc j hj => by
            by_cases hcb : c = b
            · subst hcb
              rcases partners_two hsn hd04 (xor1_lt h7) hne pd0 pbb hj with e' | e'
              · rw [ec1] at e'; cases e'; exact h1
              · rw [nbr_symm h8 h7 h9] at e'; cases e'
                rcases List.mem_cons.mp h6 with h | h
                · rw [h]; exact h2
                · exact h
            · have := h5 c hc hcb j hj
              rcases List.mem_cons.mp this with h | h
              · rw [h]; exact h2
              · exact h)
          omega
        · exact ringsOk_true hg total htot (s + 1) D _ hs
  · rfl
termination_by W * H - s

/-- `cut` keeps every working bit, and never fails. -/
theorem cut_sound (hg : Good W H tw L) (total : Nat) (htot : L.length = total) (D : Array Nat)
    (hN : D.size = W * H) (hs : SubP W H (TB W tw) D) :
    ∃ D' ch, cut W H total D = some (D', ch) ∧ SubP W H (TB W tw) D' ∧ D'.size = W * H := by
  unfold cut
  rw [hN]
  obtain ⟨D', seen', ch, e, hs', hN'⟩ := cutChains_sound hg total htot _ D
    (Array.replicate (W * H) false) #[] hN hs
  rw [e]
  simp only
  rw [hN', ringsOk_true hg total htot 0 D' seen' hs', Bool.or_true]
  exact ⟨D', ch, rfl, hs', hN'⟩

end

end Aoc.Y2026.Day09.Proofs

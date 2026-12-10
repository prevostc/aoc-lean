import Aoc.Y2026.Day09.Proofs.Prop2

/-! # The leaves: `valid`

`valid` accepts exactly the masks of a working repair: each tile a single trace or an obstruction,
agreeing with the input and with its neighbours. -/

namespace Aoc.Y2026.Day09.Proofs
open Aoc.Y2026.Day09

set_option linter.deprecated false

/-- The tile a mask of a leaf stands for. -/
def rc (R : Array Nat) (i : Nat) : Char := if R[i]! = 64 then '#' else shapeChar (lowBit R[i]!)

/-- The board of a leaf. -/
def leafBoard (W H : Nat) (R : Array Nat) : Pos → Char :=
  fun q => if GInside W H q then rc R (idxOf W q) else '#'

theorem wc_leafBoard {W H : Nat} {R : Array Nat} {i : Nat} (hi : i < W * H) :
    wc W (leafBoard W H R) i = rc R i := by
  unfold wc leafBoard
  rw [if_pos (ginside_iff.mpr (inside_posOf hi)), idxOf_posOf]

theorem single_mask_all : ∀ m < 64, popcount m = 1 → lowBit m < 6 ∧ m = 1 <<< lowBit m := by simp only [popcount_eq, lowBit_eq]; decide

theorem charMask_hash : charMask '#' = 64 := rfl

theorem testBit_shift {s k : Nat} : (1 <<< s).testBit k = true ↔ k = s := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]; simp [eq_comm]

section
variable {Dir : Type} {opp : Dir → Dir} {mv : Pos → Dir → Pos} {dirs : Char → List Dir}
  {code : Dir → Nat}

/-- Consistent bits on a complete board make it a valid one. -/
theorem gvalid_of_cons (hD : DirOK opp mv dirs code) {W H : Nat} {tw : Pos → Char}
    (hc : GComplete W H tw) (hT : ConsP W H (TB W tw)) : GValid opp mv dirs W H tw := by
  have hb : ∀ p : GCell W H, ∃ k, Allowed (tw p) k := fun p => allowed_of_complete (hc p)
  have hTp : ∀ (p : GCell W H) (k : Nat), Allowed (tw p) k → TB W tw (idxOf W p) k := by
    intro p k hk; unfold TB wc; rw [posOf_idxOf p.2]; exact hk
  refine ⟨hc, fun p q d e => ?_, fun p d hd => ?_⟩
  · obtain ⟨k, hk⟩ := hb p
    have := hT _ (idxOf_lt p.2) k hk.1 (hTp p k hk) (code d) (hD.code_lt d)
    unfold SupportedP at this
    rw [nbr_spec (idxOf_lt p.2) (hD.code_lt d), posOf_idxOf p.2, ← hD.mv_eq, e,
      if_pos (ginside_iff.mp q.2)] at this
    obtain ⟨t, _, ht, hct⟩ := this
    unfold TB wc at ht
    rw [posOf_idxOf q.2] at ht
    rw [gcompatible_iff hD, ← bitChar_self hk (complete_ne_dot (hc p)),
      ← bitChar_self ht (complete_ne_dot (hc q)), cdirs_bitChar hk, cdirs_bitChar ht, ← compat_iff]
    exact hct
  · obtain ⟨k, hk⟩ := hb p
    refine Classical.byContradiction fun hq => ?_
    have := hT _ (idxOf_lt p.2) k hk.1 (hTp p k hk) (code d) (hD.code_lt d)
    unfold SupportedP at this
    rw [nbr_spec (idxOf_lt p.2) (hD.code_lt d), posOf_idxOf p.2, ← hD.mv_eq,
      if_neg (fun h => hq (ginside_iff.mpr h))] at this
    simp only at this
    rw [compat_six] at this
    rw [hD.dirs_eq, ← bitChar_self hk (complete_ne_dot (hc p)), cdirs_bitChar hk] at hd
    rw [this] at hd; simp at hd

end

/-- What `valid` gives about a leaf. -/
theorem valid_sound {p : Prob} {W H : Nat} {tile : Pos → Char} (hw : p.w = W) (hh : p.h = H)
    (hsz : p.base.size = W * H) (hbase : ∀ i < W * H, p.base[i]! = tile (posOf W i))
    {R : Array Nat} (hv : valid p R = true) :
    R.size = W * H ∧ (∀ i < W * H, R[i]! = charMask (rc R i)) ∧
      GComplete W H (leafBoard W H R) ∧ ConsP W H (TB W (leafBoard W H R)) ∧
      GDamaged W H (leafBoard W H R) W H tile := by
  unfold valid at hv
  simp only [allUpTo_eq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hv
  obtain ⟨⟨hR, _⟩, hall⟩ := hv
  rw [hw, hh] at hR hall
  have hcell : ∀ i < W * H, (R[i]! = 64 ∧ p.base[i]! = '#') ∨
      (R[i]! ≠ 64 ∧ popcount R[i]! = 1 ∧ R[i]! < 64 ∧ p.base[i]! ≠ '#' ∧
        (p.base[i]! = '.' ∨ charMask p.base[i]! = R[i]!) ∧
        ∀ d < 4, (sup W H R i d).testBit (lowBit R[i]!) = true) := by
    intro i hi
    have := hall i hi
    by_cases h64 : R[i]! = 64
    · simp only [h64, beq_self_eq_true, if_true, beq_iff_eq] at this
      exact Or.inl ⟨h64, this⟩
    · rw [if_neg h64] at this
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
        bne_iff_ne, ne_eq, Bool.or_eq_true, List.all_eq_true, List.mem_range] at this
      obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, s0⟩, s1⟩, s2⟩, s3⟩ := this
      exact Or.inr ⟨h64, h1, h2, h3, h4, forall_lt4.mpr ⟨s0, s1, s2, s3⟩⟩
  have hexact : ∀ i < W * H, R[i]! = charMask (rc R i) := by
    intro i hi
    unfold rc
    rcases hcell i hi with ⟨h64, _⟩ | ⟨h64, h1, h2, _⟩
    · rw [if_pos h64, h64]; rfl
    · rw [if_neg h64]
      obtain ⟨hl, he⟩ := single_mask_all _ h2 h1
      rw [charMask_shape hl]; exact he
  have hcomplete : GComplete W H (leafBoard W H R) := by
    intro q
    unfold leafBoard; rw [if_pos q.2]; unfold rc
    split
    · exact Or.inl rfl
    · rename_i h64
      rcases hcell _ (idxOf_lt q.2) with ⟨h, _⟩ | ⟨_, h1, h2, _⟩
      · exact absurd h h64
      · exact Or.inr (shapeChar_mem (single_mask_all _ h2 h1).1)
  have htb : ∀ i < W * H, ∀ k, TB W (leafBoard W H R) i k ↔ k < 7 ∧ R[i]!.testBit k = true := by
    intro i hi k
    unfold TB Allowed
    rw [wc_leafBoard hi, hexact i hi]
  refine ⟨hR, hexact, hcomplete, ?_, ⟨⟨rfl, rfl⟩, fun q => ?_⟩⟩
  · intro i hi k hk htk d hd
    have hb := ((htb i hi k).mp htk).2
    rcases hcell i hi with ⟨h64, _⟩ | ⟨h64, h1, h2, _, _, h5⟩
    · -- an obstruction: nothing points at it
      have hk6 : k = 6 := by
        rw [h64] at hb
        have : ∀ k < 7, (64 : Nat).testBit k = true → k = 6 := by decide
        exact this k hk hb
      subst hk6
      unfold SupportedP
      rcases e : nbr W H i d with _ | j
      · simp only; rw [compat_six]; simp [dirBits]
      · simp only
        have hj := nbr_lt hi hd e
        rcases hcell j hj with ⟨h64j, _⟩ | ⟨h64j, h1j, h2j, _, _, h5j⟩
        · exact ⟨6, by omega, (htb j hj 6).mpr ⟨by omega, by rw [h64j]; decide⟩, by
            rw [compat_iff]; simp [dirBits]⟩
        · -- `j` is a trace: it does not point back
          have := (sup_testBit (xor1_lt hd) (Nat.lt_of_lt_of_le (single_mask_all _ h2j h1j).1
            (by omega))).mp (h5j _ (xor1_lt hd))
          unfold Supported at this
          rw [nbr_symm hi hd e] at this
          obtain ⟨t, ht, hbt, hct⟩ := this
          rw [h64] at hbt
          have : t = 6 := by
            have : ∀ k < 7, (64 : Nat).testBit k = true → k = 6 := by decide
            exact this t ht hbt
          subst this
          refine ⟨lowBit R[j]!, Nat.lt_of_lt_of_le (single_mask_all _ h2j h1j).1 (by omega),
            (htb j hj _).mpr ⟨Nat.lt_of_lt_of_le (single_mask_all _ h2j h1j).1 (by omega), ?_⟩, ?_⟩
          · have he := (single_mask_all _ h2j h1j).2
            rw [he, testBit_shift]; rw [← he]
          · rw [compat_six] at hct
            rw [compat_iff, hct]; simp [dirBits]
    · -- a trace
      have hl := single_mask_all _ h2 h1
      have hkl : k = lowBit R[i]! := by
        rw [hl.2, testBit_shift] at hb; exact hb
      subst hkl
      have := (sup_testBit hd hk).mp (h5 d hd)
      unfold Supported at this; unfold SupportedP
      rcases e : nbr W H i d with _ | j <;> simp only [e] at this ⊢
      · exact this
      · obtain ⟨t, ht, hbt, hct⟩ := this
        exact ⟨t, ht, (htb j (nbr_lt hi hd e) t).mpr ⟨ht, hbt⟩, hct⟩
  · have hi := idxOf_lt q.2
    have hbq : tile q = p.base[idxOf W q]! := by rw [hbase _ hi, posOf_idxOf q.2]
    rw [hbq]
    unfold leafBoard; rw [if_pos q.2]
    rcases hcell _ hi with ⟨h64, hb⟩ | ⟨h64, h1, h2, h3, h4, _⟩
    · left; unfold rc; rw [if_pos h64]; exact hb
    · have hl := single_mask_all _ h2 h1
      unfold rc; rw [if_neg h64]
      rcases h4 with h | h
      · right; exact ⟨h, shapeChar_mem hl.1⟩
      · left
        rcases char_cases p.base[idxOf W q]! with e | ⟨s, hs, e⟩ | ⟨ht, hd⟩
        · rw [e, charMask_dot] at h; rw [← h] at h1; exact absurd h1 (by simp only [popcount_eq, lowBit_eq]; decide)
        · rw [e, charMask_shape hs] at h
          rw [e]
          have : s = lowBit R[idxOf W q]! := by
            have h' : 1 <<< s = 1 <<< lowBit R[idxOf W q]! := h.trans hl.2
            have inj : ∀ a < 6, ∀ b < 6, 1 <<< a = 1 <<< b → a = b := by decide
            exact inj s hs _ hl.1 h'
          rw [this]
        · rw [charMask_other ht hd] at h; exact absurd h.symm h64

end Aoc.Y2026.Day09.Proofs

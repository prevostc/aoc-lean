import Aoc.Y2026.Day09.Proofs.Target

/-! # Part 2: what the working board gives

Its bits `TB` are consistent and within the initial masks, its traces form a loop of cells, as many
as the tiles of the input that are not obstructions. -/

namespace Aoc.Y2026.Day09.Proofs
open Aoc.Y2026.Day09

set_option linter.deprecated false

/-- The bits of the working board. -/
def TB (W : Nat) (tw : Pos → Char) (i k : Nat) : Prop := Allowed (wc W tw i) k

theorem bitChar_self {c : Char} {k : Nat} (h : Allowed c k) (hd : c ≠ '.') : bitChar c k = c := by
  rcases char_cases c with rfl | ⟨s, hs, rfl⟩ | ⟨ht, hd'⟩
  · exact absurd rfl hd
  · have := (allowed_shape hs).mp h; subst this; simp [bitChar, hs]
  · have := (allowed_other ht hd').mp h; subst this; simp [bitChar]

theorem allowed_of_complete {c : Char} (h : c = '#' ∨ c ∈ gtraces) : ∃ k, Allowed c k := by
  rcases h with rfl | h
  · exact ⟨6, (allowed_other (by decide) (by decide)).mpr rfl⟩
  · obtain ⟨s, hs, rfl⟩ := mem_gtraces h
    exact ⟨s, (allowed_shape hs).mpr rfl⟩

theorem complete_ne_dot {c : Char} (h : c = '#' ∨ c ∈ gtraces) : c ≠ '.' := by
  rcases h with rfl | h
  · decide
  · obtain ⟨s, hs, rfl⟩ := mem_gtraces h; exact shapeChar_ne_dot hs

theorem getElem!_map_of_lt {α β : Type} [Inhabited α] [Inhabited β] (f : α → β) (l : List α)
    {i : Nat} (hi : i < l.length) : (l.map f)[i]! = f l[i]! := by
  rw [getElem!_pos (l.map f) i (by simpa using hi), getElem!_pos l i hi, List.getElem_map]

section
variable {Dir : Type} {opp : Dir → Dir} {mv : Pos → Dir → Pos} {dirs : Char → List Dir}
  {code : Dir → Nat}

theorem target_cons (hD : DirOK opp mv dirs code) {W H : Nat} {tw : Pos → Char}
    (hv : GValid opp mv dirs W H tw) : ConsP W H (TB W tw) := by
  obtain ⟨hc, hcomp, hbord⟩ := hv
  intro i hi k _ hk dd hdd
  obtain ⟨d, rfl⟩ := hD.code_surj dd hdd
  let p : GCell W H := ⟨posOf W i, inside_posOf hi⟩
  have hcomp_i := hc p
  unfold SupportedP
  rw [nbr_spec hi (hD.code_lt d), ← hD.mv_eq]
  unfold TB wc at *
  by_cases hq : GInside W H (mv p d)
  · rw [if_pos (ginside_iff.mp hq)]
    simp only
    let q : GCell W H := ⟨_, hq⟩
    obtain ⟨t, ht⟩ := allowed_of_complete (hc q)
    refine ⟨t, ht.1, ?_, ?_⟩
    · show Allowed (tw (posOf W (idxOf W (mv p d)))) t
      rw [posOf_idxOf hq]; exact ht
    · have := hcomp p q d rfl
      rw [gcompatible_iff hD] at this
      rw [compat_iff, ← cdirs_bitChar hk, ← cdirs_bitChar ht, bitChar_self hk (complete_ne_dot hcomp_i),
        bitChar_self ht (complete_ne_dot (hc q))]
      exact this
  · rw [if_neg (fun h => hq (ginside_iff.mpr h))]
    simp only
    rw [compat_six, ← cdirs_bitChar hk, bitChar_self hk (complete_ne_dot hcomp_i)]
    cases e : (cdirs (tw (posOf W i))).testBit (code d)
    · rfl
    · exact absurd (hbord p d ((hD.dirs_eq _ _).mpr e)) hq

end

theorem target_sub {W H : Nat} {tw tile : Pos → Char} (hdam : GDamaged W H tw W H tile)
    (init : Array Nat) (hinit : ∀ i < W * H, init[i]! = charMask (tile (posOf W i))) :
    SubP W H (TB W tw) init := by
  intro i hi k _ hk
  rw [hinit i hi]
  rcases hdam.2 ⟨posOf W i, inside_posOf hi⟩ with e | ⟨e1, e2⟩
  · unfold TB wc at hk; rw [← e] at hk; exact hk.2
  · rw [e1, charMask_dot]
    unfold TB wc at hk
    obtain ⟨s, hs, e⟩ := mem_gtraces e2
    rw [← e] at hk
    have := (allowed_shape hs).mp hk; subst this
    have : ∀ s < 6, (63 : Nat).testBit s = true := by decide
    exact this k hs

section
variable {Dir : Type} {opp : Dir → Dir} {mv : Pos → Dir → Pos} {dirs : Char → List Dir}
  {code : Dir → Nat}

theorem loopN_exists (hD : DirOK opp mv dirs code) {W H : Nat} {tw : Pos → Char}
    (hv : GValid opp mv dirs W H tw) (hl : GSingleLoop opp mv dirs W H tw) :
    ∃ L, LoopN W H tw L := by
  obtain ⟨loop, hnd, hmem, hlink⟩ := hl
  obtain ⟨_, _, hbord⟩ := hv
  by_cases hin : ∃ x ∈ loop, GInside W H x
  · obtain ⟨x0, hx0, hin0⟩ := hin
    obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.mp hx0
    have hL : 0 < loop.length := by omega
    have hall : ∀ x ∈ loop, GInside W H x := cyclic_closed j hj (by rw [e]; exact hin0)
      (fun k hk h => by
        obtain ⟨d, hd, e, _⟩ := hlink k hk
        rw [← e]; exact hbord ⟨_, h⟩ d hd)
    refine ⟨loop.map (idxOf W), ?_, ?_, ?_⟩
    · exact nodup_map_on hnd fun x hx y hy e => idxOf_inj (hall x hx) (hall y hy) e
    · intro i
      constructor
      · intro h
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
        refine ⟨idxOf_lt (hall x hx), ?_⟩
        unfold wc; rw [posOf_idxOf (hall x hx)]
        exact (hmem ⟨x, hall x hx⟩).mpr hx
      · rintro ⟨hi, ht⟩
        have := (hmem ⟨posOf W i, inside_posOf hi⟩).mp ht
        exact List.mem_map.mpr ⟨_, this, idxOf_posOf⟩
    · intro k hk
      rw [List.length_map] at hk ⊢
      obtain ⟨d, hd, e, _⟩ := hlink k hk
      have hx := hall _ (List.getElem_mem hk)
      have hy := hall _ (getElem!_mod_mem (k + 1) hL)
      refine ⟨code d, hD.code_lt d, ?_, ?_⟩
      · simp only [List.getElem_map, wc]
        rw [posOf_idxOf hx, ← hD.dirs_eq]; exact hd
      · rw [List.getElem_map, getElem!_map_of_lt _ _ (Nat.mod_lt _ hL),
          nbr_spec (idxOf_lt hx) (hD.code_lt d), posOf_idxOf hx, ← hD.mv_eq, e,
          if_pos (ginside_iff.mp hy)]
  · refine ⟨[], List.nodup_nil, fun i => ?_, fun k hk => absurd hk (by simp)⟩
    simp only [List.not_mem_nil, false_iff]
    rintro ⟨hi, ht⟩
    exact hin ⟨_, (hmem ⟨posOf W i, inside_posOf hi⟩).mp ht, inside_posOf hi⟩

end

/-- The loop has as many cells as the input has tiles that are not obstructions. -/
theorem loop_length {W H : Nat} {tw tile : Pos → Char} {L : List Nat} (hL : LoopN W H tw L)
    (hc : GComplete W H tw) (hdam : GDamaged W H tw W H tile) (base : Array Char)
    (hsz : base.size = W * H) (hbase : ∀ i < W * H, base[i]! = tile (posOf W i)) :
    L.length = base.countP (· ≠ '#') := by
  have hiff : ∀ i < W * H, wc W tw i ∈ gtraces ↔ tile (posOf W i) ≠ '#' := by
    intro i hi
    have hci := hc ⟨posOf W i, inside_posOf hi⟩
    rcases hdam.2 ⟨posOf W i, inside_posOf hi⟩ with e | ⟨e1, e2⟩
    · unfold wc
      rw [e]; simp only at hci ⊢
      rcases hci with h | h
      · rw [h]; decide
      · simp only [h, true_iff]
        obtain ⟨s, hs, e⟩ := mem_gtraces h
        rw [← e]
        have : ∀ s < 6, shapeChar s ≠ '#' := by decide
        exact this s hs
    · unfold wc; rw [e1]; simp only at e2 ⊢; simp [e2]
  let F := (List.range (W * H)).filter (fun i => tile (posOf W i) ≠ '#')
  have hF : ∀ i, i ∈ F ↔ i ∈ L := by
    intro i
    simp only [F, List.mem_filter, List.mem_range, decide_eq_true_eq]
    rw [hL.2.1]
    constructor
    · rintro ⟨hi, h⟩; exact ⟨hi, (hiff i hi).mpr h⟩
    · rintro ⟨hi, h⟩; exact ⟨hi, (hiff i hi).mp h⟩
  have hFn : F.Nodup := List.nodup_range.sublist List.filter_sublist
  have h1 := List.Nodup.length_le_of_subset hL.1 (fun i h => (hF i).mpr h)
  have h2 := List.Nodup.length_le_of_subset hFn (fun i h => (hF i).mp h)
  have hcount : base.countP (· ≠ '#') = F.length := by
    rw [← Array.countP_toList]
    have hl : base.toList = (List.range (W * H)).map (fun i => tile (posOf W i)) := by
      apply List.ext_getElem
      · simp [hsz]
      · intro i h1 _
        simp only [Array.length_toList] at h1
        rw [List.getElem_map, List.getElem_range, Array.getElem_toList,
          ← getElem!_pos base i h1, hbase i (hsz ▸ h1)]
    rw [hl, List.countP_map, List.countP_eq_length_filter]
    rfl
  omega

end Aoc.Y2026.Day09.Proofs

import Aoc.Y2026.Day09.Proofs.Leaves

/-! # Part 2 -/

namespace Aoc.Y2026.Day09.Proofs
open Aoc.Y2026.Day09

set_option linter.deprecated false

section
variable {W H : Nat} {tw : Pos → Char} {L : List Nat}

/-- On the working board, given exactly, `valid` holds. -/
theorem valid_complete (hg : Good W H tw L)
    (hcpl : ∀ i < W * H, wc W tw i = '#' ∨ wc W tw i ∈ gtraces)
    {p : Prob} (hw : p.w = W) (hh : p.h = H) (hsz : p.base.size = W * H) {tile : Pos → Char}
    (hbase : ∀ i < W * H, p.base[i]! = tile (posOf W i)) (hdam : GDamaged W H tw W H tile)
    {D : Array Nat} (hN : D.size = W * H) (hex : ∀ i < W * H, D[i]! = charMask (wc W tw i)) :
    valid p D = true := by
  have hsub : SubP W H (TB W tw) D := by
    intro i hi k _ hk; rw [hex i hi]; exact hk.2
  unfold valid
  simp only [allUpTo_eq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
  rw [hw, hh]
  refine ⟨⟨hN, hsz⟩, fun i hi => ?_⟩
  have hdi := hdam.2 ⟨posOf W i, inside_posOf hi⟩
  rw [← hbase i hi] at hdi
  have hwc : tw (posOf W i) = wc W tw i := rfl
  rw [hwc] at hdi
  rcases trace_or_hash hg hcpl hex hi with ⟨h64, hc⟩ | ⟨s, hs, ec, ed⟩
  · rw [if_pos h64]
    rw [hc] at hdi
    rcases hdi with e | ⟨_, e⟩
    · simp [e]
    · exact absurd e (by decide)
  · have hne : D[i]! ≠ 64 := by rw [ed, ← charMask_shape hs]; exact charMask_ne_64 hs
    rw [if_neg hne]
    obtain ⟨hp1, hlb, hlt⟩ := popcount_charMask_all s hs
    rw [ec] at hdi
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, ne_eq, Bool.or_eq_true,
      List.all_eq_true, List.mem_range]
    have hdir : ∀ d < 4, (sup W H D i d).testBit (lowBit D[i]!) = true := by
      intro d hd
      rw [ed, hlb, sup_testBit hd (by omega)]
      have htb : TB W tw i s := by
        unfold TB; rw [ec]; exact (allowed_shape hs).mpr rfl
      exact supportedP_mono hsub hi hd (hg.cons i hi s (by omega) htb d hd)
    refine ⟨⟨⟨⟨⟨⟨⟨by rw [ed]; exact hp1, by rw [ed]; exact hlt⟩, ?_⟩, ?_⟩, hdir 0 (by omega)⟩,
      hdir 1 (by omega)⟩, hdir 2 (by omega)⟩, hdir 3 (by omega)⟩
    · rcases hdi with e | ⟨e, _⟩
      · rw [e]; exact shapeChar_ne_hash hs
      · rw [e]; decide
    · rcases hdi with e | ⟨e, _⟩
      · right; rw [e, ed, charMask_shape hs]
      · left; exact e

end

theorem single_bit_all : ∀ m < 128, ∀ s < 7, popcount m < 2 → m.testBit s = true → m = 1 <<< s := by
  simp only [popcount_eq, lowBit_eq]
  decide

theorem lt128_of_bits {a b : Nat} (h : ∀ k, a.testBit k = true → b.testBit k = true) (hb : b < 128) :
    a < 128 := by
  have : a = a &&& b := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and]
    cases ha : a.testBit k
    · rfl
    · rw [h k ha]; rfl
  rw [this]; exact Nat.lt_of_le_of_lt Nat.and_le_right hb

/-- A traces count: the cells of a working repair that are traces. -/
theorem traces_length {W H : Nat} {tw tile : Pos → Char} (hc : GComplete W H tw)
    (hdam : GDamaged W H tw W H tile) (base : Array Char) (hsz : base.size = W * H)
    (hbase : ∀ i < W * H, base[i]! = tile (posOf W i)) :
    ((List.range (W * H)).filter (fun i => wc W tw i ∈ gtraces)).length = base.countP (· ≠ '#') := by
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
        rw [← e]; exact shapeChar_ne_hash hs
    · unfold wc; rw [e1]; simp only at e2 ⊢; simp [e2]
  have hcount : base.countP (· ≠ '#') =
      ((List.range (W * H)).filter (fun i => tile (posOf W i) ≠ '#')).length := by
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
  rw [hcount]
  congr 1
  apply List.filter_congr
  intro i hi
  have := hiff i (List.mem_range.mp hi)
  simp only [decide_eq_decide]; exact this

theorem nodup_subset_eq {l1 l2 : List Nat} (h1 : l1.Nodup) (h2 : l2.Nodup) (hs : l1 ⊆ l2)
    (hl : l2.length ≤ l1.length) : l2 ⊆ l1 := by
  intro x hx
  refine Classical.byContradiction fun hn => ?_
  have : (x :: l1).length ≤ l2.length := List.Nodup.length_le_of_subset
    (List.nodup_cons.mpr ⟨hn, h1⟩) (fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact hs hy)
  simp at this; omega

theorem rc_eq (R : Array Nat) (i : Nat) : rc R i = shapeChar (lowBit R[i]!) := by
  unfold rc; split
  · rename_i h; rw [h, show lowBit 64 = 6 by simp only [lowBit_eq]; decide]; rfl
  · rfl

theorem charMask_of_allowed {c : Char} {k : Nat} (h : Allowed c k) (hd : c ≠ '.') :
    charMask c = 1 <<< k := by
  rcases char_cases c with rfl | ⟨s, hs, rfl⟩ | ⟨ht, hd'⟩
  · exact absurd rfl hd
  · rw [(allowed_shape hs).mp h, charMask_shape hs]
  · rw [(allowed_other ht hd').mp h, charMask_other ht hd']; rfl

theorem dot_of_popcount {c : Char} (h : 2 ≤ popcount (charMask c)) : c = '.' := by
  rcases char_cases c with e | ⟨s, hs, rfl⟩ | ⟨ht, hd⟩
  · exact e
  · rw [charMask_shape hs] at h
    have : ∀ s < 6, popcount (1 <<< s) = 1 := by simp only [popcount_eq, lowBit_eq]; decide
    rw [this s hs] at h; omega
  · rw [charMask_other ht hd] at h
    have : popcount 64 = 1 := by simp only [popcount_eq, lowBit_eq]; decide
    rw [this] at h; omega

theorem popcount_mono {a b : Nat} (h : ∀ k, a.testBit k = true → b.testBit k = true) :
    popcount a ≤ popcount b := by
  rw [popcount_eq, popcount_eq]
  apply List.countP_mono_left
  intro k _ hk
  exact h k hk

section
variable {Dir : Type} {opp : Dir → Dir} {mv : Pos → Dir → Pos} {dirs : Char → List Dir}
  {code : Dir → Nat}

theorem linkN_glinked (hD : DirOK opp mv dirs code) {W H : Nat} {tw : Pos → Char} {i j : Nat}
    (hi : i < W * H) (h : LinkN W H tw i j) :
    GLinked opp mv dirs tw (posOf W i) (posOf W j) := by
  obtain ⟨dd, hdd, pi, e, pj⟩ := h
  obtain ⟨d, rfl⟩ := hD.code_surj dd hdd
  refine ⟨d, (hD.dirs_eq _ _).mpr pi, ?_, ?_⟩
  · rw [nbr_spec hi hdd] at e
    split at e
    · rename_i hin; cases e; rw [hD.mv_eq, posOf_idxOf hin]
    · simp at e
  · rw [hD.dirs_eq, hD.opp_eq]; exact pj

/-- What `oneLoop` gives about a valid leaf. -/
theorem oneLoop_sound (hD : DirOK opp mv dirs code) {p : Prob} {W H : Nat} {tile : Pos → Char}
    (hw : p.w = W) (hh : p.h = H) (hsz : p.base.size = W * H)
    (hbase : ∀ i < W * H, p.base[i]! = tile (posOf W i)) {R : Array Nat}
    (hR : R.size = W * H) (hexR : ∀ i < W * H, R[i]! = charMask (rc R i))
    (hc : GComplete W H (leafBoard W H R)) (hT : ConsP W H (TB W (leafBoard W H R)))
    (hdam : GDamaged W H (leafBoard W H R) W H tile) (h1 : oneLoop p R = true) :
    GSingleLoop opp mv dirs W H (leafBoard W H R) := by
  have hwc : ∀ i < W * H, wc W (leafBoard W H R) i = rc R i := fun i hi => wc_leafBoard hi
  have hcpl : ∀ i < W * H, wc W (leafBoard W H R) i = '#' ∨ wc W (leafBoard W H R) i ∈ gtraces :=
    fun i hi => hc ⟨posOf W i, inside_posOf hi⟩
  have hcomp : ∀ i < W * H, (∃ k, TB W (leafBoard W H R) i k) ∧ wc W (leafBoard W H R) i ≠ '.' :=
    fun i hi => ⟨allowed_of_complete (hcpl i hi), complete_ne_dot (hcpl i hi)⟩
  have hex : ∀ i < W * H, R[i]! = charMask (wc W (leafBoard W H R) i) := fun i hi => by
    rw [hwc i hi]; exact hexR i hi
  unfold oneLoop at h1
  rw [hw, hh] at h1
  split at h1
  · -- no trace
    rename_i hfind
    refine ⟨[], List.nodup_nil, fun q => ?_, fun k hk => absurd hk (by simp)⟩
    simp only [List.not_mem_nil, iff_false]
    have hi := idxOf_lt q.2
    have := findUpTo_none _ _ _ hfind (idxOf W q) (Nat.zero_le _) (by rw [hR]; exact hi)
    have h64 : R[idxOf W q]! = 64 := by simpa using this
    unfold leafBoard rc; rw [if_pos q.2, if_pos h64]; decide
  · rename_i s hfind
    have hs := (findUpTo_some _ _ _ _ hfind).1
    have hsm := (findUpTo_some _ _ _ _ hfind).2
    rw [hR] at hsm
    simp only [bne_iff_ne, ne_eq] at hs
    have htr : wc W (leafBoard W H R) s ∈ gtraces := by
      rcases hcpl s hsm with e | e
      · exact absurd (by rw [hex s hsm, e]; rfl) hs
      · exact e
    obtain ⟨k, hk, ek⟩ := mem_gtraces htr
    have hforced : forcedTab[R[s]! &&& 127]! = cdirs (wc W (leafBoard W H R) s) :=
      forced_exact (hcpl s hsm) (hex s hsm)
    rw [hforced] at h1
    have hcd := popcount_cdirs_all k hk
    have hd0 := popcount2_dir_all (cdirs (wc W (leafBoard W H R) s))
      (by rw [← ek, cdirs_shape hk]; exact hcd.2) (by rw [← ek, cdirs_shape hk]; exact hcd.1)
    dsimp only at h1
    split at h1
    · simp at h1
    · rename_i c1 ec1
      split at h1
      · rename_i cells ecells
        simp only [beq_iff_eq] at h1
        have hssz : ((Array.replicate R.size false).set! s true).size = W * H := by simp [hR]
        obtain ⟨hnd, hall, hlink, ⟨h0, hlast0⟩, hlast⟩ := loopCells_sound hT hcomp hcpl hex s _ _ _ _ _
          cells ecells s rfl hsm hd0.1 ec1 hd0.2 (by simp) (by simp [hsm, htr]) hssz
          (fun x hx => by
            rw [get!_set!]
            constructor
            · intro h; split at h
              · rename_i hh; simp [hh.1]
              · rw [getElem!_pos _ x (by simp [hR, hx])] at h; simp at h
            · intro h; simp only [List.mem_singleton] at h; subst h
              rw [if_pos ⟨rfl, by simp [hR, hsm]⟩])
          (by simp) (fun k hk => absurd hk (by simp))
        -- the cells of the loop are all the traces
        let T := (List.range (W * H)).filter (fun i => wc W (leafBoard W H R) i ∈ gtraces)
        have hTn : T.Nodup := List.nodup_range.sublist List.filter_sublist
        have hcT : cells ⊆ T := fun x hx => by
          simp only [T, List.mem_filter, List.mem_range, decide_eq_true_eq]; exact hall x hx
        have hTlen : T.length = p.total := traces_length hc hdam p.base hsz hbase
        have hTc : T ⊆ cells := nodup_subset_eq hnd hTn hcT (by rw [hTlen, h1]; exact Nat.le_refl _)
        have hcpos : ∀ x ∈ cells, x < W * H := fun x hx => (hall x hx).1
        refine ⟨cells.map (posOf W), ?_, fun q => ?_, fun k hk => ?_⟩
        · exact nodup_map_on hnd fun x hx y hy e => by
            have := congrArg (idxOf W) e
            rwa [idxOf_posOf, idxOf_posOf] at this
        · have hi := idxOf_lt q.2
          constructor
          · intro ht
            have : idxOf W q ∈ T := by
              simp only [T, List.mem_filter, List.mem_range, decide_eq_true_eq]
              refine ⟨hi, ?_⟩
              unfold wc; rw [posOf_idxOf q.2]; exact ht
            exact List.mem_map.mpr ⟨_, hTc this, posOf_idxOf q.2⟩
          · intro hm
            obtain ⟨x, hx, ex⟩ := List.mem_map.mp hm
            have := (hall x hx).2
            unfold wc at this; rw [ex] at this; exact this
        · rw [List.length_map] at hk ⊢
          have hL : 0 < cells.length := by omega
          rw [List.getElem_map, getElem!_map_of_lt _ _ (Nat.mod_lt _ hL)]
          have hk' := hcpos _ (List.getElem_mem hk)
          by_cases hk1 : k + 1 < cells.length
          · rw [Nat.mod_eq_of_lt hk1, getElem!_pos cells _ hk1]
            exact linkN_glinked hD hk' (linkN_symm (hcpos _ (List.getElem_mem hk1)) (hlink k hk1))
          · have hkn : k = cells.length - 1 := by omega
            rw [show k + 1 = cells.length by omega, Nat.mod_self, getElem!_pos cells 0 h0]
            have hks : cells[k] = s := by
              rw [List.getLast?_eq_getElem?] at hlast
              have := List.getElem?_eq_some_iff.mp hlast
              obtain ⟨_, e⟩ := this
              subst hkn; exact e
            rw [hks]
            exact linkN_glinked hD hsm (linkN_symm (hcpos _ (List.getElem_mem h0)) hlast0)
      · simp at h1

end

end Aoc.Y2026.Day09.Proofs

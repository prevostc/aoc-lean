import Aoc.Y2026.Day09.Proofs.Part2

/-! # Part 2, put together -/

namespace Aoc.Y2026.Day09.Proofs
open Aoc.Y2026.Day09

set_option linter.deprecated false

theorem allowed_unique {c : Char} {a b : Nat} (ha : Allowed c a) (hb : Allowed c b) (hd : c ≠ '.') :
    a = b := by
  rcases char_cases c with rfl | ⟨s, hs, rfl⟩ | ⟨ht, hd'⟩
  · exact absurd rfl hd
  · rw [(allowed_shape hs).mp ha, (allowed_shape hs).mp hb]
  · rw [(allowed_other ht hd').mp ha, (allowed_other ht hd').mp hb]

theorem sum_map_mono (f g : Nat → Nat) (l : List Nat) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h x (List.mem_cons_self ..)
    have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

section
variable {Dir : Type} (opp : Dir → Dir) (mv : Pos → Dir → Pos) (dirs : Char → List Dir)

theorem part2_empty (input : String) (W : Nat) (tile : Pos → Char) (hp : GParsed input W 0 tile)
    (hdam : ∃ Ww Hw tw, GValid opp mv dirs Ww Hw tw ∧ GSingleLoop opp mv dirs Ww Hw tw ∧
      GDamaged Ww Hw tw W 0 tile) :
    ∃ Ww Hw tw, GValid opp mv dirs Ww Hw tw ∧ GSingleLoop opp mv dirs Ww Hw tw ∧
      GDamaged Ww Hw tw W 0 tile ∧ part2 input = gprintTime Ww Hw tw := by
  obtain ⟨Ww, Hw, tw, hv, hl, hd⟩ := hdam
  obtain ⟨rfl, rfl⟩ := hd.1
  refine ⟨Ww, 0, tw, hv, hl, hd, ?_⟩
  have hlines : (input.splitOn "\n").filter (· ≠ "") = [] := by rw [hp]; rfl
  have hh : (parse input).h = 0 := by simp only [parse]; rw [hlines]; rfl
  have : gprintTime Ww 0 tw = 0 := by unfold gprintTime gcells; simp
  rw [this]
  unfold part2
  simp only
  split
  · unfold time; rw [hh]; simp [sumUpTo]
  · rfl

variable (code : Dir → Nat)

theorem part2_main (hD : DirOK opp mv dirs code)
    (input : String) (W H : Nat) (tile : Pos → Char) (hp : GParsed input W H tile) (hH : 0 < H)
    (hdam : ∃ Ww Hw tw, GValid opp mv dirs Ww Hw tw ∧ GSingleLoop opp mv dirs Ww Hw tw ∧
      GDamaged Ww Hw tw W H tile) :
    ∃ Ww Hw tw, GValid opp mv dirs Ww Hw tw ∧ GSingleLoop opp mv dirs Ww Hw tw ∧
      GDamaged Ww Hw tw W H tile ∧ part2 input = gprintTime Ww Hw tw := by
  obtain ⟨Ww, Hw, tw, hv, hl, hdm⟩ := hdam
  obtain ⟨rfl, rfl⟩ := hdm.1
  obtain ⟨hw, hh, hsz, hbase⟩ := parse_spec hp hH
  -- the input
  have hisz : (parse input).initial.size = Ww * Hw := by simp [Prob.initial, hsz]
  have hinit : ∀ i < Ww * Hw, (parse input).initial[i]! = charMask (tile (posOf Ww i)) := by
    intro i hi
    rw [getElem!_pos _ i (by rw [hisz]; exact hi)]
    simp only [Prob.initial, Array.getElem_map]
    rw [← hbase i hi, getElem!_pos _ i (by rw [hsz]; exact hi)]
  have hsmall : ∀ i : Nat, (parse input).initial[i]! < 128 := by
    intro i
    by_cases hi : i < Ww * Hw
    · rw [hinit i hi]; unfold charMask; split <;> decide
    · rw [getElem!_neg _ i (by rw [hisz]; exact hi)]; decide
  -- the working board
  have hcpl : ∀ i < Ww * Hw, wc Ww tw i = '#' ∨ wc Ww tw i ∈ gtraces :=
    fun i hi => hv.1 ⟨posOf Ww i, inside_posOf hi⟩
  obtain ⟨L, hL⟩ := loopN_exists hD hv hl
  have hg : Good Ww Hw tw L :=
    ⟨target_cons hD hv, fun i hi => ⟨allowed_of_complete (hcpl i hi), complete_ne_dot (hcpl i hi)⟩, hL⟩
  have htot : L.length = (parse input).total := loop_length hL hv.1 hdm _ hsz hbase
  -- the search
  let Inv : Array Nat → Prop := fun D =>
    D.size = Ww * Hw ∧ SubP Ww Hw (TB Ww tw) D ∧ BitsLe D (parse input).initial
  let μ : Array Nat → Nat := fun D => ((List.range (Ww * Hw)).map fun i => popcount D[i]!).sum
  have hexact : ∀ D, Inv D → (∀ i < D.size, popcount D[i]! < 2) →
      ∀ i < Ww * Hw, D[i]! = charMask (wc Ww tw i) := by
    intro D ⟨hN, hs, hb⟩ hpc i hi
    obtain ⟨⟨k, hk⟩, hnd⟩ := hg.comp i hi
    have hbit := hs i hi k hk.1 hk
    have hlt := lt128_of_bits (hb i) (hsmall i)
    rw [single_bit_all _ hlt k hk.1 (hpc i (by rw [hN]; exact hi)) hbit,
      charMask_of_allowed hk hnd]
  have hleaf : ∀ D, Inv D → (∀ i < D.size, popcount D[i]! < 2) →
      (valid (parse input) D && oneLoop (parse input) D) = true := by
    intro D hI hpc
    have hex := hexact D hI hpc
    rw [Bool.and_eq_true]
    exact ⟨valid_complete hg hcpl hw hh hsz hbase hdm hI.1 hex,
      oneLoop_complete hg hcpl hw hh htot hI.1 hex⟩
  have hbranch : ∀ D i, Inv D → i < D.size → 2 ≤ popcount D[i]! →
      ∃ s < 6, D[i]!.testBit s = true ∧
        ∃ D', propagateAt2 (parse input) (D.set! i (1 <<< s)) i = some D' ∧ Inv D' ∧ μ D' < μ D := by
    intro D i ⟨hN, hs, hb⟩ hi hpc
    have hiN : i < Ww * Hw := hN ▸ hi
    obtain ⟨⟨k, hk⟩, hnd⟩ := hg.comp i hiN
    have hdot : tile (posOf Ww i) = '.' := by
      apply dot_of_popcount
      rw [← hinit i hiN]
      exact Nat.le_trans hpc (popcount_mono (hb i))
    have hk6 : k < 6 := by
      rcases hdm.2 ⟨posOf Ww i, inside_posOf hiN⟩ with e | ⟨_, e⟩
      · exfalso; unfold wc at hnd; rw [← e] at hnd; exact hnd hdot
      · obtain ⟨s, hs6, es⟩ := mem_gtraces e
        unfold TB wc at hk; rw [← es] at hk; rw [(allowed_shape hs6).mp hk]; exact hs6
    refine ⟨k, hk6, hs i hiN k hk.1 hk, ?_⟩
    have hN1 : (D.set! i (1 <<< k)).size = Ww * Hw := by rw [Array.size_set!, hN]
    have hsub1 : SubP Ww Hw (TB Ww tw) (D.set! i (1 <<< k)) := by
      intro j hj t ht htb
      rw [get!_set!]
      split
      · rename_i hh'; obtain ⟨rfl, _⟩ := hh'
        rw [allowed_unique htb hk hnd, testBit_shift]
      · exact hs j hj t ht htb
    have hb1 : BitsLe (D.set! i (1 <<< k)) (parse input).initial := by
      intro j t h
      rw [get!_set!] at h
      split at h
      · rename_i hh'; obtain ⟨rfl, _⟩ := hh'
        rw [testBit_shift] at h; subst h
        rw [hinit i hiN, hdot, charMask_dot]
        have : ∀ k < 6, (63 : Nat).testBit k = true := by decide
        exact this t hk6
      · exact hb j t h
    obtain ⟨D', e', hs'⟩ := propagate2_sound hg (parse input) hw hh htot _ _ _ hN1 hsub1
    obtain ⟨hb', hz'⟩ := propagate2_shrink _ _ _ _ _ e'
    refine ⟨D', e', ⟨by rw [hz', hN1], hs', bitsLe_trans hb' hb1⟩, ?_⟩
    have hle : μ D' ≤ μ (D.set! i (1 <<< k)) :=
      sum_map_mono _ _ _ (fun j _ => popcount_mono (hb' j))
    have hupd := sum_map_update (fun j => popcount (D.set! i (1 <<< k))[j]!) (fun j => popcount D[j]!)
      (Ww * Hw) i hiN (fun j hj => by rw [get!_set!, if_neg (by omega)])
    rw [get!_set!, if_pos ⟨rfl, hi⟩, (popcount_charMask_all k hk6).1] at hupd
    show μ D' < μ D
    simp only [μ] at hle ⊢
    omega
  -- the first propagation
  obtain ⟨D0, e0, hs0⟩ := propagate2_sound hg (parse input) hw hh htot (8 * (Ww * Hw) + 8)
    (parse input).initial (Array.range (Ww * Hw)) hisz (target_sub hdm _ hinit)
  obtain ⟨hb0, hz0⟩ := propagate2_shrink _ _ _ _ _ e0
  have hI0 : Inv D0 := ⟨by rw [hz0, hisz], hs0, hb0⟩
  have hμ0 : μ D0 < 7 * (Ww * Hw) + 1 := by
    have := sum_le_mul ((List.range (Ww * Hw)).map fun i => popcount D0[i]!) 7
      (fun x hx => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx; exact popcount_le7 _)
    simp only [List.length_map, List.length_range] at this
    show ((List.range (Ww * Hw)).map fun i => popcount D0[i]!).sum < 7 * (Ww * Hw) + 1
    omega
  have hsearch := search_complete (prop := propagateAt2 (parse input))
    (leaf := fun D => valid (parse input) D && oneLoop (parse input) D) Inv μ hleaf hbranch _ D0 hI0 hμ0
  obtain ⟨R, eR⟩ : ∃ R, search (propagateAt2 (parse input))
      (fun D => valid (parse input) D && oneLoop (parse input) D) (7 * (Ww * Hw) + 1) D0 = some R := by
    cases e : search (propagateAt2 (parse input))
        (fun D => valid (parse input) D && oneLoop (parse input) D) (7 * (Ww * Hw) + 1) D0
    · exact absurd e hsearch
    · exact ⟨_, rfl⟩
  have hleafR := search_sound _ _ _ eR
  simp only [Bool.and_eq_true] at hleafR
  obtain ⟨hR, hexR, hc, hcons, hdamR⟩ := valid_sound hw hh hsz hbase hleafR.1
  refine ⟨Ww, Hw, leafBoard Ww Hw R, gvalid_of_cons hD hc hcons,
    oneLoop_sound hD hw hh hsz hbase hR hexR hc hcons hdamR hleafR.2, hdamR, ?_⟩
  unfold part2
  simp only [hw, hh, e0, Option.bind_some, eR]
  apply time_eq _ _ Ww Hw hw hh
  intro i hi
  rw [baseTime_eq]
  unfold leafBoard
  rw [if_pos (ginside_iff.mpr (inside_posOf hi)), idxOf_posOf, rc_eq]

end

end Aoc.Y2026.Day09.Proofs

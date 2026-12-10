import Aoc.Y2026.Day09.Proofs.LoopCells

/-! # On the working board, the leaf checks pass

The loop of the working board has 0 or at least 3 cells, each connected to exactly the one before
and the one after it; `loopCells` goes once around it (`loopCells_follow`). -/

namespace Aoc.Y2026.Day09.Proofs
open Aoc.Y2026.Day09

set_option linter.deprecated false

section
variable {W H : Nat} {tw : Pos → Char} {L : List Nat}

theorem partner_symm (hg : Good W H tw L) {i j : Nat} (hi : i < W * H) (h : Partner W H tw i j) :
    Partner W H tw j i := by
  obtain ⟨d, hd, pd, e⟩ := h
  exact ⟨d ^^^ 1, xor1_lt hd, target_back hg.cons hg.comp hi hd e pd, nbr_symm hi hd e⟩

theorem partner_points {i j : Nat} (h : Partner W H tw i j) : ∃ d < 4, Points W tw i d ∧
    nbr W H i d = some j := h

theorem loop_lt (hg : Good W H tw L) {x : Nat} (hx : x ∈ L) : x < W * H :=
  ((hg.loop.2.1 x).mp hx).1

theorem loopN_reverse (hg : Good W H tw L) : LoopN W H tw L.reverse := by
  obtain ⟨hnd, hmem, hp⟩ := hg.loop
  have hndr : L.reverse.Nodup := by
    unfold List.Nodup; rw [List.pairwise_reverse]
    exact hnd.imp fun h e => h e.symm
  refine ⟨hndr, fun i => by rw [List.mem_reverse]; exact hmem i, ?_⟩
  intro k hk
  rw [List.length_reverse] at hk ⊢
  have hL : 0 < L.length := by omega
  rw [List.getElem_reverse]
  by_cases hk1 : k + 1 < L.length
  · rw [Nat.mod_eq_of_lt hk1, getElem!_pos L.reverse (k + 1) (by simpa using hk1),
      List.getElem_reverse]
    have := hp (L.length - 1 - (k + 1)) (by omega)
    rw [show L.length - 1 - (k + 1) + 1 = L.length - 1 - k by omega,
      Nat.mod_eq_of_lt (by omega), getElem!_pos L _ (by omega)] at this
    exact partner_symm hg (loop_lt hg (List.getElem_mem _)) this
  · have hkn : k = L.length - 1 := by omega
    subst hkn
    rw [show L.length - 1 + 1 = L.length by omega, Nat.mod_self,
      getElem!_pos L.reverse 0 (by simpa using hL), List.getElem_reverse]
    have := hp (L.length - 1) (by omega)
    rw [show L.length - 1 + 1 = L.length by omega, Nat.mod_self, getElem!_pos L 0 hL] at this
    simp only [Nat.sub_zero, Nat.sub_self]
    exact partner_symm hg (loop_lt hg (List.getElem_mem _)) this

/-- A direction of the working board leads to a tile. -/
theorem points_nbr (hg : Good W H tw L) {i d : Nat} (hi : i < W * H) (hd : d < 4)
    (h : Points W tw i d) : ∃ j, nbr W H i d = some j := by
  rcases e : nbr W H i d with _ | j
  · exfalso
    obtain ⟨⟨k, hk⟩, hnd⟩ := hg.comp i hi
    have := hg.cons i hi k hk.1 hk d hd
    unfold SupportedP at this; rw [e] at this
    simp only at this
    rw [compat_six] at this
    unfold Points at h; rw [← bitChar_self hk hnd, cdirs_bitChar hk] at h
    rw [this] at h; simp at h
  · exact ⟨j, rfl⟩

theorem other_dir_all : ∀ s < 6, ∀ d < 4, (dirBits s).testBit d = true →
    ∃ d' < 4, d' ≠ d ∧ (dirBits s).testBit d' = true := by decide

theorem other_dir {i d : Nat} (h : Points W tw i d) (hd : d < 4) :
    ∃ d' < 4, d' ≠ d ∧ Points W tw i d' := by
  obtain ⟨s, hs, e⟩ := mem_gtraces (points_trace h)
  unfold Points at h ⊢; rw [← e, cdirs_shape hs] at h ⊢
  exact other_dir_all s hs d hd h

/-- The loop has 0 or at least 3 cells. -/
theorem loop_three (hg : Good W H tw L) (hL : 0 < L.length) : 3 ≤ L.length := by
  obtain ⟨hnd, hmem, hp⟩ := hg.loop
  refine Classical.byContradiction fun h => ?_
  have h0 := loop_lt hg (List.getElem_mem hL)
  rcases (show L.length = 1 ∨ L.length = 2 by omega) with h1 | h2
  · have := hp 0 hL
    rw [h1, Nat.mod_self, getElem!_pos L 0 hL] at this
    obtain ⟨d, hd, _, e⟩ := this
    exact nbr_ne h0 hd e rfl
  · have hl1 : 1 < L.length := by omega
    have hne : L[0] ≠ L[1] := fun e => by
      have := (List.Nodup.getElem_inj hnd).mp e; omega
    obtain ⟨d1, hd1, p1, e1⟩ := hp 0 hL
    rw [show (0 + 1) % L.length = 1 by rw [h2], getElem!_pos L 1 hl1] at e1
    obtain ⟨d3, hd3, hne3, p3⟩ := other_dir p1 hd1
    obtain ⟨j, ej⟩ := points_nbr hg h0 hd3 p3
    have hj := nbr_lt h0 hd3 ej
    have pj := target_back hg.cons hg.comp h0 hd3 ej p3
    have hjL : j ∈ L := (hmem j).mpr ⟨hj, points_trace pj⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hjL
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · exact nbr_ne h0 hd3 ej rfl
    · exact hne3 (nbr_inj h0 hd3 hd1 ej e1)

/-- On the loop, a cell connects to exactly the one before and the one after it. -/
theorem partners_exact (hg : Good W H tw L) (h3 : 3 ≤ L.length) {k : Nat} (hk : k < L.length)
    {j : Nat} (hp : Partner W H tw L[k] j) :
    j = L[(k + 1) % L.length]! ∨ j = L[(k + L.length - 1) % L.length]! := by
  obtain ⟨hnd, _, hpl⟩ := hg.loop
  have hL : 0 < L.length := by omega
  have hi := loop_lt hg (List.getElem_mem hk)
  obtain ⟨d1, hd1, p1, e1⟩ := hpl k hk
  have hprev := hpl ((k + L.length - 1) % L.length) (Nat.mod_lt _ hL)
  rw [Nat.mod_add_mod, show k + L.length - 1 + 1 = k + L.length * 1 by omega,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk, getElem!_pos L k hk] at hprev
  obtain ⟨d2, hd2, p2, e2⟩ := partner_symm hg (loop_lt hg (List.getElem_mem _)) hprev
  have hne : d1 ≠ d2 := by
    intro e; subst e
    have e3 := Option.some.inj (e1.symm.trans e2)
    rw [getElem!_pos L _ (Nat.mod_lt _ hL)] at e3
    have := (List.Nodup.getElem_inj hnd).mp e3
    have h1 : (k + 1) % L.length ≠ (k + L.length - 1) % L.length := by
      intro h
      rcases (show k + 1 < L.length ∨ k + 1 = L.length by omega) with hlt | heq
      · rw [Nat.mod_eq_of_lt hlt] at h
        by_cases hk0 : k = 0
        · subst hk0; rw [show 0 + L.length - 1 = L.length - 1 by omega,
            Nat.mod_eq_of_lt (by omega)] at h; omega
        · rw [show k + L.length - 1 = (k - 1) + L.length * 1 by omega, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt (by omega)] at h; omega
      · rw [heq, Nat.mod_self, show k + L.length - 1 = (k - 1) + L.length * 1 by omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)] at h; omega
    exact h1 this
  rcases partners_two hi hd1 hd2 hne p1 p2 hp with e | e
  · rw [e1] at e; cases e; exact Or.inl rfl
  · rw [e2] at e; cases e; right; rw [getElem!_pos L _ (Nat.mod_lt _ hL)]

theorem next_bit_allB : ∀ s < 6, ∀ b1 < 4, ∀ b2 < 4,
    (!(decide (b1 ≠ b2) && (dirBits s).testBit b1 && (dirBits s).testBit b2) ||
      (popcount (dirBits s &&& (15 ^^^ (1 <<< b1))) == 1 &&
        lowBit (dirBits s &&& (15 ^^^ (1 <<< b1))) == b2)) = true := by
  simp only [popcount_eq, lowBit_eq]
  decide

theorem next_bit_all (s : Nat) (hs : s < 6) (b1 : Nat) (h1 : b1 < 4) (b2 : Nat) (h2 : b2 < 4)
    (hne : b1 ≠ b2) (p1 : (dirBits s).testBit b1 = true) (p2 : (dirBits s).testBit b2 = true) :
    popcount (dirBits s &&& (15 ^^^ (1 <<< b1))) = 1 ∧
      lowBit (dirBits s &&& (15 ^^^ (1 <<< b1))) = b2 := by
  have := next_bit_allB s hs b1 h1 b2 h2
  simp only [hne, p1, p2, ne_eq, not_false_eq_true, decide_true, Bool.and_self, Bool.not_true,
    Bool.false_or, Bool.and_eq_true, beq_iff_eq] at this
  exact this

/-- Leaving a trace from one of its directions: the other one. -/
theorem next_bit {i b1 b2 : Nat} (h1 : b1 < 4) (h2 : b2 < 4) (hne : b1 ≠ b2) (p1 : Points W tw i b1)
    (p2 : Points W tw i b2) :
    popcount (cdirs (wc W tw i) &&& (15 ^^^ (1 <<< b1))) = 1 ∧
      lowBit (cdirs (wc W tw i) &&& (15 ^^^ (1 <<< b1))) = b2 := by
  obtain ⟨s, hs, e⟩ := mem_gtraces (points_trace p1)
  unfold Points at p1 p2; rw [← e, cdirs_shape hs] at p1 p2 ⊢
  exact next_bit_all s hs b1 h1 b2 h2 hne p1 p2

theorem mod_ne_of_lt {n a b j0 : Nat} (ha : a < n) (hb : b < n) (hne : a ≠ b) :
    (j0 + a) % n ≠ (j0 + b) % n := by
  intro h
  have hn : 0 < n := by omega
  have e1 := Nat.div_add_mod (j0 + a) n
  have e2 := Nat.div_add_mod (j0 + b) n
  rw [h] at e1
  have : n * ((j0 + a) / n) ≠ n * ((j0 + b) / n) := by omega
  have hq : (j0 + a) / n ≠ (j0 + b) / n := fun h' => this (by rw [h'])
  rcases Nat.lt_or_gt_of_ne hq with hq | hq
  · have : n * ((j0 + a) / n + 1) ≤ n * ((j0 + b) / n) := Nat.mul_le_mul_left _ hq
    rw [Nat.mul_succ] at this
    omega
  · have : n * ((j0 + b) / n + 1) ≤ n * ((j0 + a) / n) := Nat.mul_le_mul_left _ hq
    rw [Nat.mul_succ] at this
    omega

/-- Following the loop `L` forwards, `loopCells` goes once around it. -/
theorem loopCells_follow (hg : Good W H tw L) (h3 : 3 ≤ L.length) {D : Array Nat}
    (hex : ∀ i < W * H, D[i]! = charMask (wc W tw i)) {j0 : Nat} (hj0 : j0 < L.length) :
    ∀ r m fuel arr seen acc, r = L.length - m → 1 ≤ m → m ≤ L.length → L.length - m + 1 ≤ fuel →
      arr < 4 → nbr W H L[(j0 + m - 1) % L.length]! arr = some L[(j0 + m) % L.length]! →
      Points W tw L[(j0 + m - 1) % L.length]! arr → seen.size = W * H →
      (∀ x < W * H, seen[x]! = true ↔ ∃ t < m, x = L[(j0 + t) % L.length]!) →
      acc.length = m →
      ∃ cells, loopCells W H D L[j0] fuel L[(j0 + m) % L.length]! arr seen acc = some cells ∧
        cells.length = L.length := by
  have hL : 0 < L.length := by omega
  have hmem : ∀ t, L[(j0 + t) % L.length]! ∈ L := fun t => getElem!_mod_mem _ hL
  have hlt : ∀ t, L[(j0 + t) % L.length]! < W * H := fun t => loop_lt hg (hmem t)
  have hinj : ∀ a b, a < L.length → b < L.length → a ≠ b →
      L[(j0 + a) % L.length]! ≠ L[(j0 + b) % L.length]! := by
    intro a b ha hb hab e
    rw [getElem!_pos L _ (Nat.mod_lt _ hL), getElem!_pos L _ (Nat.mod_lt _ hL)] at e
    exact mod_ne_of_lt ha hb hab ((List.Nodup.getElem_inj hg.loop.1).mp e)
  have hs : L[j0] = L[(j0 + 0) % L.length]! := by
    rw [Nat.add_zero, Nat.mod_eq_of_lt hj0, getElem!_pos L j0 hj0]
  intro r
  induction r with
  | zero =>
    intro m fuel arr seen acc hr _ hm hf _ _ _ _ _ hacc
    have : m = L.length := by omega
    subst this
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    refine ⟨acc, ?_, hacc⟩
    simp only [loopCells]
    rw [if_pos]
    simp only [beq_iff_eq]
    rw [Nat.add_comm j0, Nat.add_mod_left, Nat.mod_eq_of_lt hj0, getElem!_pos L j0 hj0]
  | succ r ih =>
    intro m fuel arr seen acc hr hm1 hm hf ha hnb pts hssz hseen hacc
    have hmn : m < L.length := by omega
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    obtain ⟨cur, hcur⟩ : ∃ c, c = L[(j0 + m) % L.length]! := ⟨_, rfl⟩
    obtain ⟨prev, hprev⟩ : ∃ c, c = L[(j0 + m - 1) % L.length]! := ⟨_, rfl⟩
    rw [← hcur, ← hprev] at hnb
    rw [← hprev] at pts
    rw [← hcur]
    have hcurN : cur < W * H := by rw [hcur]; exact hlt m
    have hprevN : prev < W * H := by rw [hprev, show j0 + m - 1 = j0 + (m - 1) by omega]; exact hlt _
    have hcs : cur ≠ L[j0] := by
      rw [hs, hcur]; exact hinj m 0 hmn hL (by omega)
    have hseen_cur : seen[cur]! = false := by
      cases e : seen[cur]!
      · rfl
      · obtain ⟨t, ht, et⟩ := (hseen cur hcurN).mp e
        rw [hcur] at et
        exact absurd et (hinj m t hmn (by omega) (by omega))
    -- the next cell of the loop
    have hk := Nat.mod_lt (j0 + m) hL
    obtain ⟨d', hd', pd', ed'⟩ := hg.loop.2.2 ((j0 + m) % L.length) hk
    rw [Nat.mod_add_mod] at ed'
    rw [← getElem!_pos L _ hk, ← hcur] at ed' pd'
    have pb := target_back hg.cons hg.comp hprevN ha hnb pts
    have hne : arr ^^^ 1 ≠ d' := by
      intro e
      have e1 := nbr_symm hprevN ha hnb
      rw [e, ed'] at e1
      have e2 := Option.some.inj e1
      rw [hprev, show j0 + m - 1 = j0 + (m - 1) by omega] at e2
      by_cases hm1' : m + 1 = L.length
      · rw [show j0 + m + 1 = j0 + 0 + L.length * 1 by omega, Nat.add_mul_mod_self_left] at e2
        exact hinj 0 (m - 1) hL (by omega) (by omega) e2
      · rw [show j0 + m + 1 = j0 + (m + 1) by omega] at e2
        exact hinj (m + 1) (m - 1) (by omega) (by omega) (by omega) e2
    obtain ⟨hpop, hlow⟩ := next_bit (xor1_lt ha) hd' hne pb pd'
    have hforced : forcedTab[D[cur]! &&& 127]! = cdirs (wc W tw cur) :=
      forced_exact (by
        rcases (hg.comp cur hcurN).1 with ⟨k, hk⟩
        have := points_trace pd'; exact Or.inr this) (hex cur hcurN)
    simp only [loopCells]
    rw [if_neg (by simp only [beq_iff_eq]; exact hcs), if_neg (by rw [hseen_cur]; simp)]
    rw [hforced, if_pos (by simp only [beq_iff_eq]; exact hpop), hlow]
    rw [show j0 + m + 1 = j0 + (m + 1) by omega] at ed'
    rw [ed']
    simp only
    have := ih (m + 1) fuel d' (seen.set! cur true) (cur :: acc) (by omega) (by omega) (by omega)
      (by omega) hd' (by rw [show j0 + (m + 1) - 1 = j0 + m by omega, ← hcur]; exact ed')
      (by rw [show j0 + (m + 1) - 1 = j0 + m by omega, ← hcur]; exact pd') (by simp [hssz])
      (fun x hx => by
        rw [get!_set!]
        constructor
        · intro h
          split at h
          · rename_i hh; exact ⟨m, by omega, by rw [← hh.1, hcur]⟩
          · obtain ⟨t, ht, et⟩ := (hseen x hx).mp h; exact ⟨t, by omega, et⟩
        · rintro ⟨t, ht, et⟩
          by_cases htm : t = m
          · subst htm; rw [if_pos ⟨by rw [et, hcur], by rw [hssz]; exact hcurN⟩]
          · split
            · rfl
            · exact (hseen x hx).mpr ⟨t, by omega, et⟩)
      (by simp [hacc])
    rw [show j0 + (m + 1) = j0 + m + 1 by omega] at this
    exact this

end

end Aoc.Y2026.Day09.Proofs

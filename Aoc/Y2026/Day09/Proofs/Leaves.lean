import Aoc.Y2026.Day09.Proofs.Complete

/-! # The leaf checks: complete on the working board, and what they give -/

namespace Aoc.Y2026.Day09.Proofs
open Aoc.Y2026.Day09

set_option linter.deprecated false

theorem popcount_charMask_all : ∀ s < 6, popcount (1 <<< s) = 1 ∧ lowBit (1 <<< s) = s ∧ 1 <<< s < 64 := by
  simp only [popcount_eq, lowBit_eq]; decide

theorem popcount_cdirs_all : ∀ s < 6, popcount (dirBits s) = 2 ∧ dirBits s < 16 := by simp only [popcount_eq, lowBit_eq]; decide

theorem shapeChar_ne_hash {s : Nat} (hs : s < 6) : shapeChar s ≠ '#' := by
  have : ∀ s < 6, shapeChar s ≠ '#' := by decide
  exact this s hs

theorem charMask_ne_64 {s : Nat} (hs : s < 6) : charMask (shapeChar s) ≠ 64 := by
  rw [charMask_shape hs]
  have : ∀ s < 6, 1 <<< s ≠ 64 := by decide
  exact this s hs

theorem getElem_idx_eq {l : List Nat} {a b : Nat} (h : a = b) (ha : a < l.length) :
    l[a] = l[b]'(h ▸ ha) := by subst h; rfl

/-- Going backwards around a loop of length `n` from `n - 1 - j0`. -/
theorem rev_index {n j0 : Nat} (hn : 0 < n) (hj0 : j0 < n) (t : Nat) :
    n - 1 - ((n - 1 - j0 + t) % n) = (j0 + n * (t + 1) - t) % n := by
  have h1 := Nat.div_add_mod (n - 1 - j0 + t) n
  have h2 := Nat.mod_lt (n - 1 - j0 + t) hn
  have h3 := Nat.div_add_mod (j0 + n * (t + 1) - t) n
  have h4 := Nat.mod_lt (j0 + n * (t + 1) - t) hn
  have hle : t ≤ n * (t + 1) := by
    calc t ≤ t + 1 := by omega
      _ ≤ n * (t + 1) := Nat.le_mul_of_pos_left _ hn
  generalize (n - 1 - j0 + t) % n = a at *
  generalize (j0 + n * (t + 1) - t) % n = b at *
  generalize (n - 1 - j0 + t) / n = qa at *
  generalize (j0 + n * (t + 1) - t) / n = qb at *
  rw [Nat.mul_add, Nat.mul_one] at h3 hle
  have key : n * qa + n * qb + (a + b + 1) = n * t + n + n := by omega
  have : a + b + 1 = n := by
    rcases Nat.lt_or_ge (qa + qb) (t + 1) with hq | hq
    · have : n * (qa + qb) ≤ n * t := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_add] at this; omega
    · rcases Nat.lt_or_ge (qa + qb) (t + 2) with hq' | hq'
      · have hq2 : qa + qb = t + 1 := by omega
        have : n * qa + n * qb = n * t + n := by rw [← Nat.mul_add, hq2, Nat.mul_add, Nat.mul_one]
        omega
      · have : n * (t + 2) ≤ n * (qa + qb) := Nat.mul_le_mul_left _ hq'
        rw [Nat.mul_add, Nat.mul_add] at this; omega
  omega

section
variable {W H : Nat} {tw : Pos → Char} {L : List Nat}

theorem trace_or_hash (hg : Good W H tw L) (hcpl : ∀ i < W * H, wc W tw i = '#' ∨ wc W tw i ∈ gtraces)
    {D : Array Nat} (hex : ∀ i < W * H, D[i]! = charMask (wc W tw i)) {i : Nat} (hi : i < W * H) :
    (D[i]! = 64 ∧ wc W tw i = '#') ∨ (∃ s < 6, wc W tw i = shapeChar s ∧ D[i]! = 1 <<< s) := by
  rcases hcpl i hi with h | h
  · exact Or.inl ⟨by rw [hex i hi, h]; rfl, h⟩
  · obtain ⟨s, hs, e⟩ := mem_gtraces h
    exact Or.inr ⟨s, hs, e.symm, by rw [hex i hi, ← e, charMask_shape hs]⟩

/-- On the working board, given exactly, `oneLoop` holds. -/
theorem oneLoop_complete (hg : Good W H tw L)
    (hcpl : ∀ i < W * H, wc W tw i = '#' ∨ wc W tw i ∈ gtraces)
    {p : Prob} (hw : p.w = W) (hh : p.h = H) (htot : L.length = p.total)
    {D : Array Nat} (hN : D.size = W * H) (hex : ∀ i < W * H, D[i]! = charMask (wc W tw i)) :
    oneLoop p D = true := by
  unfold oneLoop
  rw [hw, hh]
  split
  · rfl
  · rename_i s hfind
    have hs := (findUpTo_some _ _ _ _ hfind).1
    have hsm := (findUpTo_some _ _ _ _ hfind).2
    rw [hN] at hsm
    simp only [bne_iff_ne, ne_eq] at hs
    rcases trace_or_hash hg hcpl hex hsm with ⟨h64, _⟩ | ⟨k, hk, ek, edk⟩
    · exact absurd h64 hs
    have hsL : s ∈ L := (hg.loop.2.1 s).mpr ⟨hsm, by rw [ek]; exact shapeChar_mem hk⟩
    have hL : 0 < L.length := List.length_pos_of_mem hsL
    have h3 := loop_three hg hL
    obtain ⟨j0, hj0, ej0⟩ := List.mem_iff_getElem.mp hsL
    have hforced : forcedTab[D[s]! &&& 127]! = cdirs (wc W tw s) :=
      forced_exact (hcpl s hsm) (hex s hsm)
    rw [hforced]
    have hcd := popcount_cdirs_all k hk
    have hd0 := popcount2_dir_all (cdirs (wc W tw s)) (by rw [ek, cdirs_shape hk]; exact hcd.2)
      (by rw [ek, cdirs_shape hk]; exact hcd.1)
    have pd0 : Points W tw s _ := hd0.2
    obtain ⟨c1, ec1⟩ := points_nbr hg hsm hd0.1 pd0
    dsimp only
    rw [ec1]
    dsimp only
    have hp1 : Partner W H tw L[j0] c1 := ⟨_, hd0.1, by rw [ej0]; exact pd0, by rw [ej0]; exact ec1⟩
    have hseen : ∀ x < W * H, ((Array.replicate D.size false).set! s true)[x]! = true ↔
        ∃ t < 1, x = L[(j0 + t) % L.length]! := by
      intro x hx
      rw [get!_set!]
      simp only [Nat.lt_one_iff, exists_eq_left, Nat.add_zero, Nat.mod_eq_of_lt hj0,
        getElem!_pos L j0 hj0, ej0]
      constructor
      · intro h; split at h
        · rename_i hh; exact hh.1.symm
        · rw [getElem!_pos _ x (by simp [hN, hx])] at h; simp at h
      · intro h; subst h; rw [if_pos ⟨rfl, by simp [hN, hsm]⟩]
    have hssz : ((Array.replicate D.size false).set! s true).size = W * H := by simp [hN]
    rcases partners_exact hg h3 hj0 hp1 with e | e
    · -- forwards
      obtain ⟨cells, ec, hlen⟩ := loopCells_follow hg h3 hex hj0 (L.length - 1) 1 (p.total + 1)
        _ _ [s] rfl (Nat.le_refl 1) (by omega) (by omega) hd0.1
        (by rw [show j0 + 1 - 1 = j0 by omega, Nat.mod_eq_of_lt hj0, getElem!_pos L j0 hj0, ej0, ec1, e])
        (by rw [show j0 + 1 - 1 = j0 by omega, Nat.mod_eq_of_lt hj0, getElem!_pos L j0 hj0, ej0]; exact pd0)
        hssz hseen rfl
      rw [ej0, ← e] at ec
      rw [ec]; simp [hlen, htot]
    · -- backwards: around the reversed loop
      let hg' : Good W H tw L.reverse := ⟨hg.cons, hg.comp, loopN_reverse hg⟩
      have hj0' : L.length - 1 - j0 < L.reverse.length := by rw [List.length_reverse]; omega
      have es' : L.reverse[L.length - 1 - j0] = s := by
        rw [List.getElem_reverse]; exact (getElem_idx_eq (by omega) _).trans ej0
      have hidx : ∀ t, L.reverse[(L.length - 1 - j0 + t) % L.reverse.length]! =
          L[(j0 + L.length * (t + 1) - t) % L.length]! := by
        intro t
        have hlr : L.reverse.length = L.length := List.length_reverse
        rw [getElem!_pos L.reverse _ (Nat.mod_lt _ (by rw [hlr]; exact hL)), List.getElem_reverse,
          getElem!_pos L _ (Nat.mod_lt _ hL)]
        exact getElem_idx_eq (by rw [hlr]; exact rev_index hL hj0 t) _
      obtain ⟨cells, ec, hlen⟩ := loopCells_follow hg' (by rw [List.length_reverse]; exact h3) hex
        hj0' (L.length - 1) 1 (p.total + 1) _ ((Array.replicate D.size false).set! s true) [s]
        (by rw [List.length_reverse]) (Nat.le_refl 1) (by rw [List.length_reverse]; omega)
        (by rw [List.length_reverse]; omega) hd0.1
        (by
          rw [show L.length - 1 - j0 + 1 - 1 = L.length - 1 - j0 by omega,
            Nat.mod_eq_of_lt hj0', getElem!_pos L.reverse _ hj0', es', ec1, e, hidx 1]
          rw [show j0 + L.length * (1 + 1) - 1 = (j0 + L.length - 1) + L.length * 1 by
            rw [Nat.mul_add, Nat.mul_one]; omega, Nat.add_mul_mod_self_left])
        (by
          rw [show L.length - 1 - j0 + 1 - 1 = L.length - 1 - j0 by omega,
            Nat.mod_eq_of_lt hj0', getElem!_pos L.reverse _ hj0', es']; exact pd0)
        (by rw [hssz])
        (fun x hx => by
          rw [hseen x hx]
          simp only [Nat.lt_one_iff, exists_eq_left, Nat.add_zero]
          rw [Nat.mod_eq_of_lt hj0', getElem!_pos L.reverse _ hj0', es', Nat.mod_eq_of_lt hj0,
            getElem!_pos L j0 hj0, ej0])
        rfl
      rw [es'] at ec
      have hc1 : L.reverse[(L.length - 1 - j0 + 1) % L.reverse.length]! = c1 := by
        rw [hidx 1, e]
        rw [show j0 + L.length * (1 + 1) - 1 = (j0 + L.length - 1) + L.length * 1 by
          rw [Nat.mul_add, Nat.mul_one]; omega, Nat.add_mul_mod_self_left]
      rw [hc1] at ec
      rw [ec]; simp [hlen, htot]

end

end Aoc.Y2026.Day09.Proofs

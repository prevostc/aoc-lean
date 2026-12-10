import Aoc.Y2026.Day09.Proofs.TargetFacts

/-! # Following forced connections

On a working board whose bits are all still possible, `walk` follows real connections: every cell it
goes through, but the last, connects only to the cells before and after it (`walk_sound`). -/

namespace Aoc.Y2026.Day09.Proofs
open Aoc.Y2026.Day09

set_option linter.deprecated false
set_option maxRecDepth 20000

theorem forcedFn_allB : ∀ m < 128, ∀ d < 4, ∀ s < 7,
    (!(forcedFn m).testBit d || !m.testBit s || (decide (s < 6) && (dirBits s).testBit d)) = true := by
  decide

theorem forcedFn_all (m : Nat) (hm : m < 128) (d : Nat) (hd : d < 4) (s : Nat) (hs : s < 7)
    (h1 : (forcedFn m).testBit d = true) (h2 : m.testBit s = true) :
    s < 6 ∧ (dirBits s).testBit d = true := by
  have := forcedFn_allB m hm d hd s hs
  simp only [h1, h2, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this

theorem forcedFn_lt : ∀ m < 128, forcedFn m < 16 := by decide

theorem forcedTab_get {m : Nat} (hm : m < 128) : forcedTab[m]! = forcedFn m := by
  simp only [forcedTab, getElem!_pos (Array.ofFn _) m (by simpa using hm), Array.getElem_ofFn]

/-- What the forced connections of a tile say about each of its options. -/
theorem forced_bit {m d s : Nat} (hd : d < 4) (hs : s < 7)
    (hf : (forcedTab[m &&& 127]!).testBit d = true) (hb : m.testBit s = true) :
    s < 6 ∧ (dirBits s).testBit d = true := by
  have hm : m &&& 127 < 128 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  rw [forcedTab_get hm] at hf
  exact forcedFn_all _ hm d hd s hs hf (by rwa [testBit_and127 hs])

theorem forced_lt (m : Nat) : forcedTab[m &&& 127]! < 16 := by
  have hm : m &&& 127 < 128 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  rw [forcedTab_get hm]; exact forcedFn_lt _ hm

theorem next_dir_all : ∀ f < 16, ∀ b < 4, popcount (f &&& (15 ^^^ (1 <<< b))) = 1 →
    lowBit (f &&& (15 ^^^ (1 <<< b))) < 4 ∧ f.testBit (lowBit (f &&& (15 ^^^ (1 <<< b)))) = true ∧
      lowBit (f &&& (15 ^^^ (1 <<< b))) ≠ b := by
  simp only [popcount_eq, lowBit_eq]
  decide

theorem popcount1_dir_all : ∀ f < 16, popcount f = 1 → lowBit f < 4 ∧ f.testBit (lowBit f) = true := by
  simp only [popcount_eq, lowBit_eq]
  decide

theorem popcount2_dir_all : ∀ f < 16, popcount f = 2 → lowBit f < 4 ∧ f.testBit (lowBit f) = true := by
  simp only [popcount_eq, lowBit_eq]
  decide

section
variable {W H : Nat} {tw : Pos → Char}

/-- The working board points from `i` in direction `d`. -/
def Points (W : Nat) (tw : Pos → Char) (i d : Nat) : Prop := (cdirs (wc W tw i)).testBit d = true

/-- Where the working board points, its neighbour points back. -/
theorem target_back (hT : ConsP W H (TB W tw))
    (hcomp : ∀ i < W * H, (∃ k, TB W tw i k) ∧ wc W tw i ≠ '.')
    {i j d : Nat} (hi : i < W * H) (hd : d < 4) (e : nbr W H i d = some j)
    (hp : Points W tw i d) : Points W tw j (d ^^^ 1) := by
  obtain ⟨⟨k, hk⟩, hnd⟩ := hcomp i hi
  have := hT i hi k hk.1 hk d hd
  unfold SupportedP at this
  rw [e] at this
  obtain ⟨t, _, ht, hc⟩ := this
  have hj := nbr_lt hi hd e
  unfold Points at *
  rw [compat_iff, ← cdirs_bitChar hk, ← cdirs_bitChar ht, bitChar_self hk hnd,
    bitChar_self ht (hcomp j hj).2] at hc
  exact hc.mp hp

/-- A forced direction of a tile is one the working board points to. -/
theorem target_forced (hs : SubP W H (TB W tw) D)
    (hcomp : ∀ i < W * H, (∃ k, TB W tw i k) ∧ wc W tw i ≠ '.')
    {i d : Nat} (hi : i < W * H) (hd : d < 4) (hf : (forcedTab[D[i]! &&& 127]!).testBit d = true) :
    Points W tw i d := by
  obtain ⟨⟨k, hk⟩, hnd⟩ := hcomp i hi
  have hb := hs i hi k hk.1 hk
  obtain ⟨_, hdk⟩ := forced_bit hd hk.1 hf hb
  have := cdirs_bitChar hk
  rw [bitChar_self hk hnd] at this
  unfold Points; rw [this]; exact hdk

theorem points_trace {i d : Nat} (h : Points W tw i d) : wc W tw i ∈ gtraces := by
  refine Classical.byContradiction fun ht => ?_
  unfold Points at h; rw [cdirs_other ht] at h; simp at h

/-- A trace pointing in two different directions connects to nothing else. -/
theorem partners_two (hi : i < W * H) {d1 d2 : Nat} (h1 : d1 < 4) (h2 : d2 < 4) (hne : d1 ≠ d2)
    (p1 : Points W tw i d1) (p2 : Points W tw i d2) {j : Nat} (hp : Partner W H tw i j) :
    nbr W H i d1 = some j ∨ nbr W H i d2 = some j := by
  obtain ⟨d, hd, hb, e⟩ := hp
  rcases two_dirs (points_trace p1) h1 h2 hd hne p1 p2 hb with rfl | rfl
  · exact Or.inl e
  · exact Or.inr e

end

/-- What `walk` does on a board whose working bits are all still possible. -/
theorem walk_sound {W H : Nat} {tw : Pos → Char} {D : Array Nat}
    (hT : ConsP W H (TB W tw)) (hcomp : ∀ i < W * H, (∃ k, TB W tw i k) ∧ wc W tw i ≠ '.')
    (hs : SubP W H (TB W tw) D) (start : Nat) :
    ∀ fuel prev cur arr len seen, prev < W * H → arr < 4 → nbr W H prev arr = some cur →
      Points W tw prev arr →
      let r := walk W H D start fuel prev cur arr len seen
      ∃ path : List Nat, cur ∈ path ∧ r.1 ∈ path ∧ r.2.2.2.1 + 1 = len + path.length ∧
        (∀ c ∈ path, c < W * H) ∧
        (∀ c ∈ path, c ≠ r.1 → ∀ j, Partner W H tw c j → j ∈ prev :: path) ∧
        (r.2.1 ∈ prev :: path) ∧ r.2.2.1 < 4 ∧ r.2.1 < W * H ∧
        nbr W H r.2.1 r.2.2.1 = some r.1 ∧ Points W tw r.2.1 r.2.2.1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro prev cur arr len seen hp ha e pts
    simp only [walk]
    exact ⟨[cur], by simp, by simp, by simp, by simp [nbr_lt hp ha e], by simp,
      by simp, ha, hp, e, pts⟩
  | succ fuel ih =>
    intro prev cur arr len seen hp ha e pts
    have hcur := nbr_lt hp ha e
    have stop : ∃ path : List Nat, cur ∈ path ∧ cur ∈ path ∧ len + 1 = len + path.length ∧
        (∀ c ∈ path, c < W * H) ∧ (∀ c ∈ path, c ≠ cur → ∀ j, Partner W H tw c j → j ∈ prev :: path) ∧
        (prev ∈ prev :: path) ∧ arr < 4 ∧ prev < W * H ∧ nbr W H prev arr = some cur ∧
        Points W tw prev arr :=
      ⟨[cur], by simp, by simp, by simp, by simp [hcur], by simp, by simp, ha, hp, e, pts⟩
    simp only [walk]
    split
    · exact stop
    · split
      · rename_i hpc
        have hpc' : popcount (forcedTab[D[cur]! &&& 127]! &&& (15 ^^^ (1 <<< (arr ^^^ 1)))) = 1 := by
          simpa using hpc
        obtain ⟨hd4, hfd, hne⟩ := next_dir_all _ (forced_lt _) _ (xor1_lt ha) hpc'
        split
        · rename_i c ec
          have pd := target_forced hs hcomp hcur hd4 hfd
          obtain ⟨path, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
            ih cur c _ (len + 1) _ hcur hd4 ec pd
          refine ⟨cur :: path, by simp, List.mem_cons_of_mem _ h2, by simp only [List.length_cons]; omega, ?_, ?_, ?_,
            h7, h8, h9, h10⟩
          · intro x hx; rcases List.mem_cons.mp hx with rfl | hx
            · exact hcur
            · exact h4 x hx
          · intro x hx hxb j hj
            rcases List.mem_cons.mp hx with rfl | hx
            · -- `x` (= `cur`) points back and to `c`
              have pb := target_back hT hcomp hp ha e pts
              rcases partners_two hcur (xor1_lt ha) hd4 (Ne.symm hne) pb pd hj with e' | e'
              · rw [nbr_symm hp ha e] at e'; cases e'; simp
              · rw [ec] at e'; cases e'; simp [h1]
            · have := h5 x hx hxb j hj
              rcases List.mem_cons.mp this with rfl | h
              · simp
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
          · rcases List.mem_cons.mp h6 with h | h
            · rw [h]; simp
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
        · exact stop
      · exact stop

end Aoc.Y2026.Day09.Proofs

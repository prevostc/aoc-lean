import Aoc.Y2026.Day09.Solution

/-! Facts about the tables of the solution, checked by `decide`. -/

namespace Aoc.Y2026.Day09.Proofs
open Aoc.Y2026.Day09

theorem range7 : List.range 7 = [0, 1, 2, 3, 4, 5, 6] := rfl

theorem testBit_and127' {m t : Nat} (ht : t < 7) : (m &&& 127).testBit t = m.testBit t := by
  rw [Nat.testBit_and]
  have : (127 : Nat).testBit t = true := by
    have : ∀ t < 7, (127 : Nat).testBit t = true := by decide
    exact this t ht
  simp [this]

theorem popTab_all : ∀ k < 128, popTab[k]! = popcountL k := by decide +kernel

theorem lowTab_all : ∀ k < 128, lowTab[k]! = lowBitL k := by decide +kernel

theorem popcount_eq (m : Nat) : popcount m = (List.range 7).countP (m.testBit ·) := by
  have hm : m &&& 127 < 128 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  simp only [popcount, popTab_all _ hm, popcountL]
  rw [range7]
  simp only [List.countP_cons, List.countP_nil, testBit_and127' (by decide : 0 < 7),
    testBit_and127' (by decide : 1 < 7), testBit_and127' (by decide : 2 < 7),
    testBit_and127' (by decide : 3 < 7), testBit_and127' (by decide : 4 < 7),
    testBit_and127' (by decide : 5 < 7), testBit_and127' (by decide : 6 < 7)]

theorem lowBit_eq (m : Nat) : lowBit m = ((List.range 7).find? (m.testBit ·)).getD 0 := by
  have hm : m &&& 127 < 128 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  simp only [lowBit, lowTab_all _ hm, lowBitL]
  rw [range7]
  simp only [List.find?_cons, List.find?_nil, testBit_and127' (by decide : 0 < 7),
    testBit_and127' (by decide : 1 < 7), testBit_and127' (by decide : 2 < 7),
    testBit_and127' (by decide : 3 < 7), testBit_and127' (by decide : 4 < 7),
    testBit_and127' (by decide : 5 < 7), testBit_and127' (by decide : 6 < 7)]

theorem allUpTo_eq (f : Nat → Bool) : ∀ n, allUpTo f n = (List.range n).all f := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [allUpTo, ih, List.range_succ, List.all_append, List.all_cons, List.all_nil,
      Bool.and_true]
    exact Bool.and_comm _ _

theorem findUpTo_some (f : Nat → Bool) (n i s : Nat) (h : findUpTo f n i = some s) :
    f s = true ∧ s < n := by
  rw [findUpTo] at h
  split at h
  · split at h
    · cases h; exact ⟨by assumption, by assumption⟩
    · exact findUpTo_some f n (i + 1) s h
  · simp at h
termination_by n - i

theorem findUpTo_none (f : Nat → Bool) (n i : Nat) (h : findUpTo f n i = none) :
    ∀ x, i ≤ x → x < n → f x = false := by
  rw [findUpTo] at h
  split at h
  · split at h
    · simp at h
    · rename_i hi hf
      intro x hx hxn
      rcases Nat.lt_or_eq_of_le hx with hx | rfl
      · exact findUpTo_none f n (i + 1) h x hx hxn
      · simpa using hf
  · intro x hx hxn; omega
termination_by n - i

theorem suppFn_testBit_all : ∀ d < 4, ∀ m < 128, ∀ s < 7,
    (suppFn d m).testBit s = (List.range 7).any (fun t => m.testBit t && compat s d t) := by
  decide

theorem suppFn_lt : ∀ d < 4, ∀ m < 128, suppFn d m < 128 := by decide

theorem suppTab_get {d m : Nat} (hd : d < 4) (hm : m < 128) : suppTab[d * 128 + m]! = suppFn d m := by
  have h : d * 128 + m < 512 := by omega
  simp only [suppTab, getElem!_pos (Array.ofFn _) (d * 128 + m) (by simpa using h),
    Array.getElem_ofFn]
  congr 1 <;> omega

theorem any_range7_congr {f g : Nat → Bool} (h : ∀ t < 7, f t = g t) :
    (List.range 7).any f = (List.range 7).any g := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.any_append, List.any_cons,
    List.any_nil]
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega),
    h 5 (by omega), h 6 (by omega)]

theorem testBit_and127 {m t : Nat} (ht : t < 7) : (m &&& 127).testBit t = m.testBit t := by
  rw [Nat.testBit_and]
  have : (127 : Nat).testBit t = true := by
    have : ∀ t < 7, (127 : Nat).testBit t = true := by decide
    exact this t ht
  simp [this]

theorem suppFn_congr {d m m' : Nat} (h : ∀ t < 7, m.testBit t = m'.testBit t) :
    suppFn d m = suppFn d m' := by
  have e : ∀ s, ((List.range 7).any fun t => m.testBit t && compat s d t) =
      ((List.range 7).any fun t => m'.testBit t && compat s d t) := fun s =>
    any_range7_congr fun t ht => by rw [h t ht]
  simp only [suppFn, e]

/-- Bit `s` of `suppFn d m`: tile `s` agrees in direction `d` with some option of `m`. -/
theorem suppFn_testBit {d m s : Nat} (hd : d < 4) (hs : s < 7) :
    (suppFn d m).testBit s = true ↔ ∃ t < 7, m.testBit t = true ∧ compat s d t = true := by
  have hm : m &&& 127 < 128 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  rw [suppFn_congr (m' := m &&& 127) (fun t ht => (testBit_and127 ht).symm),
    suppFn_testBit_all d hd _ hm s hs]
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true]
  constructor
  · rintro ⟨t, ht, h1, h3⟩; exact ⟨t, ht, by rwa [testBit_and127 ht] at h1, h3⟩
  · rintro ⟨t, ht, h1, h3⟩; exact ⟨t, ht, by rwa [testBit_and127 ht], h3⟩

end Aoc.Y2026.Day09.Proofs

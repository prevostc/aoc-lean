import Aoc.Y2026.Day09.Solution

/-! Facts about the tables of the solution, checked by `decide`. -/

namespace Aoc.Y2026.Day09.Proofs
open Aoc.Y2026.Day09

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

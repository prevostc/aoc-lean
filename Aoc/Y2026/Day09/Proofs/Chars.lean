import Aoc.Y2026.Day09.Proofs.Parse

/-! # Masks and characters

Bit `k` of the mask of a tile whose input character is `c0` stands for `bitChar c0 k`: the trace
`k` for `k < 6`, or `c0` itself (an obstruction, or any other character) for `k = 6`. -/

namespace Aoc.Y2026.Day09.Proofs
open Aoc.Y2026.Day09

theorem shapeChar_mem {k : Nat} (hk : k < 6) : shapeChar k ∈ gtraces := by
  have : ∀ k < 6, shapeChar k ∈ gtraces := by decide
  exact this k hk

theorem shapeChar_inj {k k' : Nat} (hk : k < 6) (hk' : k' < 6) (e : shapeChar k = shapeChar k') :
    k = k' := by
  have : ∀ k < 6, ∀ k' < 6, shapeChar k = shapeChar k' → k = k' := by decide
  exact this k hk k' hk' e

theorem mem_gtraces {c : Char} (hc : c ∈ gtraces) : ∃ k < 6, shapeChar k = c := by
  simp only [gtraces, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by decide, rfl⟩
  · exact ⟨1, by decide, rfl⟩
  · exact ⟨2, by decide, rfl⟩
  · exact ⟨3, by decide, rfl⟩
  · exact ⟨4, by decide, rfl⟩
  · exact ⟨5, by decide, rfl⟩

theorem cdirs_shape {k : Nat} (hk : k < 6) : cdirs (shapeChar k) = dirBits k := by
  have : ∀ k < 6, cdirs (shapeChar k) = dirBits k := by decide
  exact this k hk

theorem cdirs_other {c : Char} (hc : c ∉ gtraces) : cdirs c = 0 := by
  unfold cdirs; split <;> simp_all [gtraces]

theorem charMask_dot : charMask '.' = 63 := rfl

theorem charMask_shape {k : Nat} (hk : k < 6) : charMask (shapeChar k) = 1 <<< k := by
  have : ∀ k < 6, charMask (shapeChar k) = 1 <<< k := by decide
  exact this k hk

theorem charMask_other {c : Char} (hc : c ∉ gtraces) (hd : c ≠ '.') : charMask c = 64 := by
  unfold charMask; split <;> simp_all [gtraces]

def bitChar (c0 : Char) (k : Nat) : Char := if k < 6 then shapeChar k else c0

/-- The bits a tile may have: those of its initial mask. -/
def Allowed (c0 : Char) (k : Nat) : Prop := k < 7 ∧ (charMask c0).testBit k = true

theorem char_cases (c0 : Char) :
    c0 = '.' ∨ (∃ s < 6, c0 = shapeChar s) ∨ (c0 ∉ gtraces ∧ c0 ≠ '.') := by
  by_cases hd : c0 = '.'
  · exact Or.inl hd
  · by_cases ht : c0 ∈ gtraces
    · obtain ⟨s, hs, rfl⟩ := mem_gtraces ht; exact Or.inr (Or.inl ⟨s, hs, rfl⟩)
    · exact Or.inr (Or.inr ⟨ht, hd⟩)

theorem allowed_dot {k : Nat} : Allowed '.' k ↔ k < 6 := by
  unfold Allowed; rw [charMask_dot]
  constructor
  · rintro ⟨h1, h2⟩
    have : ∀ k < 7, (63 : Nat).testBit k = true → k < 6 := by decide
    exact this k h1 h2
  · intro h; refine ⟨by omega, ?_⟩
    have : ∀ k < 6, (63 : Nat).testBit k = true := by decide
    exact this k h

theorem allowed_shape {s k : Nat} (hs : s < 6) : Allowed (shapeChar s) k ↔ k = s := by
  unfold Allowed; rw [charMask_shape hs, Nat.one_shiftLeft, Nat.testBit_two_pow]
  constructor
  · rintro ⟨_, h2⟩; exact (of_decide_eq_true h2).symm
  · rintro rfl; exact ⟨by omega, by simp⟩

theorem allowed_other {c0 : Char} {k : Nat} (ht : c0 ∉ gtraces) (hd : c0 ≠ '.') :
    Allowed c0 k ↔ k = 6 := by
  unfold Allowed; rw [charMask_other ht hd]
  constructor
  · rintro ⟨h1, h2⟩
    have : ∀ k < 7, (64 : Nat).testBit k = true → k = 6 := by decide
    exact this k h1 h2
  · rintro rfl; exact ⟨by omega, by decide⟩

theorem shapeChar_ne_dot {s : Nat} (hs : s < 6) : shapeChar s ≠ '.' := by
  have : ∀ s < 6, shapeChar s ≠ '.' := by decide
  exact this s hs

/-- The directions of the character of an allowed bit are those of the bit. -/
theorem cdirs_bitChar {c0 : Char} {k : Nat} (h : Allowed c0 k) : cdirs (bitChar c0 k) = dirBits k := by
  rcases char_cases c0 with rfl | ⟨s, hs, rfl⟩ | ⟨ht, hd⟩
  · have := allowed_dot.mp h
    simp only [bitChar, if_pos this]; exact cdirs_shape this
  · have := (allowed_shape hs).mp h; subst this
    simp only [bitChar, if_pos hs]; exact cdirs_shape hs
  · have := (allowed_other ht hd).mp h; subst this
    simp only [bitChar, if_neg (by omega : ¬(6 < 6))]; rw [cdirs_other ht]; rfl

theorem bitChar_inj {c0 : Char} {k k' : Nat} (h : Allowed c0 k) (h' : Allowed c0 k')
    (e : bitChar c0 k = bitChar c0 k') : k = k' := by
  rcases char_cases c0 with rfl | ⟨s, hs, rfl⟩ | ⟨ht, hd⟩
  · have h1 := allowed_dot.mp h; have h2 := allowed_dot.mp h'
    simp only [bitChar, if_pos h1, if_pos h2] at e; exact shapeChar_inj h1 h2 e
  · rw [(allowed_shape hs).mp h, (allowed_shape hs).mp h']
  · rw [(allowed_other ht hd).mp h, (allowed_other ht hd).mp h']

/-- The character of an allowed bit is an initial possibility. -/
theorem bitChar_mem_initial {c0 : Char} {k : Nat} (h : Allowed c0 k) :
    bitChar c0 k ∈ (if c0 = '.' then gtraces else [c0]) := by
  rcases char_cases c0 with rfl | ⟨s, hs, rfl⟩ | ⟨ht, hd⟩
  · have h1 := allowed_dot.mp h
    simp only [bitChar, if_pos h1, if_pos rfl]; exact shapeChar_mem h1
  · have := (allowed_shape hs).mp h; subst this
    simp [bitChar, hs, shapeChar_ne_dot hs]
  · have := (allowed_other ht hd).mp h; subst this
    simp [bitChar, hd]

/-- Every initial possibility is the character of an allowed bit. -/
theorem initial_bitChar {c0 c : Char} (hc : c ∈ (if c0 = '.' then gtraces else [c0])) :
    ∃ k, Allowed c0 k ∧ bitChar c0 k = c := by
  rcases char_cases c0 with rfl | ⟨s, hs, rfl⟩ | ⟨ht, hd⟩
  · simp only [if_pos rfl] at hc
    obtain ⟨k, hk, rfl⟩ := mem_gtraces hc
    exact ⟨k, allowed_dot.mpr hk, by simp [bitChar, hk]⟩
  · simp only [if_neg (shapeChar_ne_dot hs), List.mem_singleton] at hc
    subst hc
    exact ⟨s, (allowed_shape hs).mpr rfl, by simp [bitChar, hs]⟩
  · simp only [if_neg hd, List.mem_singleton] at hc
    subst hc
    exact ⟨6, (allowed_other ht hd).mpr rfl, by simp [bitChar]⟩

/-- `compat` is the agreement of the directions. -/
theorem compat_iff {k d t : Nat} :
    compat k d t = true ↔ ((dirBits k).testBit d = true ↔ (dirBits t).testBit (d ^^^ 1) = true) := by
  unfold compat
  cases (dirBits k).testBit d <;> cases (dirBits t).testBit (d ^^^ 1) <;> simp

end Aoc.Y2026.Day09.Proofs

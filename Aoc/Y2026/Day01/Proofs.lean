import Aoc.Y2026.Day01.Solution

/-! The proofs behind `Spec.lean`. Nothing to read here unless you are curious: the
statements worth reading are in that file; the two last theorems below are their unfolded
form. -/

namespace Aoc.Y2026.Day01.Proofs
open Aoc.Y2026.Day01

open Aoc.IntAscii

/-! ### The counting pass counts the numbers of the input -/

theorem getD_inc (cnt : Array Nat) (k j : Nat) :
    (inc cnt k).getD j 0 = cnt.getD j 0 + if j = k then 1 else 0 := by
  unfold inc
  split
  · rename_i h
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
    by_cases hj : k = j
    · subst hj; simp [h]
    · simp [hj, Ne.symm hj]
  · rename_i h
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_modify, Array.getElem?_append]
    by_cases hkj : k = j
    · subst hkj
      have : ¬ k < cnt.size := h
      simp [this, Array.getElem?_replicate]
      split <;> first | rfl | (exfalso; omega)
    · by_cases hj : j < cnt.size
      · simp [hkj, Ne.symm hkj, hj]
      · simp [hkj, Ne.symm hkj, hj, Array.getElem?_replicate]
        split <;> rfl

theorem foldl_inc_getD (l : List Nat) : ∀ (cnt : Array Nat) (k : Nat),
    (l.foldl inc cnt).getD k 0 = cnt.getD k 0 + l.count k := by
  induction l with
  | nil => intro cnt k; simp
  | cons x xs ih =>
    intro cnt k
    rw [List.foldl_cons, ih, getD_inc, List.count_cons]
    by_cases h : k = x
    · subst h; simp; omega
    · have : ¬ x = k := fun e => h e.symm
      simp [h, this]

/-- Cell `k` is the number of times `k` occurs among the numbers of `bytes`. -/
theorem counts_getD (bytes : ByteArray) (k : Nat) :
    (counts bytes).getD k 0 = (nums bytes).count k := by
  unfold counts
  rw [foldNats_eq, foldl_inc_getD]
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> rfl

/-! ### The ranking pass finds the three best scores -/

/-- What `bestThree` maintains after looking at the indices below `i`:
`(ck, vk)` are the best three (key, index) pairs so far, best first;
a key of `0` means "not filled yet". -/
structure Inv (key : Nat → Nat) (cnt : Array Nat) (i c1 v1 c2 v2 c3 v3 : Nat) : Prop where
  ord1 : c2 ≤ c1
  ord2 : c3 ≤ c2
  real1 : 0 < c1 → v1 < i ∧ key (cnt.getD v1 0) = c1
  real2 : 0 < c2 → v2 < i ∧ key (cnt.getD v2 0) = c2
  real3 : 0 < c3 → v3 < i ∧ key (cnt.getD v3 0) = c3
  dist12 : 0 < c2 → v1 ≠ v2
  dist13 : 0 < c3 → v1 ≠ v3
  dist23 : 0 < c3 → v2 ≠ v3
  bound : ∀ j < i, key (cnt.getD j 0) ≤ c3 ∨ (0 < c1 ∧ v1 = j) ∨ (0 < c2 ∧ v2 = j) ∨
    (0 < c3 ∧ v3 = j)

theorem getD_eq (cnt : Array Nat) (i : Nat) (h : i < cnt.size) : cnt.getD i 0 = cnt[i] := by
  simp [Array.getD, h]

theorem step1 {key : Nat → Nat} {cnt : Array Nat} {i c1 v1 c2 v2 c3 v3 c : Nat}
    (hI : Inv key cnt i c1 v1 c2 v2 c3 v3) (hc : key (cnt.getD i 0) = c)
    (h3 : c > c3) (_h2 : c > c2) (h1 : c > c1) :
    Inv key cnt (i + 1) c i c1 v1 c2 v2 := by
  obtain ⟨o1, o2, r1, r2, r3, d12, d13, d23, b⟩ := hI
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | grind | skip

theorem step2 {key : Nat → Nat} {cnt : Array Nat} {i c1 v1 c2 v2 c3 v3 c : Nat}
    (hI : Inv key cnt i c1 v1 c2 v2 c3 v3) (hc : key (cnt.getD i 0) = c)
    (h3 : c > c3) (h2 : c > c2) (h1 : ¬ c > c1) :
    Inv key cnt (i + 1) c1 v1 c i c2 v2 := by
  obtain ⟨o1, o2, r1, r2, r3, d12, d13, d23, b⟩ := hI
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | grind | skip

theorem step3 {key : Nat → Nat} {cnt : Array Nat} {i c1 v1 c2 v2 c3 v3 c : Nat}
    (hI : Inv key cnt i c1 v1 c2 v2 c3 v3) (hc : key (cnt.getD i 0) = c)
    (h3 : c > c3) (h2 : ¬ c > c2) :
    Inv key cnt (i + 1) c1 v1 c2 v2 c i := by
  obtain ⟨o1, o2, r1, r2, r3, d12, d13, d23, b⟩ := hI
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | grind | skip

theorem step4 {key : Nat → Nat} {cnt : Array Nat} {i c1 v1 c2 v2 c3 v3 c : Nat}
    (hI : Inv key cnt i c1 v1 c2 v2 c3 v3) (hc : key (cnt.getD i 0) = c) (h3 : ¬ c > c3) :
    Inv key cnt (i + 1) c1 v1 c2 v2 c3 v3 := by
  obtain ⟨o1, o2, r1, r2, r3, d12, d13, d23, b⟩ := hI
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | grind | skip

theorem bestThree_spec (key : Nat → Nat) (cnt : Array Nat) (i c1 v1 c2 v2 c3 v3 : Nat) :
    Inv key cnt i c1 v1 c2 v2 c3 v3 → i ≤ cnt.size →
    ∃ d1 w1 d2 w2 d3 w3, bestThree key cnt i c1 v1 c2 v2 c3 v3 = w1 * w2 * w3 ∧
      Inv key cnt cnt.size d1 w1 d2 w2 d3 w3 := by
  induction i, c1, v1, c2, v2, c3, v3 using bestThree.induct (key := key) (cnt := cnt) with
  | case1 i c1 v1 c2 v2 c3 v3 h c h3 h2 h1 ih =>
    intro hI hi
    have h3' : key cnt[i] > c3 := h3
    have h2' : key cnt[i] > c2 := h2
    have h1' : key cnt[i] > c1 := h1
    rw [bestThree, dite_eq_left h]
    simp only [h3', h2', h1', ↓reduceIte]
    exact ih (step1 hI (by rw [getD_eq cnt i h]) h3 h2 h1) (by omega)
  | case2 i c1 v1 c2 v2 c3 v3 h c h3 h2 h1 ih =>
    intro hI hi
    have h3' : key cnt[i] > c3 := h3
    have h2' : key cnt[i] > c2 := h2
    have h1' : ¬ key cnt[i] > c1 := h1
    rw [bestThree, dite_eq_left h]
    simp only [h3', h2', h1', ↓reduceIte]
    exact ih (step2 hI (by rw [getD_eq cnt i h]) h3 h2 h1) (by omega)
  | case3 i c1 v1 c2 v2 c3 v3 h c h3 h2 ih =>
    intro hI hi
    have h3' : key cnt[i] > c3 := h3
    have h2' : ¬ key cnt[i] > c2 := h2
    rw [bestThree, dite_eq_left h]
    simp only [h3', h2', ↓reduceIte]
    exact ih (step3 hI (by rw [getD_eq cnt i h]) h3 h2) (by omega)
  | case4 i c1 v1 c2 v2 c3 v3 h c h3 ih =>
    intro hI hi
    have h3' : ¬ key cnt[i] > c3 := h3
    rw [bestThree, dite_eq_left h]
    simp only [h3', ↓reduceIte]
    exact ih (step4 hI (by rw [getD_eq cnt i h]) h3) (by omega)
  | case5 i c1 v1 c2 v2 c3 v3 h =>
    intro hI hi
    rw [bestThree, dite_eq_right h]
    have : i = cnt.size := by omega
    subst this
    exact ⟨c1, v1, c2, v2, c3, v3, rfl, hI⟩

theorem getD_pos_lt {cnt : Array Nat} {k : Nat} (h : 0 < cnt.getD k 0) : k < cnt.size := by
  by_cases hk : k < cnt.size
  · exact hk
  · exfalso
    have : cnt.size ≤ k := Nat.le_of_not_lt hk
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none this] at h

/-- `top3` returns the product of three different indices `v1 v2 v3` with positive scores,
whose scores are at least those of every other index (past the end of the array, an index has
score `key 0 = 0`). Needs at least three indices with a positive score. -/
theorem top3_spec (key : Nat → Nat) (cnt : Array Nat) (hk0 : key 0 = 0)
    (h : ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ 0 < key (cnt.getD a 0) ∧
      0 < key (cnt.getD b 0) ∧ 0 < key (cnt.getD c 0)) :
    ∃ v1 v2 v3, top3 key cnt = v1 * v2 * v3 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v2 ≠ v3 ∧
      0 < key (cnt.getD v1 0) ∧ 0 < key (cnt.getD v2 0) ∧ 0 < key (cnt.getD v3 0) ∧
      ∀ y, y ≠ v1 → y ≠ v2 → y ≠ v3 →
        key (cnt.getD y 0) ≤ key (cnt.getD v1 0) ∧
        key (cnt.getD y 0) ≤ key (cnt.getD v2 0) ∧
        key (cnt.getD y 0) ≤ key (cnt.getD v3 0) := by
  have hI0 : Inv key cnt 0 0 0 0 0 0 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> omega
  obtain ⟨c1, v1, c2, v2, c3, v3, hres, hI⟩ :=
    bestThree_spec key cnt 0 0 0 0 0 0 0 hI0 (Nat.zero_le _)
  obtain ⟨a, b, c, hab, hac, hbc, pa, pb, pc⟩ := h
  obtain ⟨o1, o2, r1, r2, r3, d12, d13, d23, bd⟩ := hI
  have lt_of_key : ∀ k, 0 < key (cnt.getD k 0) → k < cnt.size := fun k hk =>
    getD_pos_lt (Nat.pos_of_ne_zero fun h0 => by rw [h0, hk0] at hk; omega)
  have c3pos : 0 < c3 := by
    by_cases h0 : 0 < c3
    · exact h0
    · have := bd a (lt_of_key a pa)
      have := bd b (lt_of_key b pb)
      have := bd c (lt_of_key c pc)
      omega
  have c2pos : 0 < c2 := by omega
  have c1pos : 0 < c1 := by omega
  have e1 := (r1 c1pos).2
  have e2 := (r2 c2pos).2
  have e3 := (r3 c3pos).2
  refine ⟨v1, v2, v3, hres, d12 c2pos, d13 c3pos, d23 c3pos, by omega, by omega, by omega, ?_⟩
  intro y hy1 hy2 hy3
  by_cases hyl : y < cnt.size
  · have := bd y hyl
    refine ⟨?_, ?_, ?_⟩ <;> omega
  · have : cnt.getD y 0 = 0 := by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hyl)]
    rw [this, hk0]
    omega

/-! ### Putting both together -/

/-- For any `key` with `key 0 = 0` that gives a positive score to every number of the input
(and to those only): `top3` returns the product of three different numbers of the input whose
scores are at least those of all the others. -/
theorem fast_generic (key : Nat → Nat) (bytes : ByteArray) (hk0 : key 0 = 0)
    (h : ∃ a ∈ nums bytes, ∃ b ∈ nums bytes, ∃ c ∈ nums bytes, a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (hpos : ∀ x ∈ nums bytes, 0 < key ((nums bytes).count x)) :
    ∃ v1 v2 v3, top3 key (counts bytes) = v1 * v2 * v3 ∧
      v1 ∈ nums bytes ∧ v2 ∈ nums bytes ∧ v3 ∈ nums bytes ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v2 ≠ v3 ∧
      ∀ y ∈ nums bytes, y ≠ v1 → y ≠ v2 → y ≠ v3 →
        key ((nums bytes).count y) ≤ key ((nums bytes).count v1) ∧
        key ((nums bytes).count y) ≤ key ((nums bytes).count v2) ∧
        key ((nums bytes).count y) ≤ key ((nums bytes).count v3) := by
  have hcnt := counts_getD bytes
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := h
  obtain ⟨v1, v2, v3, hres, d12, d13, d23, p1, p2, p3, mx⟩ :=
    top3_spec key (counts bytes) hk0
      ⟨a, b, c, hab, hac, hbc, by rw [hcnt]; exact hpos a ha, by rw [hcnt]; exact hpos b hb,
        by rw [hcnt]; exact hpos c hc⟩
  have mem_of_key : ∀ k, 0 < key ((counts bytes).getD k 0) → k ∈ nums bytes :=
    fun k hk => List.count_pos_iff.1 (by
      rw [← hcnt]
      exact Nat.pos_of_ne_zero fun h0 => by rw [h0, hk0] at hk; omega)
  refine ⟨v1, v2, v3, hres, mem_of_key _ p1, mem_of_key _ p2, mem_of_key _ p3, d12, d13, d23, ?_⟩
  intro y _ h1 h2 h3
  simpa only [hcnt] using mx y h1 h2 h3

/-- Part 1, with the three numbers named. -/
theorem part1_abc (input : String)
    (h : ∃ a ∈ nums input.toUTF8, ∃ b ∈ nums input.toUTF8, ∃ c ∈ nums input.toUTF8,
      a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    ∃ a b c,
      (a ∈ nums input.toUTF8 ∧ b ∈ nums input.toUTF8 ∧ c ∈ nums input.toUTF8 ∧
        a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        ∀ y ∈ nums input.toUTF8, y ≠ a → y ≠ b → y ≠ c →
          (nums input.toUTF8).count y ≤ (nums input.toUTF8).count a ∧
          (nums input.toUTF8).count y ≤ (nums input.toUTF8).count b ∧
          (nums input.toUTF8).count y ≤ (nums input.toUTF8).count c) ∧
      part1 input = a * b * c := by
  obtain ⟨v1, v2, v3, hres, m1, m2, m3, d12, d13, d23, mx⟩ :=
    fast_generic (fun c => c) input.toUTF8 rfl h (fun x hx => List.count_pos_iff.2 hx)
  exact ⟨v1, v2, v3, ⟨m1, m2, m3, d12, d13, d23, mx⟩, hres⟩

/-- Part 2, with the three numbers named. -/
theorem part2_abc (input : String)
    (h : ∃ a ∈ nums input.toUTF8, ∃ b ∈ nums input.toUTF8, ∃ c ∈ nums input.toUTF8,
      a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    ∃ a b c,
      (a ∈ nums input.toUTF8 ∧ b ∈ nums input.toUTF8 ∧ c ∈ nums input.toUTF8 ∧
        a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        ∀ y ∈ nums input.toUTF8, y ≠ a → y ≠ b → y ≠ c →
          (nums input.toUTF8).count a ≤ (nums input.toUTF8).count y ∧
          (nums input.toUTF8).count b ≤ (nums input.toUTF8).count y ∧
          (nums input.toUTF8).count c ≤ (nums input.toUTF8).count y) ∧
      part2 input = a * b * c := by
  have hlen := length_nums_le input.toUTF8
  obtain ⟨v1, v2, v3, hres, m1, m2, m3, d12, d13, d23, mx⟩ :=
    fast_generic (fun c => if c = 0 then 0 else input.toUTF8.size + 2 - c) input.toUTF8
      (by simp) h (by
        intro x hx
        have h1 : 0 < (nums input.toUTF8).count x := List.count_pos_iff.2 hx
        have h2 := List.count_le_length (a := x) (l := nums input.toUTF8)
        simp only [Nat.pos_iff_ne_zero.1 h1, ↓reduceIte]
        omega)
  -- a larger key means a smaller count, for numbers that occur
  have mono : ∀ z ∈ nums input.toUTF8, ∀ y ∈ nums input.toUTF8,
      (if (nums input.toUTF8).count y = 0 then 0
        else input.toUTF8.size + 2 - (nums input.toUTF8).count y) ≤
      (if (nums input.toUTF8).count z = 0 then 0
        else input.toUTF8.size + 2 - (nums input.toUTF8).count z) →
      (nums input.toUTF8).count z ≤ (nums input.toUTF8).count y := by
    intro z hz y hy hle
    have hz0 := List.count_pos_iff.2 hz
    have hy0 := List.count_pos_iff.2 hy
    have hz1 := List.count_le_length (a := z) (l := nums input.toUTF8)
    have hy1 := List.count_le_length (a := y) (l := nums input.toUTF8)
    simp only [Nat.pos_iff_ne_zero.1 hz0, Nat.pos_iff_ne_zero.1 hy0, ↓reduceIte] at hle
    omega
  refine ⟨v1, v2, v3, ⟨m1, m2, m3, d12, d13, d23, fun y hy h1 h2 h3 => ?_⟩, hres⟩
  have := mx y hy h1 h2 h3
  exact ⟨mono _ m1 y hy this.1, mono _ m2 y hy this.2.1, mono _ m3 y hy this.2.2⟩

/-- The unfolded form of `Spec.part1_correct`. -/
theorem part1_ok (input : String)
    (h : ∃ a ∈ nums input.toUTF8, ∃ b ∈ nums input.toUTF8, ∃ c ∈ nums input.toUTF8,
      a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    ∃ r : List Nat,
      (∀ x ∈ r, x ∈ nums input.toUTF8) ∧ r.Nodup ∧ r.length = 3 ∧
      (∀ x ∈ r, ∀ y ∈ nums input.toUTF8, y ∉ r →
        (nums input.toUTF8).count y ≤ (nums input.toUTF8).count x) ∧
      part1 input = r.prod := by
  obtain ⟨a, b, c, ⟨m1, m2, m3, d12, d13, d23, mx⟩, hres⟩ := part1_abc input h
  refine ⟨[a, b, c], ?_, ?_, rfl, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      and_true]
    exact ⟨by grind, by grind, by grind⟩
  · intro x hx y hy hny
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx hny
    have := mx y hy hny.1 hny.2.1 hny.2.2
    rcases hx with rfl | rfl | rfl <;> omega
  · rw [hres]
    simp [Nat.mul_assoc]

/-- The unfolded form of `Spec.part2_correct`. -/
theorem part2_ok (input : String)
    (h : ∃ a ∈ nums input.toUTF8, ∃ b ∈ nums input.toUTF8, ∃ c ∈ nums input.toUTF8,
      a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    ∃ r : List Nat,
      (∀ x ∈ r, x ∈ nums input.toUTF8) ∧ r.Nodup ∧ r.length = 3 ∧
      (∀ x ∈ r, ∀ y ∈ nums input.toUTF8, y ∉ r →
        (nums input.toUTF8).count x ≤ (nums input.toUTF8).count y) ∧
      part2 input = r.prod := by
  obtain ⟨a, b, c, ⟨m1, m2, m3, d12, d13, d23, mx⟩, hres⟩ := part2_abc input h
  refine ⟨[a, b, c], ?_, ?_, rfl, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      and_true]
    exact ⟨by grind, by grind, by grind⟩
  · intro x hx y hy hny
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx hny
    have := mx y hy hny.1 hny.2.1 hny.2.2
    rcases hx with rfl | rfl | rfl <;> omega
  · rw [hres]
    simp [Nat.mul_assoc]

set_option hygiene false in
/-- Closes the goal of `Spec.part1_correct` / `Spec.part2_correct` from the unfolded theorem
`p` (`part1_ok` / `part2_ok`): this is all the glue between the two files, kept here so that
`Spec.lean` has nothing to show but statements. -/
macro "from_proofs " p:term : tactic =>
  `(tactic| (
    obtain ⟨rfl, h⟩ := h
    obtain ⟨r, h1, h2, h3, h4, h5⟩ := $p input h
    exact ⟨r, h1, h2, h3, h4, h5⟩))

end Aoc.Y2026.Day01.Proofs

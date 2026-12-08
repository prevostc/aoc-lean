import Aoc.Y2026.Day08.Solution

/-! The proofs behind `Spec.lean`. Nothing to read here unless you are curious: the
statements worth reading are in that file; `part1_ok` and `part2_ok` are their unfolded form.

The plan: `ext seed n` is the spec's extended string after `n` steps. With two seed letters,
step `n` appends exactly `n + 1` letters (`ext_length`), so its letters sit at
`seed.length + T n + k`, `k ≤ n`, and come from `2n - k`. `sqrt_step` shows that `charAt` finds
that `n` and `k`, so every letter of the extended string is `charAt seed` of its index
(`ext_getElem?`), and so is the password (`slice_ext`). -/

namespace Aoc.Y2026.Day08.Proofs
open Aoc.Y2026.Day08

/-- `T n = 0 + 1 + … + n`: the letters appended by steps `0 … n-1`. -/
def T (n : Nat) : Nat := n * (n + 1) / 2

theorem T_succ (n : Nat) : T (n + 1) = T n + (n + 1) := by
  unfold T
  have : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by grind
  rw [this]; omega

theorem two_T (n : Nat) : 2 * T n = n * (n + 1) := by
  unfold T
  have : n * (n + 1) % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.mul_mod, Nat.add_mod, h]
  omega

theorem T_mono {a b : Nat} (h : a ≤ b) : T a ≤ T b := by
  induction b with
  | zero => simp_all
  | succ b ih =>
    rcases Nat.lt_or_eq_of_le h with h | h
    · have := ih (by omega); rw [T_succ]; omega
    · rw [h]; exact Nat.le_refl _

/-- `isqrt` is `⌊√n⌋`, whatever the `Float` guess was. -/
theorem isqrt_spec (n : Nat) : isqrt n * isqrt n ≤ n ∧ n < (isqrt n + 1) * (isqrt n + 1) := by
  unfold isqrt
  dsimp only
  split
  · next h => exact h
  · exact ⟨Nat.sqrt_le n, Nat.lt_succ_sqrt n⟩

/-- The step `N` that `charAt` computes is the one whose letters contain `i`. -/
theorem sqrt_step (i : Nat) :
    T ((isqrt (8 * i + 1) - 1) / 2) ≤ i ∧
      i < T ((isqrt (8 * i + 1) - 1) / 2) + (isqrt (8 * i + 1) - 1) / 2 + 1 := by
  obtain ⟨h1, h2⟩ := isqrt_spec (8 * i + 1)
  generalize isqrt (8 * i + 1) = m at *
  generalize hN : (m - 1) / 2 = N
  have hm1 : 1 ≤ m := by
    rcases m with _ | m
    · simp at h2
    · omega
  have e1 : (2 * N + 1) * (2 * N + 1) = 8 * T N + 1 := by
    have := two_T N; grind
  have e2 : (2 * N + 3) * (2 * N + 3) = 8 * (T N + N + 1) + 1 := by
    have := two_T N; grind
  constructor
  · have a : 2 * N + 1 ≤ m := by omega
    have := Nat.mul_le_mul a a
    omega
  · have a : m + 1 ≤ 2 * N + 3 := by omega
    have := Nat.mul_le_mul a a
    omega

/-- Only one step contains `i`. -/
theorem step_unique {a b i : Nat} (ha : T a ≤ i ∧ i < T a + a + 1)
    (hb : T b ≤ i ∧ i < T b + b + 1) : a = b := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · have := T_mono (show a + 1 ≤ b by omega); rw [T_succ] at this; omega
  · exact h
  · have := T_mono (show b + 1 ≤ a by omega); rw [T_succ] at this; omega


/-- One jump of `charAt`: the `k`-th letter appended by step `n` is the letter at `2n - k`. -/
theorem charAt_jump (seed : Array Char) {n k : Nat} (hk : k ≤ n)
    (hsrc : 2 * n - k < seed.size + T n + k) :
    charAt seed (seed.size + T n + k) = charAt seed (2 * n - k) := by
  rw [charAt]
  have hi : seed.size + T n + k - seed.size = T n + k := by omega
  have hN : (isqrt (8 * (T n + k) + 1) - 1) / 2 = n :=
    step_unique (sqrt_step (T n + k)) ⟨by omega, by omega⟩
  simp only [show ¬ seed.size + T n + k < seed.size by omega, ↓reduceDIte, hi, hN]
  have hk' : T n + k - n * (n + 1) / 2 = k := by unfold T; omega
  simp [hk', hsrc]


/-! ## The extended string of the spec -/

/-- As in `Spec.IsPassword`. -/
def slice (s : List Char) (i n : Nat) : List Char := (s.drop i).take n
/-- As in `Spec.IsPassword`. -/
def step (s : List Char) (N : Nat) : List Char := s ++ (slice s N (N + 1)).reverse
/-- The seed after steps `0 … n-1`, as in `Spec.IsPassword`. -/
def ext (seed : List Char) (n : Nat) : List Char := (List.range n).foldl step seed

theorem ext_succ (seed : List Char) (n : Nat) : ext seed (n + 1) = step (ext seed n) n := by
  simp [ext, List.range_succ, List.foldl_append]

theorem two_le_T (n : Nat) : 2 * n ≤ T n + 1 := by
  induction n with
  | zero => simp [T]
  | succ n ih => rw [T_succ]; rcases n with _ | n <;> simp_all [T] <;> omega

/-- Step `n` appends `n + 1` letters: there are enough letters to copy with 2 seed letters. -/
theorem ext_length {seed : List Char} (h2 : 2 ≤ seed.length) (n : Nat) :
    (ext seed n).length = seed.length + T n := by
  induction n with
  | zero => simp [ext, T]
  | succ n ih =>
    have := two_le_T n
    rw [ext_succ, T_succ]
    simp [step, slice, ih]
    omega

/-- Every letter of the extended string is the one `charAt` finds. -/
theorem ext_getElem? {seed : List Char} (h2 : 2 ≤ seed.length) (n : Nat) :
    ∀ j, j < (ext seed n).length → (ext seed n)[j]? = some (charAt seed.toArray j) := by
  induction n with
  | zero =>
    intro j hj
    simp only [ext, List.range_zero, List.foldl_nil] at hj ⊢
    rw [charAt]
    simp [hj]
  | succ n ih =>
    intro j hj
    have hL := ext_length h2 n
    have hL' := ext_length h2 (n + 1)
    have h2n := two_le_T n
    rw [T_succ] at hL'
    rw [ext_succ] at hj ⊢
    unfold step at hj ⊢
    by_cases hlt : j < (ext seed n).length
    · rw [List.getElem?_append_left hlt]
      exact ih j hlt
    · obtain ⟨k, rfl⟩ : ∃ k, j = (ext seed n).length + k := ⟨j - (ext seed n).length, by omega⟩
      have hk : k ≤ n := by simp [slice] at hj; omega
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      have hsl : (slice (ext seed n) n (n + 1)).length = n + 1 := by
        simp [slice]; omega
      rw [List.getElem?_reverse (by omega), hsl]
      simp only [slice, List.getElem?_take, List.getElem?_drop]
      rw [ite_eq_left_iff.mpr (fun h => absurd (by omega) h), show n + (n + 1 - 1 - k) = 2 * n - k by omega,
        ih (2 * n - k) (by omega), hL]
      have := charAt_jump seed.toArray (n := n) (k := k) hk (by simp; omega)
      simp only [List.size_toArray] at this
      rw [this]


/-- The password read from a long enough extended string is the one `password` builds. -/
theorem slice_ext {seed : List Char} (h2 : 2 ≤ seed.length) {n start length : Nat}
    (hlen : start + length ≤ (ext seed n).length) :
    slice (ext seed n) start length
      = (List.range length).map (fun j => charAt seed.toArray (start + j)) := by
  apply List.ext_getElem?
  intro j
  simp only [slice, List.getElem?_take, List.getElem?_drop, List.getElem?_map]
  by_cases hj : j < length
  · simp [hj, ext_getElem? h2 n (start + j) (by omega)]
  · simp [hj]

/-! ## Parsing -/

theorem parse_eq (input : String) (seed : List Char) (start length : Nat)
    (hp : (input.splitOn "\n").filter (· ≠ "") =
      [s!"Seed: {String.ofList seed}",
       s!"Password start: {start + 1}",
       s!"Password length: {length}"]) :
    parse input = (seed.toArray, start, length) := by
  have ts (s : String) : toString s = s := rfl
  unfold parse
  rw [hp]
  simp only [ts, String.toList_append, String.toList_ofList, IntAscii.toList_toString,
    List.drop_left' (show "Seed: ".toList.length = 6 by decide),
    List.drop_left' (show "Password start: ".toList.length = 16 by decide),
    List.drop_left' (show "Password length: ".toList.length = 17 by decide),
    Nat.ofDigitChars_ten_toDigits, Nat.add_sub_cancel]

/-! ## The two parts -/

theorem password_ok {seed : List Char} (h2 : 2 ≤ seed.length) (start length : Nat) :
    ∃ n, start + length ≤ (ext seed n).length ∧
      password seed.toArray start length = String.ofList (slice (ext seed n) start length) := by
  have hlen : start + length ≤ (ext seed (start + length)).length := by
    rw [ext_length h2]
    have := two_le_T (start + length)
    omega
  exact ⟨start + length, hlen, by rw [slice_ext h2 hlen]; rfl⟩

/-- The unfolded form of `Spec.part1_correct`. -/
theorem part1_ok (input : String) (seed : List Char) (start length : Nat)
    (hp : (input.splitOn "\n").filter (· ≠ "") =
      [s!"Seed: {String.ofList seed}",
       s!"Password start: {start + 1}",
       s!"Password length: {length}"])
    (h2 : 2 ≤ seed.length) :
    ∃ n, start + length ≤ (ext seed n).length ∧
      part1 input = String.ofList (slice (ext seed n) start length) := by
  unfold part1
  rw [parse_eq input seed start length hp]
  exact password_ok h2 start length

/-- The unfolded form of `Spec.part2_correct`. -/
theorem part2_ok (input : String) (seed : List Char) (start length : Nat)
    (hp : (input.splitOn "\n").filter (· ≠ "") =
      [s!"Seed: {String.ofList seed}",
       s!"Password start: {start + 1}",
       s!"Password length: {length}"])
    (h2 : 2 ≤ seed.length) :
    ∃ n, start + 100000000000000 + length ≤ (ext seed n).length ∧
      part2 input = String.ofList (slice (ext seed n) (start + 100000000000000) length) := by
  unfold part2
  rw [parse_eq input seed start length hp]
  exact password_ok h2 (start + 100000000000000) length

set_option hygiene false in
/-- Closes the goal of `Spec.part1_correct` / `Spec.part2_correct` from `part1_ok` /
`part2_ok`: all the glue between the two files, so that `Spec.lean` has nothing to show but
statements. The spec's local `slice`, `step` and `extended` are `slice`, `step` and `ext` here,
by definition: this would fail to build if they differed. -/
macro "from_proofs" : tactic =>
  `(tactic| (
    obtain ⟨hp, _, h2⟩ := h
    first
    | exact ⟨Aoc.Y2026.Day08.Proofs.part1_ok input p.seed p.start p.length hp h2⟩
    | exact ⟨Aoc.Y2026.Day08.Proofs.part2_ok input p.seed p.start p.length hp h2⟩))

end Aoc.Y2026.Day08.Proofs

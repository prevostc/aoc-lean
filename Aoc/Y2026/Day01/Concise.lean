import Aoc.Y2026.Day01.Spec

/-! # Day 1, shortest proof

Same contract as `Spec.lean`, no care for speed: sort the distinct numbers by score, keep three.
Not used by `aoc`. -/

namespace Aoc.Y2026.Day01.Concise
open Spec

/-- The distinct values of `xs`. -/
def uniq : List Nat → List Nat
  | [] => []
  | x :: xs => if x ∈ xs then uniq xs else x :: uniq xs

/-- The three values of `xs` with the highest `key`. -/
def pick (key : Nat → Int) (xs : List Nat) : List Nat :=
  ((uniq xs).mergeSort fun a b => key b ≤ key a).take 3

def part1 (input : String) : Nat :=
  let xs := IntAscii.nums input.toUTF8
  (pick (fun a => xs.count a) xs).prod

def part2 (input : String) : Nat :=
  let xs := IntAscii.nums input.toUTF8
  (pick (fun a => -(xs.count a : Int)) xs).prod

theorem mem_uniq {xs : List Nat} {a : Nat} : a ∈ uniq xs ↔ a ∈ xs := by
  induction xs <;> grind [uniq]

theorem nodup_uniq (xs : List Nat) : (uniq xs).Nodup := by
  induction xs <;> grind [uniq, mem_uniq]

theorem pick_spec (key : Nat → Int) (xs : List Nat)
    (h : ∃ a ∈ xs, ∃ b ∈ xs, ∃ c ∈ xs, a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    (∀ x ∈ pick key xs, x ∈ xs) ∧ (pick key xs).Nodup ∧ (pick key xs).length = 3 ∧
    ∀ x ∈ pick key xs, ∀ y ∈ xs, y ∉ pick key xs → key y ≤ key x := by
  have hs := List.pairwise_mergeSort (le := fun a b => decide (key b ≤ key a))
    (by simp; omega) (by simp; omega) (uniq xs)
  have hp := List.mergeSort_perm (uniq xs) (fun a b => decide (key b ≤ key a))
  unfold pick
  generalize (uniq xs).mergeSort _ = L at *
  have hm : ∀ a, a ∈ L ↔ a ∈ xs := fun a => hp.mem_iff.trans mem_uniq
  have hd := List.take_append_drop 3 L
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := h
  refine ⟨fun x hx => (hm x).1 (List.mem_of_mem_take hx),
    (hp.nodup_iff.2 (nodup_uniq xs)).sublist (List.take_sublist ..), ?_, fun x hx y hy hny => ?_⟩
  · have := List.Nodup.length_le_of_subset (l₁ := [a, b, c]) (l₂ := L) (by grind) (by grind)
    simp at this ⊢; omega
  · have := (List.pairwise_append.1 (hd ▸ hs)).2.2 x hx y
    grind

theorem part1_correct (input : String) (xs : List Nat) (h : InputSpec input xs) :
    ∃ r, Part1Spec xs r (part1 input) := by
  obtain ⟨rfl, h⟩ := h
  have := pick_spec (fun a => ((IntAscii.nums input.toUTF8).count a : Int)) _ h
  exact ⟨_, this.1, this.2.1, this.2.2.1, fun x hx y hy hy' => by
    have := this.2.2.2 x hx y hy hy'; omega, rfl⟩

theorem part2_correct (input : String) (xs : List Nat) (h : InputSpec input xs) :
    ∃ r, Part2Spec xs r (part2 input) := by
  obtain ⟨rfl, h⟩ := h
  have := pick_spec (fun a => -((IntAscii.nums input.toUTF8).count a : Int)) _ h
  exact ⟨_, this.1, this.2.1, this.2.2.1, fun x hx y hy hy' => by
    have := this.2.2.2 x hx y hy hy'; omega, rfl⟩

end Aoc.Y2026.Day01.Concise

import Aoc.Y2026.Day09.Proofs.Part1

/-! # Part 2: the working board, on cells

`wc i` is the tile of the working board at cell `i`. Its traces form a loop `L` of cells, each one a
`Partner` of the next. A set of cells closed under `Partner` that holds a trace holds the whole loop
(`loop_le_of_closed`): this is what all the loop rules rest on. -/

namespace Aoc.Y2026.Day09.Proofs
open Aoc.Y2026.Day09

set_option linter.deprecated false

section
variable (W H : Nat) (tw : Pos → Char)

def wc (i : Nat) : Char := tw (posOf W i)

/-- Cell `j` is next to `i`, in a direction `i` connects to. -/
def Partner (i j : Nat) : Prop :=
  ∃ d < 4, (cdirs (wc W tw i)).testBit d = true ∧ nbr W H i d = some j

/-- The traces of the board, as a loop of cells. -/
def LoopN (L : List Nat) : Prop :=
  L.Nodup ∧ (∀ i, i ∈ L ↔ i < W * H ∧ wc W tw i ∈ gtraces) ∧
    ∀ k (h : k < L.length), Partner W H tw L[k] L[(k + 1) % L.length]!

end

theorem getElem!_mod_mem {α : Type} [Inhabited α] {L : List α} (k : Nat) (hL : 0 < L.length) : L[k % L.length]! ∈ L := by
  have : k % L.length < L.length := Nat.mod_lt _ hL
  rw [getElem!_pos L _ this]; exact List.getElem_mem _

/-- Every element of a cyclic list is reached from any one, going forward. -/
theorem cyclic_closed {α : Type} [Inhabited α] {L : List α} {P : α → Prop} (j : Nat) (hj : j < L.length) (h0 : P L[j])
    (step : ∀ k (h : k < L.length), P L[k] → P L[(k + 1) % L.length]!) : ∀ x ∈ L, P x := by
  have hL : 0 < L.length := by omega
  have key : ∀ m, P L[(j + m) % L.length]! := by
    intro m
    induction m with
    | zero =>
      rw [Nat.add_zero, Nat.mod_eq_of_lt hj, getElem!_pos L j hj]; exact h0
    | succ m ih =>
      have hk : (j + m) % L.length < L.length := Nat.mod_lt _ hL
      rw [getElem!_pos L _ hk] at ih
      have := step _ hk ih
      rwa [Nat.mod_add_mod, Nat.add_assoc] at this
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
  have := key (k + L.length - j)
  rwa [show j + (k + L.length - j) = k + L.length * 1 by omega, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hk, getElem!_pos L k hk] at this

/-- A set of cells closed under `Partner`, with a trace in it, holds the whole loop. -/
theorem loop_le_of_closed {W H : Nat} {tw : Pos → Char} {L : List Nat} (hL : LoopN W H tw L)
    (S : List Nat) (s0 : Nat) (hs0 : s0 ∈ S) (hs0L : s0 ∈ L)
    (hcl : ∀ c ∈ S, ∀ j, Partner W H tw c j → j ∈ S) : L.length ≤ S.length := by
  obtain ⟨hnd, _, hp⟩ := hL
  obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.mp hs0L
  have hsub : ∀ x ∈ L, x ∈ S := cyclic_closed j hj (by rw [e]; exact hs0)
    (fun k hk h => hcl _ h _ (hp k hk))
  exact List.Nodup.length_le_of_subset hnd hsub

/-- A trace has exactly two directions. -/
theorem two_dirs {c : Char} (hc : c ∈ gtraces) {d1 d2 d : Nat} (h1 : d1 < 4) (h2 : d2 < 4)
    (hd : d < 4) (hne : d1 ≠ d2) (b1 : (cdirs c).testBit d1 = true)
    (b2 : (cdirs c).testBit d2 = true) (b : (cdirs c).testBit d = true) : d = d1 ∨ d = d2 := by
  obtain ⟨s, hs, rfl⟩ := mem_gtraces hc
  rw [cdirs_shape hs] at b1 b2 b
  have : ∀ s < 6, ∀ d1 < 4, ∀ d2 < 4, ∀ d < 4,
      (decide (d1 ≠ d2) && (dirBits s).testBit d1 && (dirBits s).testBit d2 &&
        (dirBits s).testBit d) = true → (d == d1 || d == d2) = true := by decide
  have := this s hs d1 h1 d2 h2 d hd (by simp [hne, b1, b2, b])
  simpa using this

end Aoc.Y2026.Day09.Proofs

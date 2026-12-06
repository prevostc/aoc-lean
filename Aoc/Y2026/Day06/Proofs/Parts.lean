import Aoc.Y2026.Day06.Proofs.Frame

/-! Part 1 and part 2 on the grid: the middle, and how the frame of `frame` turns to the
puzzle's. -/

namespace Aoc.Y2026.Day06.Proofs
open Aoc.Y2026.Day06

section Parts

variable {lines : List Line} {N : Nat} {g : Nat → Nat → Nat} {adj : Array (Array Nat)}

theorem light_of_ne {A : Adj lines adj} {a : Nat} (h : (adj[a]! : Array Nat).size ≠ 0) :
    Light lines a := by
  have hne : (adj[a]! : Array Nat).toList ≠ [] := by
    intro e
    apply h
    rw [← Array.length_toList, e]
    rfl
  obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ hne
  exact (Linked.light ((A.mem a j).1 hj)).1

/-- Part 1: the search of `firstMiddle` finds the light in the middle of the grid. -/
theorem middle_spec (M : Model lines N g) (A : Adj lines adj) (hN : 3 ≤ N)
    (hsize : N * N ≤ adj.size) (hodd : N % 2 = 1) :
    ∃ f, frame adj = some f ∧
      (firstMiddle adj f.dA f.dB f.dA[f.b]! 0).getD 0 = g (N / 2) (N / 2) := by
  obtain ⟨f, ca, ra, cb, rb, hf, hca, hra, hcb, hrb, hcA, hrA, hcB, hrB, hd, hfa, hfb, hside,
    hdA, hdB⟩ := frame_spec M A hN hsize
  refine ⟨f, hf, ?_⟩
  have hk : N / 2 < N := by omega
  have hlight : ∀ c r, c < N → r < N → g c r < adj.size :=
    fun c r hc hr => A.size _ ((M.lights _).2 ⟨c, r, hc, hr, rfl⟩)
  have hmem : g (N / 2 + 1) (N / 2) ∈ (adj[g (N / 2) (N / 2)]! : Array Nat).toList :=
    (mem_adj_iff M A hk hk).2 ⟨N / 2 + 1, N / 2, ⟨by omega, hk, by omega⟩, rfl⟩
  have hne : (adj[g (N / 2) (N / 2)]! : Array Nat).size ≠ 0 := by
    intro h0
    have := List.length_pos_of_mem hmem
    rw [Array.length_toList] at this
    omega
  have hdd : f.dA[g (N / 2) (N / 2)]! = f.dA[f.b]! := by
    rw [hdA _ (hlight _ _ hk hk), Dm_cell M hk hk]
    omega
  have hdd' : f.dB[g (N / 2) (N / 2)]! = f.dA[f.b]! := by
    rw [hdB _ (hlight _ _ hk hk), Dm_cell M hk hk]
    omega
  obtain ⟨m, hm, hms, hm0, hmA, hmB⟩ := firstMiddle_spec adj f.dA f.dB f.dA[f.b]! 0
    ⟨g (N / 2) (N / 2), Nat.zero_le _, hlight _ _ hk hk, hne, hdd, hdd'⟩
  rw [hm, Option.getD_some]
  obtain ⟨c, r, hc, hr, rfl⟩ := (M.lights m).1 (light_of_ne (A := A) hm0)
  rw [hdA _ hms, Dm_cell M hc hr] at hmA
  rw [hdB _ hms, Dm_cell M hc hr] at hmB
  have : c = N / 2 ∧ r = N / 2 := by omega
  rw [this.1, this.2]

/-- The frame of the corners `a` and `b` is one of the eight turns of the grid. -/
theorem orient {N ca ra cb rb : Nat} (hN : 3 ≤ N) (_hca : ca < N) (_hra : ra < N) (_hcb : cb < N)
    (_hrb : rb < N) (h1 : ca = 0 ∨ ca + 1 = N) (h2 : ra = 0 ∨ ra + 1 = N)
    (h3 : cb = 0 ∨ cb + 1 = N) (h4 : rb = 0 ∨ rb + 1 = N)
    (hd : ((ca : Int) - cb).natAbs + ((ra : Int) - rb).natAbs + 1 = N) :
    ∃ u w, (u, w) ∈ turns ∧ ∀ (c r dA dB : Nat) (side : Int), c < N → r < N →
      dA = ((ca : Int) - c).natAbs + ((ra : Int) - r).natAbs →
      dB = ((cb : Int) - c).natAbs + ((rb : Int) - r).natAbs → side + 1 = N →
      (c : Int) - ca = ((dA : Int) - dB + side) / 2 * u.1 + ((dA : Int) + dB - side) / 2 * w.1 ∧
      (r : Int) - ra = ((dA : Int) - dB + side) / 2 * u.2 + ((dA : Int) + dB - side) / 2 * w.2 := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    rcases h4 with h4 | h4
  all_goals first
    | (exfalso; omega)
    | (refine ⟨(1, 0), (0, 1), by decide, ?_⟩; intro c r dA dB side hc hr hdA hdB hside; dsimp only; omega)
    | (refine ⟨(1, 0), (0, -1), by decide, ?_⟩; intro c r dA dB side hc hr hdA hdB hside; dsimp only; omega)
    | (refine ⟨(-1, 0), (0, 1), by decide, ?_⟩; intro c r dA dB side hc hr hdA hdB hside; dsimp only; omega)
    | (refine ⟨(-1, 0), (0, -1), by decide, ?_⟩; intro c r dA dB side hc hr hdA hdB hside; dsimp only; omega)
    | (refine ⟨(0, 1), (1, 0), by decide, ?_⟩; intro c r dA dB side hc hr hdA hdB hside; dsimp only; omega)
    | (refine ⟨(0, 1), (-1, 0), by decide, ?_⟩; intro c r dA dB side hc hr hdA hdB hside; dsimp only; omega)
    | (refine ⟨(0, -1), (1, 0), by decide, ?_⟩; intro c r dA dB side hc hr hdA hdB hside; dsimp only; omega)
    | (refine ⟨(0, -1), (-1, 0), by decide, ?_⟩; intro c r dA dB side hc hr hdA hdB hside; dsimp only; omega)

end Parts

end Aoc.Y2026.Day06.Proofs

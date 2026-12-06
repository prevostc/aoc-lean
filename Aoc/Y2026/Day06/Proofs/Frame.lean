import Aoc.Y2026.Day06.Proofs.Degree
import Aoc.Y2026.Day06.Proofs.Bfs
import Aoc.Y2026.Day06.Proofs.Scans

/-! The two corners `frame` picks, the distances to them, and the middle. -/

namespace Aoc.Y2026.Day06.Proofs
open Aoc.Y2026.Day06

section Frame

variable {lines : List Line} {N : Nat} {g : Nat → Nat → Nat} {adj : Array (Array Nat)}

open Classical in
/-- The distance on the grid from the cell `ca, ra` to the light `v` (`inf` if `v` is no light). -/
noncomputable def Dm (g : Nat → Nat → Nat) (N inf ca ra v : Nat) : Nat :=
  if h : ∃ p : Nat × Nat, p.1 < N ∧ p.2 < N ∧ g p.1 p.2 = v then
    ((ca : Int) - h.choose.1).natAbs + ((ra : Int) - h.choose.2).natAbs
  else inf

theorem Dm_cell (M : Model lines N g) {c r : Nat} (hc : c < N) (hr : r < N) (inf ca ra : Nat) :
    Dm g N inf ca ra (g c r) = ((ca : Int) - c).natAbs + ((ra : Int) - r).natAbs := by
  have h : ∃ p : Nat × Nat, p.1 < N ∧ p.2 < N ∧ g p.1 p.2 = g c r := ⟨(c, r), hc, hr, rfl⟩
  unfold Dm
  rw [dite_eq_left h]
  obtain ⟨h1, h2, h3⟩ := h.choose_spec
  have e := M.inj _ _ _ _ h1 h2 hc hr h3
  have e' : h.choose = (c, r) := Prod.ext e.1 e.2
  rw [e']

theorem Dm_dark (M : Model lines N g) {v : Nat} (hv : ¬ Light lines v) (inf ca ra : Nat) :
    Dm g N inf ca ra v = inf := by
  unfold Dm
  rw [dite_eq_right]
  rintro ⟨⟨c, r⟩, hc, hr, e⟩
  exact hv ((M.lights v).2 ⟨c, r, hc, hr, e⟩)

theorem bfs_dist (M : Model lines N g) (A : Adj lines adj) (hN : 3 ≤ N)
    (hsize : N * N ≤ adj.size) {ca ra : Nat} (hca : ca < N) (hra : ra < N) :
    ∀ v, v < adj.size → (bfs adj (g ca ra))[v]! = Dm g N adj.size ca ra v := by
  have hlight : ∀ c r, c < N → r < N → g c r < adj.size :=
    fun c r hc hr => A.size _ ((M.lights _).2 ⟨c, r, hc, hr, rfl⟩)
  have h2N : 2 * N ≤ N * N := Nat.mul_le_mul_right N (by omega)
  refine bfs_get adj (g ca ra) (Dm g N adj.size ca ra) (hlight ca ra hca hra) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [Dm_cell M hca hra]; omega
  · intro v hv
    by_cases hl : Light lines v
    · obtain ⟨c, r, hc, hr, rfl⟩ := (M.lights v).1 hl
      rw [Dm_cell M hc hr] at hv
      have e := M.inj c r ca ra hc hr hca hra
      have : c = ca ∧ r = ra := by omega
      rw [this.1, this.2]
    · rw [Dm_dark M hl] at hv
      have := hlight ca ra hca hra
      omega
  · intro v
    by_cases hl : Light lines v
    · obtain ⟨c, r, hc, hr, rfl⟩ := (M.lights v).1 hl
      rw [Dm_cell M hc hr]; omega
    · rw [Dm_dark M hl]; exact Nat.le_refl _
  · intro u v hv
    exact A.size v ((Linked.light ((A.mem u v).1 hv)).2)
  · intro u v hv
    have hl := (A.mem u v).1 hv
    obtain ⟨c, r, hc, hr, rfl⟩ := (M.lights u).1 (Linked.light hl).1
    obtain ⟨c', r', hc', hr', rfl⟩ := (M.lights v).1 (Linked.light hl).2
    have hw := (M.wires c r c' r' hc hr hc' hr').1 hl
    rw [Dm_cell M hc hr, Dm_cell M hc' hr']
    omega
  · intro v hv0 hv1
    by_cases hl : Light lines v
    · obtain ⟨c, r, hc, hr, rfl⟩ := (M.lights v).1 hl
      rw [Dm_cell M hc hr] at hv0 ⊢
      have step : ∃ c' r', c' < N ∧ r' < N ∧
          ((c : Int) - c').natAbs + ((r : Int) - r').natAbs = 1 ∧
          ((ca : Int) - c').natAbs + ((ra : Int) - r').natAbs + 1 =
            ((ca : Int) - c).natAbs + ((ra : Int) - r).natAbs := by
        by_cases h1 : c < ca
        · exact ⟨c + 1, r, by omega, hr, by omega, by omega⟩
        · by_cases h2 : ca < c
          · exact ⟨c - 1, r, by omega, hr, by omega, by omega⟩
          · by_cases h3 : r < ra
            · exact ⟨c, r + 1, hc, by omega, by omega, by omega⟩
            · exact ⟨c, r - 1, hc, by omega, by omega, by omega⟩
      obtain ⟨c', r', hc', hr', h1, h2⟩ := step
      refine ⟨g c' r', ?_, ?_⟩
      · exact (mem_adj_iff M A hc' hr').2 ⟨c, r, ⟨hc, hr, by omega⟩, rfl⟩
      · rw [Dm_cell M hc' hr']; omega
    · rw [Dm_dark M hl] at hv1
      omega

theorem light_of_two {A : Adj lines adj} {a : Nat} (h : (adj[a]! : Array Nat).size = 2) :
    Light lines a := by
  have hne : (adj[a]! : Array Nat).toList ≠ [] := by
    intro e
    have := congrArg List.length e
    rw [Array.length_toList, h] at this
    simp at this
  obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ hne
  exact (Linked.light ((A.mem a j).1 hj)).1

/-- The corner `a` and its nearest corner `b` that `frame` finds, as cells of the grid. -/
theorem frame_spec (M : Model lines N g) (A : Adj lines adj) (hN : 3 ≤ N)
    (hsize : N * N ≤ adj.size) :
    ∃ f ca ra cb rb, frame adj = some f ∧ ca < N ∧ ra < N ∧ cb < N ∧ rb < N ∧
      (ca = 0 ∨ ca + 1 = N) ∧ (ra = 0 ∨ ra + 1 = N) ∧ (cb = 0 ∨ cb + 1 = N) ∧
      (rb = 0 ∨ rb + 1 = N) ∧
      ((ca : Int) - cb).natAbs + ((ra : Int) - rb).natAbs + 1 = N ∧
      f.a = g ca ra ∧ f.b = g cb rb ∧ f.dA[f.b]! + 1 = N ∧
      (∀ v, v < adj.size → f.dA[v]! = Dm g N adj.size ca ra v) ∧
      (∀ v, v < adj.size → f.dB[v]! = Dm g N adj.size cb rb v) := by
  have hlight : ∀ c r, c < N → r < N → g c r < adj.size :=
    fun c r hc hr => A.size _ ((M.lights _).2 ⟨c, r, hc, hr, rfl⟩)
  -- the first corner
  obtain ⟨a, hfa, ha, ha2⟩ := firstCorner_spec adj 0
    ⟨g 0 0, Nat.zero_le _, hlight 0 0 (by omega) (by omega),
      (size_two_iff M A hN (by omega) (by omega)).2 ⟨Or.inl rfl, Or.inl rfl⟩⟩
  obtain ⟨ca, ra, hca, hra, rfl⟩ := (M.lights a).1 (light_of_two (A := A) ha2)
  obtain ⟨hcA, hrA⟩ := (size_two_iff M A hN hca hra).1 ha2
  -- the nearest corner
  have hdA := bfs_dist M A hN hsize hca hra
  obtain ⟨b, hnb, hb, hb2, hba, hmin⟩ := nearestCorner_spec adj (bfs adj (g ca ra)) (g ca ra)
    ⟨g (N - 1 - ca) ra, hlight _ _ (by omega) hra,
      (size_two_iff M A hN (by omega) hra).2 ⟨by omega, hrA⟩,
      ne_of_cells M (p := (N - 1 - ca, ra)) (q := (ca, ra)) (by omega) hra hca hra
        (by simp [Prod.ext_iff]; omega)⟩
  obtain ⟨cb, rb, hcb, hrb, rfl⟩ := (M.lights b).1 (light_of_two (A := A) hb2)
  obtain ⟨hcB, hrB⟩ := (size_two_iff M A hN hcb hrb).1 hb2
  have hne : ¬ (cb = ca ∧ rb = ra) := by
    rintro ⟨rfl, rfl⟩
    exact hba rfl
  have hm := hmin (g (N - 1 - ca) ra) (hlight _ _ (by omega) hra)
    ((size_two_iff M A hN (by omega) hra).2 ⟨by omega, hrA⟩)
    (ne_of_cells M (p := (N - 1 - ca, ra)) (q := (ca, ra)) (by omega) hra hca hra
      (by simp [Prod.ext_iff]; omega))
  rw [hdA _ hb, hdA _ (hlight _ _ (by omega) hra), Dm_cell M hcb hrb,
    Dm_cell M (by omega) hra] at hm
  have hdist : ((ca : Int) - cb).natAbs + ((ra : Int) - rb).natAbs + 1 = N := by omega
  refine ⟨⟨g ca ra, g cb rb, bfs adj (g ca ra), bfs adj (g cb rb)⟩, ca, ra, cb, rb, ?_, hca, hra,
    hcb, hrb, hcA, hrA, hcB, hrB, hdist, rfl, rfl, ?_, hdA, bfs_dist M A hN hsize hcb hrb⟩
  · unfold frame
    rw [hfa]
    simp only []
    rw [hnb]
  · show (bfs adj (g ca ra))[g cb rb]! + 1 = N
    rw [hdA _ hb, Dm_cell M hcb hrb]
    omega

end Frame

end Aoc.Y2026.Day06.Proofs

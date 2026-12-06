import Aoc.Y2026.Day06.Proofs.Model

/-! The lights next to a light of the grid, and the corners as the lights with two of them. -/

namespace Aoc.Y2026.Day06.Proofs

theorem Linked.light {lines : List Line} {i j : Nat} (h : Linked lines i j) :
    Light lines i ∧ Light lines j := by
  obtain ⟨a, bs, hm, h | h⟩ := h
  · exact ⟨⟨a, bs, hm, Or.inl h.1.symm⟩, ⟨a, bs, hm, Or.inr h.2⟩⟩
  · exact ⟨⟨a, bs, hm, Or.inr h.2⟩, ⟨a, bs, hm, Or.inl h.1.symm⟩⟩

section Degree

variable {lines : List Line} {N : Nat} {g : Nat → Nat → Nat} {adj : Array (Array Nat)}

/-- `c', r'` is a cell of the grid next to `c, r`. -/
def Nb (N c r c' r' : Nat) : Prop :=
  c' < N ∧ r' < N ∧ ((c : Int) - c').natAbs + ((r : Int) - r').natAbs = 1

theorem mem_adj_iff (M : Model lines N g) (A : Adj lines adj) {c r : Nat} (hc : c < N)
    (hr : r < N) {j : Nat} :
    j ∈ (adj[g c r]! : Array Nat).toList ↔ ∃ c' r', Nb N c r c' r' ∧ g c' r' = j := by
  rw [A.mem]
  constructor
  · intro h
    obtain ⟨c', r', hc', hr', rfl⟩ := (M.lights j).1 (Linked.light h).2
    exact ⟨c', r', ⟨hc', hr', (M.wires c r c' r' hc hr hc' hr').1 h⟩, rfl⟩
  · rintro ⟨c', r', ⟨hc', hr', hn⟩, rfl⟩
    exact (M.wires c r c' r' hc hr hc' hr').2 hn

theorem ne_of_cells (M : Model lines N g) {p q : Nat × Nat} (hp1 : p.1 < N) (hp2 : p.2 < N)
    (hq1 : q.1 < N) (hq2 : q.2 < N) (h : p ≠ q) : g p.1 p.2 ≠ g q.1 q.2 := by
  intro e
  have := M.inj _ _ _ _ hp1 hp2 hq1 hq2 e
  exact h (Prod.ext this.1 this.2)

theorem three_le (M : Model lines N g) (A : Adj lines adj) {c r : Nat} (hc : c < N) (hr : r < N)
    (p q s : Nat × Nat) (hp : Nb N c r p.1 p.2) (hq : Nb N c r q.1 q.2) (hs : Nb N c r s.1 s.2)
    (hpq : p ≠ q) (hps : p ≠ s) (hqs : q ≠ s) : 3 ≤ (adj[g c r]! : Array Nat).size := by
  have h1 := ne_of_cells M hp.1 hp.2.1 hq.1 hq.2.1 hpq
  have h2 := ne_of_cells M hp.1 hp.2.1 hs.1 hs.2.1 hps
  have h3 := ne_of_cells M hq.1 hq.2.1 hs.1 hs.2.1 hqs
  have nd : [g p.1 p.2, g q.1 q.2, g s.1 s.2].Nodup := by
    simp [List.nodup_cons, h1, h2, h3]
  have sub : [g p.1 p.2, g q.1 q.2, g s.1 s.2] ⊆ (adj[g c r]! : Array Nat).toList := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact (mem_adj_iff M A hc hr).2 ⟨_, _, hp, rfl⟩
    · exact (mem_adj_iff M A hc hr).2 ⟨_, _, hq, rfl⟩
    · exact (mem_adj_iff M A hc hr).2 ⟨_, _, hs, rfl⟩
  have := nd.length_le_of_subset sub
  simpa using this

theorem two_le (M : Model lines N g) (A : Adj lines adj) {c r : Nat} (hc : c < N) (hr : r < N)
    (p q : Nat × Nat) (hp : Nb N c r p.1 p.2) (hq : Nb N c r q.1 q.2)
    (hpq : p ≠ q) : 2 ≤ (adj[g c r]! : Array Nat).size := by
  have h1 := ne_of_cells M hp.1 hp.2.1 hq.1 hq.2.1 hpq
  have nd : [g p.1 p.2, g q.1 q.2].Nodup := by
    simp [List.nodup_cons, h1]
  have sub : [g p.1 p.2, g q.1 q.2] ⊆ (adj[g c r]! : Array Nat).toList := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact (mem_adj_iff M A hc hr).2 ⟨_, _, hp, rfl⟩
    · exact (mem_adj_iff M A hc hr).2 ⟨_, _, hq, rfl⟩
  have := nd.length_le_of_subset sub
  simpa using this

theorem le_two (M : Model lines N g) (A : Adj lines adj) {c r : Nat} (hc : c < N) (hr : r < N)
    (p q : Nat × Nat)
    (hall : ∀ c' r', Nb N c r c' r' → (c', r') = p ∨ (c', r') = q) :
    (adj[g c r]! : Array Nat).size ≤ 2 := by
  have sub : (adj[g c r]! : Array Nat).toList ⊆ [g p.1 p.2, g q.1 q.2] := by
    intro w hw
    obtain ⟨c', r', hn, rfl⟩ := (mem_adj_iff M A hc hr).1 hw
    rcases hall c' r' hn with e | e
    · simp [← e]
    · simp [← e]
  have := (A.nodup (g c r)).length_le_of_subset sub
  simpa using this

/-- The lights with two neighbours are the corners of the grid. -/
theorem size_two_iff (M : Model lines N g) (A : Adj lines adj) (hN : 3 ≤ N) {c r : Nat}
    (hc : c < N) (hr : r < N) :
    (adj[g c r]! : Array Nat).size = 2 ↔ (c = 0 ∨ c + 1 = N) ∧ (r = 0 ∨ r + 1 = N) := by
  constructor
  · intro h
    refine Decidable.byContradiction fun hn => ?_
    have h3 : 3 ≤ (adj[g c r]! : Array Nat).size := by
      have : (0 < c ∧ c + 1 < N) ∨ (0 < r ∧ r + 1 < N) := by omega
      rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · by_cases h4 : r + 1 < N
        · refine three_le M A hc hr (c + 1, r) (c - 1, r) (c, r + 1) ?_ ?_ ?_ ?_ ?_ ?_
          all_goals first | (simp only [Nb]; omega) | (simp [Prod.ext_iff] <;> omega)
        · refine three_le M A hc hr (c + 1, r) (c - 1, r) (c, r - 1) ?_ ?_ ?_ ?_ ?_ ?_
          all_goals first | (simp only [Nb]; omega) | (simp [Prod.ext_iff] <;> omega)
      · by_cases h4 : c + 1 < N
        · refine three_le M A hc hr (c, r + 1) (c, r - 1) (c + 1, r) ?_ ?_ ?_ ?_ ?_ ?_
          all_goals first | (simp only [Nb]; omega) | (simp [Prod.ext_iff] <;> omega)
        · refine three_le M A hc hr (c, r + 1) (c, r - 1) (c - 1, r) ?_ ?_ ?_ ?_ ?_ ?_
          all_goals first | (simp only [Nb]; omega) | (simp [Prod.ext_iff] <;> omega)
    omega
  · intro h
    have a := two_le (M := M) (A := A) hc hr
    have b := le_two (M := M) (A := A) hc hr
    have key : ∀ p q : Nat × Nat, Nb N c r p.1 p.2 → Nb N c r q.1 q.2 → p ≠ q →
        (∀ c' r', Nb N c r c' r' → (c', r') = p ∨ (c', r') = q) →
        (adj[g c r]! : Array Nat).size = 2 :=
      fun p q hp hq hpq hall => Nat.le_antisymm (b p q hall) (a p q hp hq hpq)
    rcases h with ⟨h1 | h1, h2 | h2⟩
    · exact key (c + 1, r) (c, r + 1) (by simp only [Nb]; omega) (by simp only [Nb]; omega)
        (by simp [Prod.ext_iff] <;> omega) (fun c' r' hn => by simp only [Nb] at hn; simp [Prod.ext_iff]; omega)
    · exact key (c + 1, r) (c, r - 1) (by simp only [Nb]; omega) (by simp only [Nb]; omega)
        (by simp [Prod.ext_iff] <;> omega) (fun c' r' hn => by simp only [Nb] at hn; simp [Prod.ext_iff]; omega)
    · exact key (c - 1, r) (c, r + 1) (by simp only [Nb]; omega) (by simp only [Nb]; omega)
        (by simp [Prod.ext_iff] <;> omega) (fun c' r' hn => by simp only [Nb] at hn; simp [Prod.ext_iff]; omega)
    · exact key (c - 1, r) (c, r - 1) (by simp only [Nb]; omega) (by simp only [Nb]; omega)
        (by simp [Prod.ext_iff] <;> omega) (fun c' r' hn => by simp only [Nb] at hn; simp [Prod.ext_iff]; omega)

end Degree

end Aoc.Y2026.Day06.Proofs

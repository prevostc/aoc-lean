import Aoc.Y2026.Day06.Solution

/-! Breadth-first search computes the distance: `bfs adj s` is `D` on the indices of `adj`, for
any `D` with the local properties of a distance from `s` (`adj.size` standing for "unreached").
No grid in here: the grid facts live elsewhere. -/

namespace Aoc.Y2026.Day06.Proofs
open Aoc.Y2026.Day06

theorem get_set (a : Array Nat) (v w x : Nat) (hw : w < a.size) :
    (a.set! v x)[w]! = if v = w then x else a[w]! := by
  have : w < (a.set! v x).size := by simpa using hw
  rw [getElem!_pos (a.set! v x) w this, getElem!_pos a w hw]
  simp [Array.set!_eq_setIfInBounds]
  split <;> simp_all

theorem get_rep (n x w : Nat) (hw : w < n) : (Array.replicate n x)[w]! = x := by
  rw [getElem!_pos (Array.replicate n x) w (by simpa using hw)]
  simp

/-- The state of the scan of one level, once the neighbours `sc` of its lights have been looked
at: `dist` knows the lights of distance `≤ lv` and, among `sc`, those of distance `lv + 1`;
`next` lists the lights of `sc` further than `lv`. -/
structure Inv (N : Nat) (D : Nat → Nat) (lv : Nat) (dist next : Array Nat) (sc : List Nat) :
    Prop where
  size : dist.size = N
  dist_eq : ∀ v, v < N →
    dist[v]! = if D v ≤ lv then D v else if v ∈ sc then lv + 1 else N
  next_iff : ∀ v, v ∈ next.toList ↔ v ∈ sc ∧ lv < D v
  sc_le : ∀ v ∈ sc, D v ≤ lv + 1 ∧ v < N

theorem Inv.congr {N D lv dist next} {sc sc' : List Nat} (h : Inv N D lv dist next sc)
    (e : ∀ v, v ∈ sc ↔ v ∈ sc') : Inv N D lv dist next sc' where
  size := h.size
  dist_eq v hv := by rw [h.dist_eq v hv]; simp [e]
  next_iff v := by rw [h.next_iff v, e]
  sc_le v hv := h.sc_le v ((e v).2 hv)

theorem scanNbrs_inv (N : Nat) (D : Nat → Nat) (lv : Nat) (hlv : lv < N) (nbrs : Array Nat)
    (hn : ∀ v ∈ nbrs.toList, D v ≤ lv + 1 ∧ v < N) :
    ∀ (j : Nat) (dist next : Array Nat) (sc : List Nat), Inv N D lv dist next sc →
      Inv N D lv (scanNbrs nbrs j lv N dist next).1 (scanNbrs nbrs j lv N dist next).2
        (nbrs.toList.drop j ++ sc) := by
  intro j dist next
  induction j, dist, next using scanNbrs.induct nbrs lv N with
  | case1 j dist next h v hc ih =>
    intro sc inv
    have hv := hn nbrs[j] (by simp)
    have hc' : dist[nbrs[j]]! = N := by simpa using hc
    have d := inv.dist_eq _ hv.2
    rw [hc'] at d
    have hgt : lv < D nbrs[j] := by
      apply Nat.lt_of_not_le
      intro hle
      rw [ite_eq_left hle] at d
      omega
    have inv' : Inv N D lv (dist.set! nbrs[j] (lv + 1)) (next.push nbrs[j]) (nbrs[j] :: sc) := by
      refine ⟨by simp [inv.size], ?_, ?_, ?_⟩
      · intro w hw
        rw [get_set _ _ _ _ (by rw [inv.size]; exact hw)]
        by_cases e : nbrs[j] = w
        · subst e
          simp [ite_eq_right (show ¬ D nbrs[j] ≤ lv by omega)]
        · rw [ite_eq_right e, inv.dist_eq w hw]
          simp [Ne.symm e]
      · intro w
        simp only [Array.toList_push, List.mem_append, List.mem_singleton, inv.next_iff]
        constructor
        · rintro (⟨h1, h2⟩ | rfl)
          · exact ⟨List.mem_cons_of_mem _ h1, h2⟩
          · exact ⟨List.mem_cons_self, hgt⟩
        · rintro ⟨h1, h2⟩
          rcases List.mem_cons.1 h1 with rfl | h1
          · exact Or.inr rfl
          · exact Or.inl ⟨h1, h2⟩
      · intro w hw
        rcases List.mem_cons.1 hw with rfl | hw
        · exact hv
        · exact inv.sc_le w hw
    have := ih _ inv'
    rw [scanNbrs, dite_eq_left h]
    have hc2 : (dist[nbrs[j]]! == N) = true := hc
    rw [ite_eq_left hc2]
    refine this.congr fun w => ?_
    rw [List.drop_eq_getElem_cons (i := j) (by simpa using h)]
    simp only [List.mem_append, List.mem_cons]
    grind
  | case2 j dist next h v hc ih =>
    intro sc inv
    have hv := hn nbrs[j] (by simp)
    have hc' : dist[nbrs[j]]! ≠ N := by simpa using hc
    have d := inv.dist_eq _ hv.2
    have key : D nbrs[j] ≤ lv ∨ nbrs[j] ∈ sc := by
      apply Classical.byContradiction
      intro hh
      have h1 : ¬ D nbrs[j] ≤ lv := fun x => hh (Or.inl x)
      have h2 : ¬ nbrs[j] ∈ sc := fun x => hh (Or.inr x)
      rw [ite_eq_right h1, ite_eq_right h2] at d
      exact hc' d
    have inv' : Inv N D lv dist next (nbrs[j] :: sc) := by
      refine ⟨inv.size, ?_, ?_, ?_⟩
      · intro w hw
        rw [inv.dist_eq w hw]
        by_cases e : w = nbrs[j]
        · subst e
          rcases key with k | k
          · simp [k]
          · simp [k]
        · simp [e]
      · intro w
        rw [inv.next_iff w]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨List.mem_cons_of_mem _ h1, h2⟩
        · rintro ⟨h1, h2⟩
          rcases List.mem_cons.1 h1 with rfl | h1
          · refine ⟨?_, h2⟩
            rcases key with k | k
            · omega
            · exact k
          · exact ⟨h1, h2⟩
      · intro w hw
        rcases List.mem_cons.1 hw with rfl | hw
        · exact hv
        · exact inv.sc_le w hw
    have := ih _ inv'
    rw [scanNbrs, dite_eq_left h]
    have hc2 : ¬ (dist[nbrs[j]]! == N) = true := hc
    rw [ite_eq_right hc2]
    refine this.congr fun w => ?_
    rw [List.drop_eq_getElem_cons (i := j) (by simpa using h)]
    simp only [List.mem_append, List.mem_cons]
    grind
  | case3 j dist next h =>
    intro sc inv
    rw [scanNbrs, dite_eq_right h]
    rw [List.drop_of_length_le (by simpa using Nat.le_of_not_lt h)]
    simpa using inv

theorem scanLevel_inv (adj : Array (Array Nat)) (D : Nat → Nat) (lv : Nat) (hlv : lv < adj.size)
    (hnb : ∀ (u v : Nat), v ∈ (adj[u]! : Array Nat).toList → v < adj.size)
    (hstep : ∀ (u v : Nat), v ∈ (adj[u]! : Array Nat).toList → D v ≤ D u + 1)
    (frontier : Array Nat) (hfr : ∀ u ∈ frontier.toList, D u = lv) :
    ∀ (i : Nat) (dist next : Array Nat) (sc : List Nat), Inv adj.size D lv dist next sc →
      Inv adj.size D lv (scanLevel adj frontier i lv adj.size dist next).1
        (scanLevel adj frontier i lv adj.size dist next).2
        ((frontier.toList.drop i).flatMap (fun u => (adj[u]! : Array Nat).toList) ++ sc) := by
  intro i dist next
  induction i, dist, next using scanLevel.induct adj frontier lv adj.size with
  | case1 i dist next h d1 n1 e ih =>
    intro sc inv
    have hu : frontier[i] ∈ frontier.toList := by simp
    have inv1 := scanNbrs_inv adj.size D lv hlv (adj[frontier[i]]!)
      (fun v hv => ⟨by have := hstep _ _ hv; have := hfr _ hu; omega, hnb _ _ hv⟩)
      0 dist next sc inv
    rw [e] at inv1
    have := ih _ inv1
    have eq : scanLevel adj frontier i lv adj.size dist next
        = scanLevel adj frontier (i + 1) lv adj.size d1 n1 := by
      rw [scanLevel, dite_eq_left h]
      simp [e]
    rw [eq]
    refine this.congr fun w => ?_
    rw [List.drop_eq_getElem_cons (i := i) (by simpa using h)]
    simp only [List.mem_append, List.flatMap_cons, List.drop_zero]
    grind
  | case2 i dist next h =>
    intro sc inv
    rw [scanLevel, dite_eq_right h]
    rw [List.drop_of_length_le (by simpa using Nat.le_of_not_lt h)]
    simpa using inv

/-- The state at the start of level `lv`: `fr` lists exactly the lights at distance `lv`, and
`dist` knows those at distance `≤ lv`. -/
structure Lvl (N : Nat) (D : Nat → Nat) (lv : Nat) (fr dist : Array Nat) : Prop where
  size : dist.size = N
  dist_eq : ∀ v, v < N → dist[v]! = if D v ≤ lv then D v else N
  sound : ∀ v ∈ fr.toList, D v = lv
  complete : ∀ v, D v = lv → lv < N → v ∈ fr.toList

theorem level_step (adj : Array (Array Nat)) (D : Nat → Nat) (lv : Nat) (hlv : lv < adj.size)
    (hnb : ∀ (u v : Nat), v ∈ (adj[u]! : Array Nat).toList → v < adj.size)
    (hstep : ∀ (u v : Nat), v ∈ (adj[u]! : Array Nat).toList → D v ≤ D u + 1)
    (hpar : ∀ v, 0 < D v → D v < adj.size →
      ∃ u, v ∈ (adj[u]! : Array Nat).toList ∧ D u + 1 = D v)
    (fr dist d1 n1 : Array Nat) (L : Lvl adj.size D lv fr dist)
    (e : scanLevel adj fr 0 lv adj.size dist #[] = (d1, n1)) :
    Lvl adj.size D (lv + 1) n1 d1 := by
  have inv0 : Inv adj.size D lv dist #[] [] :=
    ⟨L.size, fun v hv => by simp [L.dist_eq v hv], fun v => by simp, fun v hv => by simp at hv⟩
  have inv := scanLevel_inv adj D lv hlv hnb hstep fr L.sound 0 dist #[] [] inv0
  rw [e] at inv
  simp only [List.drop_zero, List.append_nil] at inv
  have hsc : ∀ v, D v = lv + 1 → lv + 1 < adj.size →
      v ∈ fr.toList.flatMap (fun u => (adj[u]! : Array Nat).toList) := by
    intro v hv hlt
    obtain ⟨u, hu, hD⟩ := hpar v (by omega) (by omega)
    have : u ∈ fr.toList := L.complete u (by omega) hlv
    exact List.mem_flatMap.2 ⟨u, this, hu⟩
  constructor
  · simpa using inv.size
  · intro v hv
    rw [inv.dist_eq v hv]
    by_cases a : D v ≤ lv
    · simp [a, show D v ≤ lv + 1 by omega]
    · rw [ite_eq_right a]
      by_cases b : D v ≤ lv + 1
      · rw [ite_eq_left b]
        have hD : D v = lv + 1 := by omega
        by_cases c : v ∈ fr.toList.flatMap (fun u => (adj[u]! : Array Nat).toList)
        · rw [ite_eq_left c]; omega
        · rw [ite_eq_right c]
          rcases Nat.lt_or_ge (lv + 1) adj.size with hlt | hge
          · exact absurd (hsc v hD hlt) c
          · omega
      · rw [ite_eq_right b]
        have : ¬ v ∈ fr.toList.flatMap (fun u => (adj[u]! : Array Nat).toList) := by
          intro c
          have := (inv.sc_le v c).1
          omega
        rw [ite_eq_right this]
  · intro v hv
    rw [inv.next_iff v] at hv
    have := (inv.sc_le v hv.1).1
    omega
  · intro v hv hlt
    rw [inv.next_iff v]
    exact ⟨hsc v hv hlt, by omega⟩

/-- No light at distance `lv` means no finite distance above it. -/
theorem no_far (adj : Array (Array Nat)) (D : Nat → Nat) (lv : Nat)
    (hpar : ∀ v, 0 < D v → D v < adj.size →
      ∃ u, v ∈ (adj[u]! : Array Nat).toList ∧ D u + 1 = D v)
    (hempty : ∀ v, D v ≠ lv) : ∀ k v, D v = lv + 1 + k → ¬ D v < adj.size := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro v hv hlt
    obtain ⟨u, _, hu⟩ := hpar v (by omega) hlt
    by_cases c : D u = lv
    · exact hempty u c
    · have := ih (k - 1) (by omega) u (by omega)
      omega

theorem bfsLoop_spec (adj : Array (Array Nat)) (D : Nat → Nat)
    (hDle : ∀ v, D v ≤ adj.size)
    (hnb : ∀ (u v : Nat), v ∈ (adj[u]! : Array Nat).toList → v < adj.size)
    (hstep : ∀ (u v : Nat), v ∈ (adj[u]! : Array Nat).toList → D v ≤ D u + 1)
    (hpar : ∀ v, 0 < D v → D v < adj.size →
      ∃ u, v ∈ (adj[u]! : Array Nat).toList ∧ D u + 1 = D v) :
    ∀ fuel lv (fr dist : Array Nat), lv + fuel = adj.size → Lvl adj.size D lv fr dist →
      ∀ v, v < adj.size → (bfsLoop adj adj.size fuel lv fr dist)[v]! = D v := by
  intro fuel
  induction fuel with
  | zero =>
    intro lv fr dist hl L v hv
    rw [bfsLoop, L.dist_eq v hv]
    have := hDle v
    split <;> omega
  | succ fuel ih =>
    intro lv fr dist hl L v hv
    have hlv : lv < adj.size := by omega
    rw [bfsLoop]
    by_cases hemp : fr.isEmpty = true
    · rw [ite_eq_left hemp, L.dist_eq v hv]
      have hnil : ∀ w, D w ≠ lv := by
        intro w hw
        have := L.complete w hw hlv
        have : fr.toList = [] := by simpa using hemp
        simp_all
      have := hDle v
      split
      · rfl
      · by_cases hh : D v < adj.size
        · exact absurd hh (no_far adj D lv hpar hnil (D v - (lv + 1)) v (by omega))
        · omega
    · rw [ite_eq_right hemp]
      rcases h : scanLevel adj fr 0 lv adj.size dist #[] with ⟨d1, n1⟩
      dsimp only
      exact ih (lv + 1) n1 d1 (by omega)
        (level_step adj D lv hlv hnb hstep hpar fr dist d1 n1 L h) v hv

theorem bfs_get (adj : Array (Array Nat)) (s : Nat) (D : Nat → Nat)
    (hs : s < adj.size)
    (hD0 : D s = 0) (hDz : ∀ v, D v = 0 → v = s)
    (hDle : ∀ v, D v ≤ adj.size)
    (hnb : ∀ (u v : Nat), v ∈ (adj[u]! : Array Nat).toList → v < adj.size)
    (hstep : ∀ (u v : Nat), v ∈ (adj[u]! : Array Nat).toList → D v ≤ D u + 1)
    (hpar : ∀ v, 0 < D v → D v < adj.size →
      ∃ u, v ∈ (adj[u]! : Array Nat).toList ∧ D u + 1 = D v) :
    ∀ v, v < adj.size → (bfs adj s)[v]! = D v := by
  have L : Lvl adj.size D 0 #[s] ((Array.replicate adj.size adj.size).set! s 0) := by
    refine ⟨by simp, ?_, ?_, ?_⟩
    · intro v hv
      rw [get_set _ _ _ _ (by simpa using hv), get_rep _ _ _ hv]
      by_cases e : s = v
      · subst e; simp [hD0]
      · have : D v ≠ 0 := fun h => e (hDz v h).symm
        simp [e]
        omega
    · intro v hv
      simp at hv; subst hv; exact hD0
    · intro v hv _
      simp [hDz v hv]
  exact bfsLoop_spec adj D hDle hnb hstep hpar adj.size 0 _ _ (by omega) L

end Aoc.Y2026.Day06.Proofs

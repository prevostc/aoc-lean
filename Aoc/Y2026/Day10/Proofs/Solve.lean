import Aoc.Y2026.Day10.Proofs.Joint

/-! `solve1` and `solve2` are right on any board where each robot has an area and a shelter of
its own. -/

namespace Aoc.Y2026.Day10.Proofs
open Aoc.Y2026.Day10

/-- What the puzzle input promises, about a board. -/
structure Fine (b : Board) : Prop where
  alone : ∀ s ∈ b.starts, ∀ t ∈ b.starts, Reach b s t → s = t
  shelter : ∀ s ∈ b.starts, ∃ t, t < b.size ∧ b.tile t = 'S' ∧ Reach b s t
  one : ∀ s ∈ b.starts, ∀ t u, t < b.size → u < b.size → b.tile t = 'S' → b.tile u = 'S' →
    Reach b s t → Reach b s u → t = u

/-- Every robot in a shelter, no two in the same. -/
def Solved (b : Board) (ps : List Nat) : Prop :=
  (∀ p ∈ ps, p < b.size ∧ b.tile p = 'S') ∧ ps.Nodup

theorem free_of_start {b : Board} {s : Nat} (h : s ∈ b.starts) : Free b s := by
  simp only [Board.starts, List.mem_filter, List.mem_range, decide_eq_true_eq] at h
  exact ⟨h.1, by rw [h.2]; decide⟩

theorem run_free {b : Board} {i : Nat} (h : Free b i) (w : List (Fin 4)) : Free b (run b i w) := by
  induction w generalizing i with
  | nil => exact h
  | cons d w ih => exact ih (move_free h d.val)

/-- The area of a robot, and what it means for that robot to be in a shelter. -/
theorem robot {b : Board} (F : Fine b) {s : Nat} (hs : s ∈ b.starts) :
    Usable (b.area s) ∧
      (∀ w, b.tile (run b s w) = 'S' ↔ Proofs.Area.run (b.area s) 0 w = (b.area s).goal) ∧
      ∃ w, Proofs.Area.run (b.area s) 0 w = (b.area s).goal := by
  have free := free_of_start hs
  obtain ⟨cell, H⟩ := area_of free
  have walk : ∀ w, Proofs.Area.run (b.area s) 0 w < (b.area s).n ∧
      run b s w = cell (Proofs.Area.run (b.area s) 0 w) := by
    intro w
    have := H.walk H.pos w
    rwa [H.start] at this
  obtain ⟨t, htlt, htS, w0, hw0⟩ := F.shelter s hs
  have hg : (b.area s).goal < (b.area s).n ∧ b.tile (cell (b.area s).goal) = 'S' := by
    apply H.goal
    refine ⟨_, (walk w0).1, ?_⟩
    rw [← (walk w0).2, hw0]
    exact htS
  have iff : ∀ w, b.tile (run b s w) = 'S'
      ↔ Proofs.Area.run (b.area s) 0 w = (b.area s).goal := by
    intro w
    constructor
    · intro h
      apply H.inj _ (walk w).1 _ hg.1
      rw [← (walk w).2]
      exact F.one s hs _ _ (run_free free w).1 (H.free _ hg.1).1 h hg.2 ⟨w, rfl⟩ (H.reach _ hg.1)
    · intro h
      rw [(walk w).2, h]
      exact hg.2
  exact ⟨⟨H.pos, H.closed, H.reversible, hg.1⟩, iff, w0, (iff w0).1 (hw0 ▸ htS)⟩

/-! ## Robot by robot -/

/-- The number of robots. -/
abbrev robots (b : Board) : Nat := b.starts.length

abbrev start (b : Board) (k : Nat) : Nat := b.starts.getD k 0

abbrev area (b : Board) (k : Nat) : Area := b.area (start b k)

theorem start_mem {b : Board} {k : Nat} (h : k < robots b) : start b k ∈ b.starts := by
  have : start b k = b.starts[k] := by simp [start, List.getD_eq_getElem?_getD, h]
  rw [this]
  exact List.getElem_mem h

theorem starts_eq (b : Board) : b.starts = (List.range (robots b)).map (start b) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [start, List.getD_eq_getElem?_getD, h1]

theorem start_inj {b : Board} {i j : Nat} (hi : i < robots b) (hj : j < robots b)
    (e : start b i = start b j) : i = j := by
  have nd : b.starts.Nodup := List.Pairwise.filter _ List.nodup_range
  have h : ∀ k (h : k < robots b), start b k = b.starts[k] := by
    intro k h
    simp [start, List.getD_eq_getElem?_getD, h]
  rw [h i hi, h j hj] at e
  have p := List.pairwise_iff_getElem.1 nd
  rcases Nat.lt_trichotomy i j with h' | h' | h'
  · exact absurd e (p i j hi hj h')
  · exact h'
  · exact absurd e.symm (p j i hj hi h')

/-- Where the robots are, if robot `k` has followed the instructions `w k`. -/
def positions (b : Board) (w : Nat → List (Fin 4)) : List Nat :=
  (List.range (robots b)).map fun k => run b (start b k) (w k)

theorem solved_iff {b : Board} (F : Fine b) (w : Nat → List (Fin 4)) :
    Solved b (positions b w) ↔
      ∀ k < robots b, Proofs.Area.run (area b k) 0 (w k) = (area b k).goal := by
  constructor
  · intro h k hk
    have mem : run b (start b k) (w k) ∈ positions b w :=
      List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩
    exact ((robot F (start_mem hk)).2.1 _).1 (h.1 _ mem).2
  · intro h
    have shelter : ∀ k < robots b, b.tile (run b (start b k) (w k)) = 'S' :=
      fun k hk => ((robot F (start_mem hk)).2.1 _).2 (h k hk)
    constructor
    · intro p hp
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hp
      have hk := List.mem_range.1 hk
      exact ⟨(run_free (free_of_start (start_mem hk)) _).1, shelter k hk⟩
    · unfold positions
      rw [List.Nodup, List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ (List.nodup_range (n := robots b))
      intro i j hi hj hne e
      have hi := List.mem_range.1 hi
      have hj := List.mem_range.1 hj
      apply hne
      apply start_inj hi hj
      apply F.alone _ (start_mem hi) _ (start_mem hj)
      have ri : Reach b (start b i) (run b (start b j) (w j)) := ⟨w i, e⟩
      have rj : Reach b (start b j) (run b (start b j) (w j)) := ⟨w j, rfl⟩
      exact ri.trans (rj.symm (free_of_start (start_mem hj)))

/-! ## Part 2 -/

def broadcast (b : Board) (ps : List Nat) (d : Fin 4) : List Nat := ps.map (b.move · d.val)

theorem foldl_broadcast (b : Board) (w : List (Fin 4)) (ps : List Nat) :
    w.foldl (broadcast b) ps = ps.map (run b · w) := by
  induction w generalizing ps with
  | nil => simp [run]
  | cons d w ih =>
    rw [List.foldl_cons, ih, broadcast, List.map_map]
    rfl

theorem stepAll_map (As : List Area) (f : Area → Nat) (d : Nat) :
    stepAll As (As.map f) d = As.map fun A => A.step (f A) d := by
  induction As with
  | nil => rfl
  | cons A As ih =>
    simp only [stepAll, List.map_cons, List.zipWith_cons_cons] at ih ⊢
    rw [ih]

theorem fits_run {As : List Area} (U : ∀ A ∈ As, Usable A) (w : List (Fin 4)) :
    Fits As (As.map fun A => Proofs.Area.run A 0 w) := by
  apply fits_map
  intro A hA
  have : ∀ (w : List (Fin 4)) a, a < A.n → Proofs.Area.run A a w < A.n := by
    intro w
    induction w with
    | nil => exact fun _ h => h
    | cons d w ih => exact fun a h => ih _ ((U A hA).closed a h d.val d.isLt)
  exact this w 0 (U A hA).pos

theorem joint_run {As : List Area} (U : ∀ A ∈ As, Usable A) (w : List (Fin 4)) :
    w.foldl (fun s d => jointStep As s d.val) 0
      = encode As (As.map fun A => Proofs.Area.run A 0 w) := by
  suffices ∀ r : List (Fin 4), r.reverse.foldl (fun s d => jointStep As s d.val) 0
      = encode As (As.map fun A => Proofs.Area.run A 0 r.reverse) by
    simpa using this w.reverse
  intro r
  induction r with
  | nil => exact (encode_zero As).symm
  | cons d r ih =>
    rw [List.reverse_cons, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, jointStep, decode_encode (fits_run U _),
      stepAll_map]
    congr 1
    apply List.map_congr_left
    intro A _
    simp [Proofs.Area.run, List.foldl_append]

theorem solve2_spec {b : Board} (F : Fine b)
    (solvable : ∃ w : List (Fin 4), Solved b (w.foldl (broadcast b) b.starts)) :
    Shortest (fun w : List (Fin 4) => Solved b (w.foldl (broadcast b) b.starts)) (solve2 b) := by
  have U : ∀ A ∈ b.areas, Usable A := by
    intro A hA
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hA
    exact (robot F hs).1
  have goals : Fits b.areas (b.areas.map (·.goal)) := fits_map _ fun A h => (U A h).goal
  have equiv : ∀ w : List (Fin 4), Solved b (w.foldl (broadcast b) b.starts) ↔
      w.foldl (fun s d => jointStep b.areas s d.val) 0
        = encode b.areas (b.areas.map (·.goal)) := by
    intro w
    have e : w.foldl (broadcast b) b.starts = positions b (fun _ => w) := by
      rw [foldl_broadcast]
      conv => lhs; rw [starts_eq b]
      rw [List.map_map]
      rfl
    rw [e, solved_iff F, joint_run U]
    have all : (∀ k < robots b, Proofs.Area.run (area b k) 0 w = (area b k).goal)
        ↔ ∀ A ∈ b.areas, Proofs.Area.run A 0 w = A.goal := by
      have m : b.areas = (List.range (robots b)).map (area b) := by
        unfold Board.areas
        conv => lhs; rw [starts_eq b]
        rw [List.map_map]
        rfl
      rw [m]
      simp [List.mem_map, List.mem_range]
    rw [all, ← List.map_inj_left]
    constructor
    · intro h
      rw [h]
    · intro h
      have := congrArg (decode b.areas) h
      rwa [decode_encode (fits_run U w), decode_encode goals] at this
  have reach : ∃ w : List (Fin 4), w.foldl (fun s d => jointStep b.areas s d.val) 0
      = encode b.areas (b.areas.map (·.goal)) := by
    obtain ⟨w, hw⟩ := solvable
    exact ⟨w, (equiv w).1 hw⟩
  have found : ∃ L, solve2 b = L ∧
      Shortest (fun w : List (Fin 4) => w.foldl (fun s d => jointStep b.areas s d.val) 0
        = encode b.areas (b.areas.map (·.goal))) L := by
    unfold solve2
    split
    case h_1 A B heq =>
      have UA : Usable A := U A (by rw [heq]; simp)
      have UB : Usable B := U B (by rw [heq]; simp)
      rw [heq] at reach ⊢
      obtain ⟨L, e, h⟩ := two_spec UA UB _ _
        (back_table UA #[{ A with goal := 0 }, { B with goal := 0 }] 0 rfl)
        (back_table UB #[{ A with goal := 0 }, { B with goal := 0 }] 1 rfl) reach
      refine ⟨L, ?_, h⟩
      simp only [e, Option.getD_some]
    case h_2 =>
      obtain ⟨L, e, h⟩ := many_spec U reach
      exact ⟨L, by rw [e, Option.getD_some], h⟩
  obtain ⟨L, e, h⟩ := found
  rw [e]
  constructor
  · obtain ⟨w, hw, hl⟩ := h.enough
    exact ⟨w, (equiv w).2 hw, hl⟩
  · intro w hw
    exact h.needed w ((equiv w).1 hw)

/-! ## Part 1 -/

/-- Moves one robot, unless another one is in the way. -/
def send (b : Board) (ps : List Nat) (x : Nat × Fin 4) : List Nat :=
  ps.modify x.1 fun p => if ps.contains (b.move p x.2.val) then p else b.move p x.2.val

/-- The instructions of `is` meant for robot `k`. -/
def own (k : Nat) (is : List (Nat × Fin 4)) : List (Fin 4) :=
  is.filterMap fun x => if x.1 = k then some x.2 else none

theorem own_append (k : Nat) (u v : List (Nat × Fin 4)) : own k (u ++ v) = own k u ++ own k v := by
  simp [own, List.filterMap_append]

/-- Robots never get in each other's way. -/
theorem send_positions {b : Board} (F : Fine b) (w : Nat → List (Fin 4)) (i : Nat) (d : Fin 4) :
    send b (positions b w) (i, d) = positions b fun k => w k ++ own k [(i, d)] := by
  apply List.ext_getElem
  · simp [send, positions]
  intro k h1 h2
  have hk : k < robots b := by simpa [positions] using h2
  have at_ : ∀ (v : Nat → List (Fin 4)) (h : k < (positions b v).length),
      (positions b v)[k] = run b (start b k) (v k) := by
    intro v h
    simp [positions]
  simp only [send] at h1 ⊢
  rw [List.getElem_modify, at_]
  by_cases hik : i = k
  · subst hik
    have o : own i [(i, d)] = [d] := by simp [own]
    simp only [↓reduceIte, at_, o]
    rw [run_append]
    show _ = b.move (run b (start b i) (w i)) d.val
    split
    case isFalse => rfl
    case isTrue h =>
      rw [List.contains_iff_mem] at h
      obtain ⟨j, hj, e⟩ := List.mem_map.1 h
      have hj := List.mem_range.1 hj
      have : j = i := by
        apply start_inj hj hk
        apply F.alone _ (start_mem hj) _ (start_mem hk)
        have rj : Reach b (start b j) (run b (start b j) (w j)) := ⟨w j, rfl⟩
        have ri : Reach b (start b i) (run b (start b j) (w j)) := by
          rw [e]
          exact Reach.trans ⟨w i, rfl⟩ (.move b _ d)
        exact rj.trans (ri.symm (free_of_start (start_mem hk)))
      rw [this] at e
      exact e
  · have o : own k [(i, d)] = [] := by simp [own, hik]
    rw [ite_eq_right hik, at_]
    simp only [o, List.append_nil]

theorem foldl_send {b : Board} (F : Fine b) (is : List (Nat × Fin 4)) :
    is.foldl (send b) b.starts = positions b fun k => own k is := by
  suffices ∀ r : List (Nat × Fin 4),
      r.reverse.foldl (send b) b.starts = positions b fun k => own k r.reverse by
    simpa using this is.reverse
  intro r
  induction r with
  | nil => exact starts_eq b
  | cons x r ih =>
    rw [List.reverse_cons, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, send_positions F, own_append]

theorem sum_map_add (l : List Nat) (f g : Nat → Nat) :
    (l.map fun k => f k + g k).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_indicator (K i : Nat) :
    ((List.range K).map fun k => if i = k then 1 else 0).sum = if i < K then 1 else 0 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    split <;> split <;> split <;> omega

theorem sum_own (K : Nat) (is : List (Nat × Fin 4)) :
    ((List.range K).map fun k => (own k is).length).sum ≤ is.length := by
  induction is with
  | nil =>
    have : ∀ l : List Nat, (l.map fun k => (own k []).length).sum = 0 := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih => rw [List.map_cons, List.sum_cons, ih]; rfl
    rw [this]
    exact Nat.zero_le _
  | cons x is ih =>
    have : (fun k => (own k (x :: is)).length)
        = fun k => (if x.1 = k then 1 else 0) + (own k is).length := by
      funext k
      simp only [own, List.filterMap_cons]
      split <;> rename_i h <;> split at h <;> simp_all <;> omega
    rw [this, sum_map_add, sum_indicator]
    simp only [List.length_cons]
    split <;> omega

theorem sum_le (l : List Nat) (f g : Nat → Nat) (h : ∀ k ∈ l, f k ≤ g k) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih fun k hk => h k (by simp [hk]))

theorem flatMap_one {α : Type} (K k : Nat) (f : Nat → List α) :
    ((List.range K).flatMap fun j => if j = k then f j else []) = if k < K then f k else [] := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [List.range_succ, List.flatMap_append, ih]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    by_cases h : K = k
    · subst h
      simp
    · by_cases h' : k < K
      · simp [h, h', Nat.lt_succ_of_lt h']
      · have : ¬k < K + 1 := by omega
        simp [h, h', this]

theorem solve1_spec {b : Board} (F : Fine b) :
    Shortest (fun is : List (Nat × Fin 4) => Solved b (is.foldl (send b) b.starts))
      (solve1 b) := by
  let dist := fun A : Area => (search (expandSteps A.step fun _ => 0) 0 A.n 0 A.goal).getD 0
  have total : solve1 b = ((List.range (robots b)).map fun k => dist (area b k)).sum := by
    have e : ∀ (l : List Area) (a : Nat),
        l.foldl (fun sum A => sum + dist A) a = a + (l.map dist).sum := by
      intro l
      induction l with
      | nil => simp
      | cons A l ih =>
        intro a
        rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
        omega
    show b.areas.foldl (fun sum A => sum + dist A) 0 = _
    rw [e, Nat.zero_add]
    unfold Board.areas
    conv => lhs; rw [starts_eq b]
    rw [List.map_map, List.map_map]
    rfl
  have each : ∀ k < robots b,
      Shortest (fun w => Proofs.Area.run (area b k) 0 w = (area b k).goal) (dist (area b k)) := by
    intro k hk
    have R := robot F (start_mem hk)
    exact single_spec R.1 R.2.2
  rw [total]
  constructor
  · have pick : ∀ k, ∃ w : List (Fin 4), k < robots b →
        Proofs.Area.run (area b k) 0 w = (area b k).goal ∧ w.length = dist (area b k) := by
      intro k
      by_cases hk : k < robots b
      · obtain ⟨w, h⟩ := (each k hk).enough
        exact ⟨w, fun _ => h⟩
      · exact ⟨[], fun h => absurd h hk⟩
    let w := fun k => Classical.choose (pick k)
    have hw : ∀ k < robots b, Proofs.Area.run (area b k) 0 (w k) = (area b k).goal ∧
        (w k).length = dist (area b k) := fun k hk => Classical.choose_spec (pick k) hk
    let is := (List.range (robots b)).flatMap fun k => (w k).map fun d => (k, d)
    have mine : ∀ k < robots b, own k is = w k := by
      intro k hk
      have e : own k is = (List.range (robots b)).flatMap fun j => if j = k then w j else [] := by
        simp only [is, own, List.filterMap_flatMap]
        congr 1
        funext j
        rw [List.filterMap_map]
        by_cases h : j = k
        · simp [h, Function.comp_def]
        · simp [h, Function.comp_def]
      rw [e, flatMap_one, ite_eq_left hk]
    refine ⟨is, ?_, ?_⟩
    · rw [foldl_send F, solved_iff F]
      intro k hk
      rw [mine k hk]
      exact (hw k hk).1
    · simp only [is, List.length_flatMap, List.length_map]
      congr 1
      apply List.map_congr_left
      intro k hk
      exact (hw k (List.mem_range.1 hk)).2
  · intro is h
    rw [foldl_send F, solved_iff F] at h
    refine Nat.le_trans (sum_le _ _ (fun k => (own k is).length) ?_) (sum_own _ _)
    intro k hk
    have hk := List.mem_range.1 hk
    exact (each k hk).needed _ (h k hk)

end Aoc.Y2026.Day10.Proofs

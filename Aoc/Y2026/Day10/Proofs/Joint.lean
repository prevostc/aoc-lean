import Aoc.Y2026.Day10.Proofs.Search
import Aoc.Y2026.Day10.Proofs.Area

/-! The three searches: one robot, two robots backwards, and any number of robots. Each finds
the fewest instructions that bring every robot to its shelter. -/

namespace Aoc.Y2026.Day10.Proofs
open Aoc.Y2026.Day10

/-- Facts about each area that the searches rely on. -/
structure Usable (A : Area) : Prop where
  pos : 0 < A.n
  closed : Closed A
  reversible : Reversible A
  goal : A.goal < A.n

/-! ## Words and paths -/

theorem path_of_word (f : Nat → Fin 4 → Nat) (a : Nat) (w : List (Fin 4)) :
    Path (fun x y => ∃ d, y = f x d) a (w.foldl f a) w.length := by
  suffices ∀ r : List (Fin 4),
      Path (fun x y => ∃ d, y = f x d) a (r.reverse.foldl f a) r.length by
    simpa using this w.reverse
  intro r
  induction r with
  | nil => exact .nil
  | cons d r ih =>
    rw [List.reverse_cons, List.foldl_append]
    exact .snoc ih ⟨d, rfl⟩

theorem word_of_path (f : Nat → Fin 4 → Nat) {a b k : Nat}
    (p : Path (fun x y => ∃ d, y = f x d) a b k) :
    ∃ w : List (Fin 4), w.length = k ∧ w.foldl f a = b := by
  induction p with
  | nil => exact ⟨[], rfl, rfl⟩
  | snoc _ e ih =>
    obtain ⟨w, hl, rfl⟩ := ih
    obtain ⟨d, rfl⟩ := e
    exact ⟨w ++ [d], by simp [hl], by simp⟩

/-- `n` is the length of a shortest word that works. -/
structure Shortest {α : Type} (works : List α → Prop) (n : Nat) : Prop where
  enough : ∃ w, works w ∧ w.length = n
  needed : ∀ w, works w → n ≤ w.length

theorem shortest_of_path (f : Nat → Fin 4 → Nat) {a b k : Nat}
    (h : ShortestPath (fun x y => ∃ d, y = f x d) a b k) :
    Shortest (fun w => w.foldl f a = b) k := by
  constructor
  · obtain ⟨w, hl, hw⟩ := word_of_path f h.path
    exact ⟨w, hw, hl⟩
  · intro w hw
    exact h.min _ (hw ▸ path_of_word f a w)

/-- The four directions. -/
def dirs : List Nat := [0, 1, 2, 3]

theorem mem_dirs (d : Nat) : d ∈ dirs ↔ d < 4 := by
  simp [dirs]; omega

theorem edge_dirs (g : Nat → Nat → Nat) :
    Edge (fun s => dirs.map (g s)) = fun x y => ∃ d : Fin 4, y = g x d.val := by
  funext x y
  apply propext
  simp only [Edge, List.mem_map, mem_dirs]
  constructor
  · rintro ⟨d, hd, rfl⟩; exact ⟨⟨d, hd⟩, rfl⟩
  · rintro ⟨d, rfl⟩; exact ⟨d.val, d.isLt, rfl⟩

/-! ## One robot -/

theorem single_spec {A : Area} (U : Usable A) (reach : ∃ w, Proofs.Area.run A 0 w = A.goal) :
    Shortest (fun w => Proofs.Area.run A 0 w = A.goal)
      ((search (expandSteps A.step fun _ => 0) 0 A.n 0 A.goal).getD 0) := by
  have G : Graph A.n (fun s => dirs.map (A.step s)) (fun _ => 0)
      (expandSteps A.step fun _ => 0) := by
    refine ⟨?_, fun _ _ _ _ => by omega, fun _ _ => by simp [dirs], fun _ _ _ _ _ => rfl⟩
    intro s hs c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    exact U.closed s hs d ((mem_dirs d).1 hd)
  have hr : ∃ k, Path (Edge fun s => dirs.map (A.step s)) 0 A.goal k := by
    obtain ⟨w, hw⟩ := reach
    refine ⟨w.length, ?_⟩
    rw [edge_dirs, ← hw]
    exact path_of_word (fun a d => A.step a d.val) 0 w
  obtain ⟨L, e, h⟩ := search_spec G U.pos rfl hr (h := 0) rfl
  rw [e, Option.getD_some]
  rw [edge_dirs] at h
  exact shortest_of_path (fun a d => A.step a d.val) h

/-! ## Joint states -/

/-- `as` holds one position per area. -/
inductive Fits : List Area → List Nat → Prop
  | nil : Fits [] []
  | cons {A As a as} : a < A.n → Fits As as → Fits (A :: As) (a :: as)

theorem encode_lt {As as} (h : Fits As as) : encode As as < total As := by
  induction h with
  | nil => simp [encode, total]
  | @cons A As a as ha _ ih =>
    simp only [encode, total]
    have : A.n * (encode As as + 1) ≤ A.n * total As := Nat.mul_le_mul_left _ ih
    rw [Nat.mul_add] at this
    omega

theorem decode_encode {As as} (h : Fits As as) : decode As (encode As as) = as := by
  induction h with
  | nil => rfl
  | @cons A As a as ha _ ih =>
    have hn : 0 < A.n := by omega
    simp only [encode, decode]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.add_mul_div_left _ _ hn,
      Nat.div_eq_of_lt ha, Nat.zero_add, ih]

theorem fits_decode {As : List Area} (h : ∀ A ∈ As, 0 < A.n) (s : Nat) :
    Fits As (decode As s) := by
  induction As generalizing s with
  | nil => exact .nil
  | cons A As ih =>
    exact .cons (Nat.mod_lt _ (h A (by simp))) (ih (fun B hB => h B (by simp [hB])) _)

theorem fits_map {As : List Area} (f : Area → Nat) (h : ∀ A ∈ As, f A < A.n) :
    Fits As (As.map f) := by
  induction As with
  | nil => exact .nil
  | cons A As ih => exact .cons (h A (by simp)) (ih fun B hB => h B (by simp [hB]))

theorem fits_step {As as} (h : Fits As as) (hc : ∀ A ∈ As, Closed A) {d : Nat} (hd : d < 4) :
    Fits As (stepAll As as d) := by
  induction h with
  | nil => exact .nil
  | @cons A As a as ha _ ih =>
    exact .cons (hc A (by simp) a ha d hd) (ih fun B hB => hc B (by simp [hB]))

theorem fits_get {As as} (h : Fits As as) (d : Nat) :
    ∀ i < As.length, as.getD i 0 < (As.getD i default).n ∧
      (stepAll As as d).getD i 0 = (As.getD i default).step (as.getD i 0) d := by
  induction h with
  | nil => intro i hi; simp at hi
  | @cons A As a as ha _ ih =>
    intro i hi
    cases i with
    | zero => exact ⟨ha, rfl⟩
    | succ i => exact ih i (by simpa using hi)

theorem encode_zero (As : List Area) : encode As (As.map fun _ => 0) = 0 := by
  induction As with
  | nil => rfl
  | cons A As ih => simp [encode, ih]

/-! ## Estimate tables -/

theorem allBelow_iff (f : Nat → Bool) (n : Nat) : allBelow f n = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_or_ge i n with h | h
      · exact h2 i h
      · have : i = n := by omega
        exact this ▸ h1
    · intro h
      exact ⟨h n (by omega), fun i hi => h i (by omega)⟩

/-- A table that passed the check. -/
theorem ok_spec {arr : Array Area} {t : Table} (h : t.ok arr = true) :
    let A := arr.getD t.i default
    let B := arr.getD t.j default
    t.vals.getD (A.goal * t.nj + B.goal) 0 = 0 ∧
    ∀ a < (if t.nj = 0 then 1 else A.n), ∀ b < B.n, ∀ d < 4,
      t.vals.getD (a * t.nj + b) 0 ≤ t.vals.getD (A.step a d * t.nj + B.step b d) 0 + 1 := by
  simp only [Table.ok, Bool.and_eq_true, beq_iff_eq, allBelow_iff] at h
  refine ⟨h.1, fun a ha b hb d hd => ?_⟩
  have := h.2 a ha b hb
  simp only [decide_eq_true_eq] at this
  match d, hd with
  | 0, _ => exact this.1.1.1
  | 1, _ => exact this.1.1.2
  | 2, _ => exact this.1.2
  | 3, _ => exact this.2

theorem getD_empty (i : Nat) : (#[] : Array Nat).getD i 0 = 0 := rfl

/-- A table about robots that exist. -/
def Proper (arr : Array Area) (t : Table) : Prop :=
  t.i < arr.size ∧ t.j < arr.size ∧ (t.nj = 0 → t.i = t.j)

theorem getD_toArray_list (l : List Nat) (i : Nat) : l.toArray.getD i 0 = l.getD i 0 := by
  simp [Array.getD_eq_getD_getElem?]

theorem getD_toArray_area (l : List Area) (i : Nat) :
    l.toArray.getD i default = l.getD i default := by
  simp [Array.getD_eq_getD_getElem?]

theorem checked_step {As : List Area} {t : Table} (P : Proper As.toArray t) {as : List Nat}
    (h : Fits As as) {d : Nat} (hd : d < 4) :
    (t.checked As.toArray).value as.toArray
      ≤ (t.checked As.toArray).value (stepAll As as d).toArray + 1 := by
  unfold Table.checked
  split
  case isFalse => simp [Table.value]
  case isTrue ok =>
    obtain ⟨_, step⟩ := ok_spec ok
    have hi : t.i < As.length := by simpa using P.1
    have hj : t.j < As.length := by simpa using P.2.1
    have gi := fits_get h d t.i hi
    have gj := fits_get h d t.j hj
    simp only [Table.value, getD_toArray_list, gi.2, gj.2]
    simp only [getD_toArray_area] at step
    by_cases h0 : t.nj = 0
    · have := step 0 (by simp [h0]) _ gj.1 d hd
      simpa [h0] using this
    · exact step _ (by simpa [h0] using gi.1) _ gj.1 d hd

theorem checked_goal {As : List Area} {t : Table} (P : Proper As.toArray t) :
    (t.checked As.toArray).value (As.map (·.goal)).toArray = 0 := by
  unfold Table.checked
  split
  case isFalse => simp [Table.value]
  case isTrue ok =>
    have g : ∀ i < As.length, (As.map (·.goal)).getD i 0 = (As.getD i default).goal := by
      intro i hi
      simp [List.getD_eq_getElem?_getD, hi]
    have hi : t.i < As.length := by simpa using P.1
    have hj : t.j < As.length := by simpa using P.2.1
    have := (ok_spec ok).1
    simp only [getD_toArray_area] at this
    simp only [Table.value, getD_toArray_list, g _ hi, g _ hj]
    exact this

theorem tables_spec {As : List Area} (hn : ∀ A ∈ As, 0 < A.n) :
    ∀ t ∈ (tables As.toArray).toList,
      ∃ t0, Proper As.toArray t0 ∧ t = t0.checked As.toArray := by
  intro t ht
  simp only [tables, List.mem_append, List.mem_map] at ht
  rcases ht with ⟨task, ⟨⟨i, j⟩, hp, rfl⟩, rfl⟩ | ⟨i, hi, rfl⟩
  · have hij : i < j ∧ j < As.toArray.size := by
      split at hp
      · simp at hp
      · simp only [smallPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
          Prod.mk.injEq] at hp
        obtain ⟨j', hj', i', ⟨hi', _⟩, rfl, rfl⟩ := hp
        exact ⟨hi', hj'⟩
    have hj : j < As.length := by simpa using hij.2
    have pos : (As.toArray.getD j default).n ≠ 0 := by
      have : As.toArray.getD j default = As[j] := by
        simp [Array.getD_eq_getD_getElem?, hj]
      rw [this]
      have := hn _ (List.getElem_mem hj)
      omega
    refine ⟨⟨i, j, (As.toArray.getD j default).n,
      pairDistances (As.toArray.getD i default) (As.toArray.getD j default)
        (befores (As.toArray.getD i default)) (befores (As.toArray.getD j default))⟩,
      ⟨Nat.lt_trans hij.1 hij.2, hij.2, fun h => absurd h pos⟩, ?_⟩
    split <;> rfl
  · have hi' : i < As.toArray.size := List.mem_range.1 (List.mem_filter.1 hi).1
    exact ⟨⟨i, i, 0, distances (As.toArray.getD i default)⟩, ⟨hi', hi', fun _ => rfl⟩, rfl⟩

theorem estimate_le (ts : Array Table) (as : Array Nat) (m : Nat) :
    estimate ts as ≤ m ↔ ∀ t ∈ ts.toList, t.value as ≤ m := by
  have : ∀ (l : List Table) (a : Nat),
      l.foldl (fun m t => max m (t.value as)) a ≤ m ↔ a ≤ m ∧ ∀ t ∈ l, t.value as ≤ m := by
    intro l
    induction l with
    | nil => simp
    | cons t l ih =>
      intro a
      rw [List.foldl_cons, ih, Nat.max_le]
      simp [and_assoc]
  unfold estimate
  rw [← Array.foldl_toList, this]
  simp

/-! ## Any number of robots -/

theorem many_spec {As : List Area} (U : ∀ A ∈ As, Usable A)
    (reach : ∃ w : List (Fin 4), w.foldl (fun s d => jointStep As s d.val) 0
      = encode As (As.map (·.goal))) :
    ∃ L, solveMany As = some L ∧
      Shortest (fun w : List (Fin 4) => w.foldl (fun s d => jointStep As s d.val) 0
        = encode As (As.map (·.goal))) L := by
  have hn : ∀ A ∈ As, 0 < A.n := fun A h => (U A h).pos
  have hc : ∀ A ∈ As, Closed A := fun A h => (U A h).closed
  have goals : Fits As (As.map (·.goal)) := fits_map _ fun A h => (U A h).goal
  have zero : Fits As (As.map fun _ => 0) := fits_map _ hn
  let ts := tables As.toArray
  let est := fun s => estimate ts (decode As s).toArray
  have next : ∀ s d, d < 4 → decode As (jointStep As s d) = stepAll As (decode As s) d :=
    fun s d hd => decode_encode (fits_step (fits_decode hn s) hc hd)
  have G : Graph (total As) (fun s => dirs.map (jointStep As s)) est (expandMany As ts) := by
    refine ⟨?_, ?_, fun _ _ => by simp [dirs], ?_⟩
    · intro s _ c hm
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hm
      exact encode_lt (fits_step (fits_decode hn s) hc ((mem_dirs d).1 hd))
    · intro s _ c hm
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hm
      have hd' := (mem_dirs d).1 hd
      simp only [est, next s d hd', estimate_le]
      intro t ht
      obtain ⟨t0, P, rfl⟩ := tables_spec hn t ht
      refine Nat.le_trans (checked_step P (fits_decode hn s) hd') (Nat.add_le_add_right ?_ 1)
      exact (estimate_le _ _ _).1 (Nat.le_refl _) _ ht
    · intro seen f s q _
      have e : ∀ d, d < 4 → estimate ts (stepAll As (decode As s) d).toArray
          = est (jointStep As s d) := fun d hd => by simp only [est, next s d hd]
      simp only [expandMany, dirs, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
        pushNew, e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega)]
      rfl
  have hstart : 0 < total As := by
    have := encode_lt zero
    omega
  have hgoal : est (encode As (As.map (·.goal))) = 0 := by
    have : est (encode As (As.map (·.goal))) ≤ 0 := by
      simp only [est, decode_encode goals, estimate_le]
      intro t ht
      obtain ⟨t0, P, rfl⟩ := tables_spec hn t ht
      rw [checked_goal P]
      exact Nat.le_refl 0
    omega
  have hr : ∃ k, Path (Edge fun s => dirs.map (jointStep As s)) 0
      (encode As (As.map (·.goal))) k := by
    obtain ⟨w, hw⟩ := reach
    refine ⟨w.length, ?_⟩
    rw [edge_dirs, ← hw]
    exact path_of_word (fun s d => jointStep As s d.val) 0 w
  obtain ⟨L, e, h⟩ := search_spec G hstart hgoal hr (h := est 0) rfl
  refine ⟨L, e, ?_⟩
  rw [edge_dirs] at h
  exact shortest_of_path (fun s d => jointStep As s d.val) h

/-! ## Two robots, backwards -/

theorem mem_before {A : Area} (U : Usable A) {a d x : Nat} (ha : a < A.n) (hd : d < 4) :
    x ∈ before A a d ↔ x < A.n ∧ A.step x d = a := by
  have hd' : d ^^^ 1 < 4 := by
    have : ∀ d : Fin 4, d.val ^^^ 1 < 4 := by decide
    exact this ⟨d, hd⟩
  have inv : (d ^^^ 1) ^^^ 1 = d := by
    rw [Nat.xor_assoc]; simp
  have hc : A.step a (d ^^^ 1) < A.n := U.closed a ha _ hd'
  have mem : x ∈ before A a d ↔ (A.step a d = a ∧ x = a) ∨
      ((A.step a (d ^^^ 1) ≠ a ∧ A.step (A.step a (d ^^^ 1)) d = a) ∧ x = A.step a (d ^^^ 1)) := by
    unfold before
    simp only
    split <;> split <;> simp_all
  rw [mem]
  constructor
  · rintro (⟨h, rfl⟩ | ⟨⟨_, h⟩, rfl⟩)
    · exact ⟨ha, h⟩
    · exact ⟨hc, h⟩
  · rintro ⟨hx, h⟩
    by_cases e : x = a
    · subst e; exact .inl ⟨h, rfl⟩
    · have back := U.reversible x hx d hd (by rw [h]; exact fun e' => e e'.symm)
      rw [h] at back
      refine .inr ⟨⟨by rw [back]; exact e, by rw [back]; exact h⟩, back.symm⟩

theorem size_before (A : Area) (a d : Nat) : (before A a d).size ≤ 2 := by
  unfold before
  simp only
  split <;> split <;> simp

theorem getD_befores (A : Area) {a d : Nat} (ha : a < A.n) (hd : d < 4) :
    (befores A).getD (4 * a + d) #[] = before A a d := by
  have hk : 4 * a + d < 4 * A.n := by omega
  have h1 : (4 * a + d) / 4 = a := by omega
  have h2 : (4 * a + d) % 4 = d := by omega
  unfold befores
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp only [hk, ↓reduceDIte, Option.getD_some, h1, h2]

/-- The joint states `a + n * b`, for `a` in `as` and `b` in `bs`. -/
def pairs (n : Nat) (as bs : Array Nat) : List Nat :=
  as.toList.flatMap fun a => bs.toList.map fun b => a + n * b

theorem length_pairs (n : Nat) (as bs : Array Nat) :
    (pairs n as bs).length = as.size * bs.size := by
  unfold pairs
  rw [← Array.length_toList (xs := as), ← Array.length_toList (xs := bs)]
  induction as.toList with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons,
      Nat.add_mul, Nat.one_mul]
    omega

theorem foldl_congr_mem {α β : Type} (f g : β → α → β) (l : List α)
    (h : ∀ b, ∀ a ∈ l, f b a = g b a) (b : β) : l.foldl f b = l.foldl g b := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons, List.foldl_cons, h b a (by simp)]
    exact ih (fun b x hx => h b x (by simp [hx])) _

theorem pushPairs_eq {n m base : Nat} {da db : Array Nat} {seen : Seen} {as bs : Array Nat}
    (ha : ∀ a ∈ as.toList, a < n) (hb : ∀ b ∈ bs.toList, b < m) (q : Array (Array Nat)) :
    pushPairs n base da db seen as bs q
      = (pairs n as bs).foldl
          (pushNew (fun s => max (da.getD (s % n) 0) (db.getD (s / n % m) 0)) seen base) q := by
  unfold pushPairs pairs
  rw [← Array.foldl_toList]
  have key : ∀ l : List Nat, (∀ a ∈ l, a < n) → ∀ q,
      l.foldl (fun q a => bs.foldl (fun q b =>
          if seen.mem (a + n * b) then q
          else push q (base + max (da.getD a 0) (db.getD b 0)) (a + n * b)) q) q
        = (l.flatMap fun a => bs.toList.map fun b => a + n * b).foldl
            (pushNew (fun s => max (da.getD (s % n) 0) (db.getD (s / n % m) 0)) seen base) q := by
    intro l
    induction l with
    | nil => intro _ q; rfl
    | cons a l ih =>
      intro hl q
      have han : a < n := hl a (by simp)
      rw [List.foldl_cons, List.flatMap_cons, List.foldl_append,
        ih (fun x hx => hl x (by simp [hx]))]
      congr 1
      rw [← Array.foldl_toList, List.foldl_map]
      apply foldl_congr_mem
      intro q b hbm
      have hbm' := hb b hbm
      have h1 : (a + n * b) % n = a := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt han]
      have h2 : (a + n * b) / n % m = b := by
        rw [Nat.add_mul_div_left _ _ (by omega : 0 < n), Nat.div_eq_of_lt han, Nat.zero_add,
          Nat.mod_eq_of_lt hbm']
      simp only [pushNew, h1, h2]
  exact key as.toList ha q

/-- A table of distances back to state `0`, as `solveTwo` gets it. -/
structure Back (A : Area) (vals : Array Nat) : Prop where
  zero : vals.getD 0 0 = 0
  step : ∀ a < A.n, ∀ d < 4, vals.getD (A.step a d) 0 ≤ vals.getD a 0 + 1

theorem back_table {A : Area} (U : Usable A) (arr : Array Area) (i : Nat)
    (h : arr.getD i default = { A with goal := 0 }) : Back A (singleTable arr i).vals := by
  suffices ∀ vals : Array Nat, Back A (Table.checked arr ⟨i, i, 0, vals⟩).vals from this _
  intro vals
  unfold Table.checked
  split
  case isFalse => exact ⟨rfl, fun _ _ _ _ => by simp⟩
  case isTrue ok =>
    have s := ok_spec ok
    simp only [h, Nat.mul_zero, Nat.zero_add, ↓reduceIte] at s
    refine ⟨s.1, fun a ha d hd => ?_⟩
    by_cases e : A.step a d = a
    · simp only [e]; omega
    · have hc : A.step a d < A.n := U.closed a ha d hd
      have hd' : d ^^^ 1 < 4 := by
        have : ∀ d : Fin 4, d.val ^^^ 1 < 4 := by decide
        exact this ⟨d, hd⟩
      have := s.2 0 (by omega) (A.step a d) hc (d ^^^ 1) hd'
      have back := U.reversible a ha d hd e
      change _ ≤ _ at this
      simp only [Area.step] at this back ⊢
      rw [back] at this
      exact this

theorem two_spec {A B : Area} (UA : Usable A) (UB : Usable B) (ta tb : Table)
    (HA : Back A ta.vals) (HB : Back B tb.vals)
    (reach : ∃ w : List (Fin 4), w.foldl (fun s d => jointStep [A, B] s d.val) 0
      = encode [A, B] [A.goal, B.goal]) :
    ∃ L, solveTwo A B ta tb = some L ∧
      Shortest (fun w : List (Fin 4) => w.foldl (fun s d => jointStep [A, B] s d.val) 0
        = encode [A, B] [A.goal, B.goal]) L := by
  have hn : 0 < A.n := UA.pos
  have hm : 0 < B.n := UB.pos
  let n := A.n
  let m := B.n
  let N := total [A, B]
  have hN : N = n * m := by simp [N, total, n, m]
  let est := fun s => max (ta.vals.getD (s % n) 0) (tb.vals.getD (s / n % m) 0)
  let succ := fun s => dirs.flatMap fun d =>
    pairs n (before A (s % n) d) (before B (s / n % m) d)
  -- a joint state and its two positions
  have split : ∀ a b, a < n → b < m →
      (a + n * b) % n = a ∧ (a + n * b) / n % m = b ∧ a + n * b < N := by
    intro a b ha hb
    refine ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha], ?_, ?_⟩
    · rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt ha, Nat.zero_add, Nat.mod_eq_of_lt hb]
    · rw [hN]
      have : n * (b + 1) ≤ n * m := Nat.mul_le_mul_left _ hb
      rw [Nat.mul_add] at this
      omega
  have join : ∀ s < N, s % n + n * (s / n % m) = s := by
    intro s hs
    have : s / n < m := Nat.div_lt_of_lt_mul (hN ▸ hs)
    rw [Nat.mod_eq_of_lt this]
    exact Nat.mod_add_div s n
  have fwd : ∀ s d, jointStep [A, B] s d = A.step (s % n) d + n * B.step (s / n % m) d := by
    intro s d
    simp [jointStep, decode, stepAll, encode, n, m]
  -- the predecessors of `s` are the states that `jointStep` sends to `s`
  have pred : ∀ s < N, ∀ p, p ∈ succ s ↔ p < N ∧ ∃ d < 4, jointStep [A, B] p d = s := by
    intro s hs p
    have ha : s % n < n := Nat.mod_lt _ hn
    have hb : s / n % m < m := Nat.mod_lt _ hm
    simp only [succ, pairs, List.mem_flatMap, List.mem_map, mem_dirs, Array.mem_toList_iff]
    constructor
    · rintro ⟨d, hd, x, hx, y, hy, rfl⟩
      have hx' := (mem_before UA ha hd).1 hx
      have hy' := (mem_before UB hb hd).1 hy
      have sp := split x y hx'.1 hy'.1
      refine ⟨sp.2.2, d, hd, ?_⟩
      rw [fwd, sp.1, sp.2.1, hx'.2, hy'.2]
      exact join s hs
    · rintro ⟨hp, d, hd, e⟩
      have hpa : p % n < n := Nat.mod_lt _ hn
      have hpb : p / n % m < m := Nat.mod_lt _ hm
      have sp := split _ _ (UA.closed _ hpa d hd) (UB.closed _ hpb d hd)
      rw [fwd] at e
      rw [e] at sp
      refine ⟨d, hd, p % n, (mem_before UA ha hd).2 ⟨hpa, sp.1.symm⟩,
        p / n % m, (mem_before UB hb hd).2 ⟨hpb, sp.2.1.symm⟩, join p hp⟩
  have G : Graph N succ est (fun seen f s q =>
      let a := s % n
      let b := s / n % m
      let base := f + 1 - max (ta.vals.getD a 0) (tb.vals.getD b 0)
      let ka := 4 * a
      let kb := 4 * b
      let q := pushPairs n base ta.vals tb.vals seen ((befores A).getD ka #[])
        ((befores B).getD kb #[]) q
      let q := pushPairs n base ta.vals tb.vals seen ((befores A).getD (ka + 1) #[])
        ((befores B).getD (kb + 1) #[]) q
      let q := pushPairs n base ta.vals tb.vals seen ((befores A).getD (ka + 2) #[])
        ((befores B).getD (kb + 2) #[]) q
      pushPairs n base ta.vals tb.vals seen ((befores A).getD (ka + 3) #[])
        ((befores B).getD (kb + 3) #[]) q) := by
    refine ⟨fun s hs c hc => ((pred s hs c).1 hc).1, ?_, ?_, ?_⟩
    · intro s hs p hp
      obtain ⟨hpN, d, hd, e⟩ := (pred s hs p).1 hp
      have hpa : p % n < n := Nat.mod_lt _ hn
      have hpb : p / n % m < m := Nat.mod_lt _ hm
      have sp := split _ _ (UA.closed _ hpa d hd) (UB.closed _ hpb d hd)
      rw [fwd] at e
      rw [e] at sp
      have h1 := HA.step _ hpa d hd
      have h2 := HB.step _ hpb d hd
      rw [← sp.1] at h1
      rw [← sp.2.1] at h2
      simp only [est]
      omega
    · intro s _
      have : ∀ d, (pairs n (before A (s % n) d) (before B (s / n % m) d)).length ≤ 4 := by
        intro d
        rw [length_pairs]
        exact Nat.mul_le_mul (size_before _ _ _) (size_before _ _ _)
      have h0 := this 0
      have h1 := this 1
      have h2 := this 2
      have h3 := this 3
      simp only [succ, dirs, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.length_append]
      omega
    · intro seen f s q _
      have ha : s % n < n := Nat.mod_lt _ hn
      have hb : s / n % m < m := Nat.mod_lt _ hm
      have ga : ∀ d, d < 4 → (befores A).getD (4 * (s % n) + d) #[] = before A (s % n) d :=
        fun d hd => getD_befores A ha hd
      have gb : ∀ d, d < 4 → (befores B).getD (4 * (s / n % m) + d) #[]
          = before B (s / n % m) d := fun d hd => getD_befores B hb hd
      have g0a := ga 0 (by omega)
      have g0b := gb 0 (by omega)
      rw [Nat.add_zero] at g0a g0b
      have push : ∀ d, d < 4 → ∀ base q,
          pushPairs n base ta.vals tb.vals seen (before A (s % n) d) (before B (s / n % m) d) q
            = (pairs n (before A (s % n) d) (before B (s / n % m) d)).foldl
                (pushNew est seen base) q := by
        intro d hd base q
        refine pushPairs_eq (m := m) ?_ ?_ q
        · intro x hx
          exact ((mem_before UA ha hd).1 (Array.mem_toList_iff.1 hx)).1
        · intro x hx
          exact ((mem_before UB hb hd).1 (Array.mem_toList_iff.1 hx)).1
      simp only [g0a, g0b, ga 1 (by omega), ga 2 (by omega), ga 3 (by omega),
        gb 1 (by omega), gb 2 (by omega), gb 3 (by omega),
        push 0 (by omega), push 1 (by omega), push 2 (by omega), push 3 (by omega)]
      simp only [succ, dirs, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.foldl_append]
      rfl
  have goalFits : Fits [A, B] [A.goal, B.goal] := .cons UA.goal (.cons UB.goal .nil)
  let S := encode [A, B] [A.goal, B.goal]
  have hS : S < N := encode_lt goalFits
  have hSa : S % n = A.goal ∧ S / n % m = B.goal := by
    have := decode_encode goalFits
    simp only [decode, List.cons.injEq, and_true] at this
    exact this
  have zero : est 0 = 0 := by
    simp only [est, Nat.zero_mod, Nat.zero_div, HA.zero, HB.zero]
    rfl
  have hstart : max (ta.vals.getD A.goal 0) (tb.vals.getD B.goal 0) = est S := by
    simp only [est, hSa.1, hSa.2]
  have h0 : 0 < N := by omega
  let F := fun x y => ∃ d : Fin 4, y = jointStep [A, B] x d.val
  have stepLt : ∀ x d, d < 4 → jointStep [A, B] x d < N := by
    intro x d hd
    rw [fwd]
    exact (split _ _ (UA.closed _ (Nat.mod_lt _ hn) d hd)
      (UB.closed _ (Nat.mod_lt _ hm) d hd)).2.2
  -- paths backwards are paths forwards, reversed
  have toF : ∀ k, Path (Edge succ) S 0 k → Path F 0 S k := by
    intro k p
    have := (Path.mono (E' := fun x y => F y x) (· < N) (fun x y hx e => by
      obtain ⟨hy, d, hd, e'⟩ := (pred x hx y).1 e
      exact ⟨hy, ⟨d, hd⟩, e'.symm⟩) hS p).1
    exact this.reverse
  have ofF : ∀ k, Path F 0 S k → Path (Edge succ) S 0 k := by
    intro k p
    have := (Path.mono (E' := fun x y => Edge succ y x) (· < N) (fun x y hx e => by
      obtain ⟨d, rfl⟩ := e
      have hy := stepLt x d.val d.isLt
      exact ⟨hy, (pred _ hy x).2 ⟨hx, d.val, d.isLt, rfl⟩⟩) h0 p).1
    exact this.reverse
  have hr : ∃ k, Path (Edge succ) S 0 k := by
    obtain ⟨w, hw⟩ := reach
    refine ⟨w.length, ofF _ ?_⟩
    simp only [S, ← hw]
    exact path_of_word (fun s d => jointStep [A, B] s d.val) 0 w
  obtain ⟨L, e, h⟩ := search_spec G hS zero hr hstart
  refine ⟨L, e, shortest_of_path (fun s d => jointStep [A, B] s d.val) ⟨toF _ h.path, ?_⟩⟩
  intro j p
  exact h.min j (ofF j p)

end Aoc.Y2026.Day10.Proofs

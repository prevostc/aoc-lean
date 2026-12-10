import Aoc.Y2026.Day10.Solution

/-! Moves on a board, and the flood fill that numbers the cells a robot can reach. -/

namespace Aoc.Y2026.Day10.Proofs
open Aoc.Y2026.Day10

/-! ## Moves -/

/-- A cell a robot may be on. -/
def Free (b : Board) (i : Nat) : Prop := i < b.size ∧ b.tile i ≠ '#'

/-- Where a robot on `i` ends after the instructions `w`. -/
def run (b : Board) (i : Nat) (w : List (Fin 4)) : Nat := w.foldl (fun i d => b.move i d.val) i

def Reach (b : Board) (i j : Nat) : Prop := ∃ w, run b i w = j

theorem nbr_lt (b : Board) {i : Nat} (h : i < b.size) (d : Nat) : b.nbr i d < b.size := by
  unfold Board.nbr
  split
  · split <;> omega
  · split <;> omega
  · split <;> omega
  · split
    · rename_i hx
      unfold Board.size at h ⊢
      have hw : 0 < b.w := by omega
      have hq : i / b.w < b.h := Nat.div_lt_of_lt_mul h
      have e := Nat.div_add_mod i b.w
      have : b.w * (i / b.w + 1) ≤ b.w * b.h := Nat.mul_le_mul_left _ hq
      rw [Nat.mul_add] at this
      omega
    · exact h

theorem move_free {b : Board} {i : Nat} (h : Free b i) (d : Nat) : Free b (b.move i d) := by
  unfold Board.move
  simp only
  split
  · exact h
  · rename_i ht
    exact ⟨nbr_lt b h.1 d, ht⟩

theorem nbr_back (b : Board) {i d : Nat} (h : i < b.size) (hd : d < 4) (hne : b.nbr i d ≠ i) :
    b.nbr (b.nbr i d) (d ^^^ 1) = i := by
  have hw : 0 < b.w := by
    rcases Nat.eq_zero_or_pos b.w with h0 | h0
    · simp [Board.size, h0] at h
    · exact h0
  have e := Nat.div_add_mod i b.w
  have hm := Nat.mod_lt i hw
  match d, hd with
  | 0, _ =>
    simp only [Board.nbr] at hne ⊢
    split at hne
    · rename_i hc
      simp only [hc, ↓reduceIte, show (0 ^^^ 1 : Nat) = 1 from rfl]
      have : i - b.w + b.w = i := by omega
      simp [this, h]
    · exact absurd rfl hne
  | 1, _ =>
    simp only [Board.nbr] at hne ⊢
    split at hne
    · rename_i hc
      simp only [hc, ↓reduceIte, show (1 ^^^ 1 : Nat) = 0 from rfl]
      simp
    · exact absurd rfl hne
  | 2, _ =>
    simp only [Board.nbr] at hne ⊢
    split at hne
    · rename_i hc
      simp only [hc, ne_eq, not_false_eq_true, ↓reduceIte, show (2 ^^^ 1 : Nat) = 3 from rfl]
      have hmod : (i - 1) % b.w = i % b.w - 1 := by
        have : i - 1 = (i % b.w - 1) + b.w * (i / b.w) := by omega
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [ite_eq_left (by omega)]
      omega
    · exact absurd rfl hne
  | 3, _ =>
    simp only [Board.nbr] at hne ⊢
    split at hne
    · rename_i hc
      simp only [hc, ↓reduceIte, show (3 ^^^ 1 : Nat) = 2 from rfl]
      have hmod : (i + 1) % b.w = i % b.w + 1 := by
        have : i + 1 = (i % b.w + 1) + b.w * (i / b.w) := by omega
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
      rw [ite_eq_left (by omega)]
      omega
    · exact absurd rfl hne

/-- A move that goes somewhere can be undone. -/
theorem move_back {b : Board} {i d : Nat} (h : Free b i) (hd : d < 4) (hne : b.move i d ≠ i) :
    b.move (b.move i d) (d ^^^ 1) = i := by
  have e : b.move i d = b.nbr i d := by
    unfold Board.move at hne ⊢
    simp only at hne ⊢
    split
    · rename_i ht
      simp [ht] at hne
    · rfl
  rw [e] at hne ⊢
  unfold Board.move
  simp only [nbr_back b h.1 hd hne]
  simp [h.2]

theorem run_append (b : Board) (i : Nat) (v w : List (Fin 4)) :
    run b i (v ++ w) = run b (run b i v) w := by
  simp [run, List.foldl_append]

theorem Reach.refl (b : Board) (i : Nat) : Reach b i i := ⟨[], rfl⟩

theorem Reach.trans {b i j k} : Reach b i j → Reach b j k → Reach b i k := by
  rintro ⟨v, rfl⟩ ⟨w, rfl⟩
  exact ⟨v ++ w, run_append _ _ _ _⟩

theorem Reach.move (b : Board) (i : Nat) (d : Fin 4) : Reach b i (b.move i d.val) := ⟨[d], rfl⟩

theorem Reach.symm {b i j} (h : Free b i) : Reach b i j → Reach b j i := by
  rintro ⟨w, rfl⟩
  induction w generalizing i with
  | nil => exact .refl _ _
  | cons d w ih =>
    have step : run b i (d :: w) = run b (b.move i d.val) w := rfl
    rw [step]
    refine (ih (move_free h _)).trans ?_
    by_cases hm : b.move i d.val = i
    · rw [hm]; exact .refl _ _
    · have hd : d.val ^^^ 1 < 4 := by
        have : ∀ d : Fin 4, d.val ^^^ 1 < 4 := by decide
        exact this d
      have := Reach.move b (b.move i d.val) ⟨d.val ^^^ 1, hd⟩
      rwa [show b.move (b.move i d.val) (d.val ^^^ 1) = i from move_back h d.isLt hm] at this

/-! ## Flood fill -/

/-- `st = (ids, cells)`: `cells` lists reachable cells, `ids` gives each one its index plus one. -/
structure Filled (b : Board) (s : Nat) (st : Array Nat × Array Nat) : Prop where
  size : st.1.size = b.size
  num : ∀ a < st.2.size, st.1.getD (st.2.getD a 0) 0 = a + 1
  back : ∀ j, st.1.getD j 0 ≠ 0 →
    st.1.getD j 0 - 1 < st.2.size ∧ st.2.getD (st.1.getD j 0 - 1) 0 = j
  cells : ∀ a < st.2.size, Reach b s (st.2.getD a 0) ∧ Free b (st.2.getD a 0)
  first : st.2.getD 0 0 = s ∧ 0 < st.2.size

/-- `st'` numbers at least the cells `st` does, the same way. -/
structure Extends (st st' : Array Nat × Array Nat) : Prop where
  ids : ∀ j, st.1.getD j 0 ≠ 0 → st'.1.getD j 0 ≠ 0
  size : st.2.size ≤ st'.2.size
  cells : ∀ a < st.2.size, st'.2.getD a 0 = st.2.getD a 0

theorem Extends.refl (st : Array Nat × Array Nat) : Extends st st :=
  ⟨fun _ h => h, Nat.le_refl _, fun _ _ => rfl⟩

theorem Extends.trans {a b c} (h : Extends a b) (k : Extends b c) : Extends a c :=
  ⟨fun j hj => k.ids j (h.ids j hj), Nat.le_trans h.size k.size, fun i hi => by
    rw [k.cells i (Nat.lt_of_lt_of_le hi h.size), h.cells i hi]⟩

theorem getD_set (a : Array Nat) (i j v : Nat) (h : i < a.size) :
    (a.setIfInBounds i v).getD j 0 = if i = j then v else a.getD j 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  split
  · simp
  · rfl

theorem getD_push (a : Array Nat) (v i : Nat) :
    (a.push v).getD i 0 = if i = a.size then v else a.getD i 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split <;> rfl

theorem visit_spec {b s st j} (I : Filled b s st) (hr : Reach b s j) (hf : Free b j) :
    Filled b s (visit st j) ∧ Extends st (visit st j) ∧ (visit st j).1.getD j 0 ≠ 0 := by
  unfold visit
  split
  case isFalse h => exact ⟨I, .refl _, h⟩
  case isTrue h =>
    have hj : j < st.1.size := by rw [I.size]; exact hf.1
    have ids : ∀ k, (st.1.setIfInBounds j (st.2.size + 1)).getD k 0
        = if j = k then st.2.size + 1 else st.1.getD k 0 := fun k => getD_set _ _ _ _ hj
    have old : ∀ a < st.2.size, (st.2.push j).getD a 0 = st.2.getD a 0 := by
      intro a ha
      rw [getD_push, ite_eq_right (by omega)]
    have new : (st.2.push j).getD st.2.size 0 = j := by rw [getD_push, ite_eq_left rfl]
    have ne : ∀ a < st.2.size, j ≠ st.2.getD a 0 := by
      intro a ha e
      have := I.num a ha
      rw [← e, h] at this
      omega
    refine ⟨?_, ?_, ?_⟩
    · refine
        { size := by simpa using I.size
          num := ?_
          back := ?_
          cells := ?_
          first := ?_ }
      · intro a ha
        simp only [Array.size_push] at ha
        rcases Nat.lt_or_ge a st.2.size with h1 | h1
        · simp only [old a h1, ids, ite_eq_right (ne a h1)]
          exact I.num a h1
        · have : a = st.2.size := by omega
          subst this
          simp only [new, ids, ↓reduceIte]
      · intro k hk
        simp only [ids] at hk ⊢
        by_cases e : j = k
        · simp only [e, ↓reduceIte, Nat.add_sub_cancel, Array.size_push]
          exact ⟨by omega, e ▸ new⟩
        · simp only [ite_eq_right e] at hk ⊢
          have := I.back k hk
          refine ⟨by simp only [Array.size_push]; omega, ?_⟩
          rw [old _ this.1]
          exact this.2
      · intro a ha
        simp only [Array.size_push] at ha
        rcases Nat.lt_or_ge a st.2.size with h1 | h1
        · simp only [old a h1]
          exact I.cells a h1
        · have : a = st.2.size := by omega
          subst this
          simp only [new]
          exact ⟨hr, hf⟩
      · exact ⟨by rw [old 0 I.first.2]; exact I.first.1, by simp⟩
    · refine ⟨fun k hk => ?_, by simp, old⟩
      simp only [ids]
      split
      · omega
      · exact hk
    · simp only [ids, ↓reduceIte]
      omega

/-- Every neighbour of the first `head` cells is numbered. -/
def Done (b : Board) (st : Array Nat × Array Nat) (head : Nat) : Prop :=
  ∀ a < head, ∀ d < 4, st.1.getD (b.move (st.2.getD a 0) d) 0 ≠ 0

theorem nodup_length_le (l m : List Nat) (nd : l.Nodup) (sub : l ⊆ m) : l.length ≤ m.length := by
  induction l generalizing m with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at nd
    have ha : a ∈ m := sub (by simp)
    have : l ⊆ m.erase a := by
      intro x hx
      have : x ≠ a := fun e => nd.1 (e ▸ hx)
      exact (List.mem_erase_of_ne this).2 (sub (List.mem_cons_of_mem _ hx))
    have h := ih (m.erase a) nd.2 this
    rw [List.length_erase_of_mem ha] at h
    have := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

theorem Filled.count {b s st} (I : Filled b s st) : st.2.size ≤ b.size := by
  have nd : ((List.range st.2.size).map fun a => st.2.getD a 0).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_range (n := st.2.size))
    intro x y hx hy hne e
    simp only [List.mem_range] at hx hy
    have h1 := I.num x hx
    have h2 := I.num y hy
    rw [e, h2] at h1
    omega
  have sub : ((List.range st.2.size).map fun a => st.2.getD a 0) ⊆ List.range b.size := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact List.mem_range.2 (I.cells a (List.mem_range.1 ha)).2.1
  have := nodup_length_le _ _ nd sub
  simpa using this

theorem fill_spec (b : Board) (s : Nat) (st : Array Nat × Array Nat) (head : Nat)
    (I : Filled b s st) (hh : head ≤ st.2.size) (D : Done b st head) :
    Filled b s (fill b st head) ∧ Done b (fill b st head) (fill b st head).2.size := by
  induction st, head using fill.induct (b := b) with
  | case1 st head h c ih =>
    rw [fill, ite_eq_left h]
    have hc := I.cells head h.1
    have go : ∀ st', Filled b s st' → ∀ d, d < 4 →
        Filled b s (visit st' (b.move c d)) ∧ Extends st' (visit st' (b.move c d)) ∧
          (visit st' (b.move c d)).1.getD (b.move c d) 0 ≠ 0 :=
      fun st' I' d hd => visit_spec I' (hc.1.trans (.move b c ⟨d, hd⟩)) (move_free hc.2 _)
    obtain ⟨I0, E0, M0⟩ := go st I 0 (by omega)
    obtain ⟨I1, E1, M1⟩ := go _ I0 1 (by omega)
    obtain ⟨I2, E2, M2⟩ := go _ I1 2 (by omega)
    obtain ⟨I3, E3, M3⟩ := go _ I2 3 (by omega)
    have E := E0.trans (E1.trans (E2.trans E3))
    refine ih I3 (by have := E.size; omega) ?_
    intro a ha d hd
    rcases Nat.lt_or_ge a head with h1 | h1
    · rw [E.cells a (by omega)]
      exact E.ids _ (D a h1 d hd)
    · have : a = head := by omega
      subst this
      rw [E.cells a h.1]
      match d, hd with
      | 0, _ => exact (E1.trans (E2.trans E3)).ids _ M0
      | 1, _ => exact (E2.trans E3).ids _ M1
      | 2, _ => exact E3.ids _ M2
      | 3, _ => exact M3
  | case2 st head h =>
    rw [fill, ite_eq_right h]
    have := I.count
    have : head = st.2.size := by omega
    exact ⟨I, this ▸ D⟩

/-! ## The area of a robot -/

/-- Where `a` ends after the instructions `w`, inside an area. -/
def Area.run (A : Area) (a : Nat) (w : List (Fin 4)) : Nat := w.foldl (fun a d => A.step a d.val) a

/-- `A` describes the cells reachable from `s`, `cell a` being the one numbered `a`. -/
structure AreaOf (b : Board) (s : Nat) (A : Area) (cell : Nat → Nat) : Prop where
  pos : 0 < A.n
  start : cell 0 = s
  free : ∀ a < A.n, Free b (cell a)
  inj : ∀ a < A.n, ∀ a' < A.n, cell a = cell a' → a = a'
  step : ∀ a < A.n, ∀ d < 4, A.step a d < A.n ∧ cell (A.step a d) = b.move (cell a) d
  reach : ∀ a < A.n, Reach b s (cell a)
  goal : (∃ a < A.n, b.tile (cell a) = 'S') → A.goal < A.n ∧ b.tile (cell A.goal) = 'S'

theorem area_of {b : Board} {s : Nat} (hs : Free b s) : ∃ cell, AreaOf b s (b.area s) cell := by
  let init : Array Nat × Array Nat := ((Array.replicate b.size 0).setIfInBounds s 1, #[s])
  have hrep : ∀ j, (Array.replicate b.size 0).getD j 0 = 0 := by
    intro j
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
    split <;> rfl
  have ids : ∀ j, init.1.getD j 0 = if s = j then 1 else 0 := by
    intro j
    simp only [init]
    rw [getD_set _ _ _ _ (by simpa using hs.1), hrep]
  have I : Filled b s init := by
    refine
      { size := by simp [init]
        num := ?_
        back := ?_
        cells := ?_
        first := ⟨by simp [init], by simp [init]⟩ }
    · intro a ha
      have : a = 0 := by simpa [init] using ha
      subst this
      rw [ids]
      simp [init]
    · intro j hj
      rw [ids] at hj ⊢
      split at hj
      · rename_i e
        simp [e, init]
      · exact absurd rfl hj
    · intro a ha
      have : a = 0 := by simpa [init] using ha
      subst this
      simpa [init] using ⟨Reach.refl b s, hs⟩
  obtain ⟨F, D⟩ := fill_spec b s init 0 I (Nat.zero_le _) (fun a ha => absurd ha (by omega))
  refine ⟨fun a => (fill b init 0).2.getD a 0, ?_⟩
  have hn : (b.area s).n = (fill b init 0).2.size := rfl
  have step : ∀ a < (fill b init 0).2.size, ∀ d < 4,
      (b.area s).step a d
        = (fill b init 0).1.getD (b.move ((fill b init 0).2.getD a 0) d) 0 - 1 := by
    intro a ha d hd
    have hk : 4 * a + d < 4 * (fill b init 0).2.size := by omega
    have h1 : (4 * a + d) / 4 = a := by omega
    have h2 : (4 * a + d) % 4 = d := by omega
    show (Array.ofFn (n := 4 * (fill b init 0).2.size) fun k =>
      (fill b init 0).1.getD (b.move ((fill b init 0).2.getD (k.val / 4) 0) (k.val % 4)) 0 - 1).getD
        (4 * a + d) 0 = _
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
    simp only [hk, ↓reduceDIte, Option.getD_some, h1, h2]
  refine
    { pos := F.first.2
      start := F.first.1
      free := fun a ha => (F.cells a ha).2
      inj := ?_
      step := ?_
      reach := fun a ha => (F.cells a ha).1
      goal := ?_ }
  · intro a ha a' ha' e
    have h1 := F.num a ha
    have h2 := F.num a' ha'
    rw [e, h2] at h1
    omega
  · intro a ha d hd
    have := F.back _ (D a ha d hd)
    rw [step a ha d hd]
    exact this
  · rintro ⟨a, ha, ht⟩
    have e : ∀ i (h : i < (fill b init 0).2.size),
        (fill b init 0).2.getD i 0 = (fill b init 0).2[i] := by
      intro i h
      simp [Array.getD_eq_getD_getElem?, h]
    have ex : ∃ x ∈ (fill b init 0).2, (decide (b.tile x = 'S')) = true := by
      refine ⟨(fill b init 0).2[a]'ha, Array.getElem_mem _, ?_⟩
      simpa [← e a ha] using ht
    have hlt := Array.findIdx_lt_size_of_exists ex
    refine ⟨hlt, ?_⟩
    have := Array.findIdx_getElem (w := hlt)
    show b.tile ((fill b init 0).2.getD ((fill b init 0).2.findIdx fun x => decide (b.tile x = 'S'))
      0) = 'S'
    rw [e _ hlt]
    simpa using this

/-- Walking in the area is walking on the board. -/
theorem AreaOf.walk {b s A cell} (H : AreaOf b s A cell) {a : Nat} (ha : a < A.n)
    (w : List (Fin 4)) :
    Proofs.Area.run A a w < A.n ∧
      Proofs.run b (cell a) w = cell (Proofs.Area.run A a w) := by
  induction w generalizing a with
  | nil => exact ⟨ha, rfl⟩
  | cons d w ih =>
    have st := H.step a ha d.val d.isLt
    have := ih st.1
    refine ⟨this.1, ?_⟩
    show Proofs.run b (b.move (cell a) d.val) w = _
    rw [← st.2]
    exact this.2

/-- Moves can be undone inside an area too. -/
def Reversible (A : Area) : Prop :=
  ∀ a < A.n, ∀ d < 4, A.step a d ≠ a → A.step (A.step a d) (d ^^^ 1) = a

def Closed (A : Area) : Prop := ∀ a < A.n, ∀ d < 4, A.step a d < A.n

theorem AreaOf.closed {b s A cell} (H : AreaOf b s A cell) : Closed A :=
  fun a ha d hd => (H.step a ha d hd).1

theorem AreaOf.reversible {b s A cell} (H : AreaOf b s A cell) : Reversible A := by
  intro a ha d hd hne
  have st := H.step a ha d hd
  have hd' : d ^^^ 1 < 4 := by
    have : ∀ d : Fin 4, d.val ^^^ 1 < 4 := by decide
    exact this ⟨d, hd⟩
  have st' := H.step _ st.1 _ hd'
  apply H.inj _ st'.1 _ ha
  rw [st'.2, st.2]
  apply move_back (H.free a ha) hd
  intro e
  exact hne (H.inj _ st.1 _ ha (by rw [st.2, e]))

end Aoc.Y2026.Day10.Proofs

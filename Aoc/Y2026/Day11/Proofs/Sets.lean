import Aoc.Y2026.Day11.Solution

/-! Sets given by their boundaries, binary search, and counting. Nothing here knows about the
puzzle: only lists of naturals. -/

namespace Aoc.Y2026.Day11.Proofs
open Aoc.Y2026.Day11

/-! ## Membership -/

/-- `v` belongs to the set with boundaries `c`: an odd number of them are `≤ v`. -/
def mem (c : List Nat) (v : Nat) : Bool := c.countP (fun x => decide (x ≤ v)) % 2 == 1

/-- Boundaries in increasing order, one opening and one closing per interval. -/
structure Good (c : List Nat) : Prop where
  sorted : c.Pairwise (· < ·)
  even : c.length % 2 = 0

/-- The boundaries of `low` below `t`, then those of `high` above `t`. -/
def splice (low high : List Nat) (t : Nat) : List Nat :=
  low.filter (fun x => decide (x < t)) ++
  (if low.countP (fun x => decide (x < t)) % 2 = high.countP (fun x => decide (x ≤ t)) % 2
    then [] else [t]) ++
  high.filter (fun x => decide (t < x))

theorem countP_split (l : List Nat) (t v : Nat) (h : t ≤ v) :
    (l.filter (fun x => decide (t < x))).countP (fun x => decide (x ≤ v))
      + l.countP (fun x => decide (x ≤ t)) = l.countP (fun x => decide (x ≤ v)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.filter_cons, List.countP_cons, decide_eq_true_eq]
    by_cases h1 : t < a
    · have h2 : ¬ a ≤ t := by omega
      simp only [h1, h2, ↓reduceIte, List.countP_cons, decide_eq_true_eq]
      omega
    · have h2 : a ≤ t := by omega
      have h3 : a ≤ v := by omega
      simp only [h1, h2, h3, ↓reduceIte]
      omega

theorem mem_splice (low high : List Nat) (t v : Nat) :
    mem (splice low high t) v = if v < t then mem low v else mem high v := by
  unfold mem splice
  rw [List.countP_append, List.countP_append]
  by_cases hv : v < t
  · rw [ite_eq_left hv]
    have h1 : (low.filter (fun x => decide (x < t))).countP (fun x => decide (x ≤ v))
        = low.countP (fun x => decide (x ≤ v)) := by
      rw [List.countP_filter]
      apply List.countP_congr
      intro x _
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      omega
    have h2 : (high.filter (fun x => decide (t < x))).countP (fun x => decide (x ≤ v)) = 0 := by
      rw [List.countP_eq_zero]
      intro x hx
      simp only [List.mem_filter, decide_eq_true_eq] at hx ⊢
      omega
    have h3 : ∀ b : Prop, [Decidable b] →
        (if b then [] else [t]).countP (fun x => decide (x ≤ v)) = 0 := by
      intro b _
      have : ¬ t ≤ v := by omega
      split <;> simp [this]
    rw [h1, h2, h3]
    simp
  · rw [ite_eq_right hv]
    have hv : t ≤ v := by omega
    have h1 : (low.filter (fun x => decide (x < t))).countP (fun x => decide (x ≤ v))
        = low.countP (fun x => decide (x < t)) := by
      rw [List.countP_filter]
      apply List.countP_congr
      intro x _
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      omega
    have h2 := countP_split high t v hv
    rw [h1]
    generalize low.countP (fun x => decide (x < t)) = a at *
    generalize hb : high.countP (fun x => decide (x ≤ t)) = b at *
    generalize (high.filter (fun x => decide (t < x))).countP (fun x => decide (x ≤ v)) = d at *
    rw [← h2]
    split
    · simp only [List.countP_nil, Nat.add_zero]
      congr 1
      omega
    · simp only [List.countP_cons, List.countP_nil, hv, decide_true, ↓reduceIte, Nat.zero_add]
      congr 1
      omega

theorem mem_of_all_le (c : List Nat) (v : Nat) (h : ∀ x ∈ c, x ≤ v) :
    mem c v = (c.length % 2 == 1) := by
  unfold mem
  rw [List.countP_eq_length.2 (fun x hx => by simpa using h x hx)]

theorem le_sum_of_mem (l : List Nat) (x : Nat) (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have := ih h
      simp only [List.sum_cons]
      omega

/-- A boundary of the splice is one of the two lists', or the cut, which then lies between two
of their boundaries. So a splice stays within the bounds of what it is made of. -/
theorem splice_bounds (low high : List Nat) (t a b : Nat)
    (hl : Good low) (hh : Good high)
    (bl : ∀ x ∈ low, a ≤ x ∧ x ≤ b) (bh : ∀ x ∈ high, a ≤ x ∧ x ≤ b) :
    ∀ x ∈ splice low high t, a ≤ x ∧ x ≤ b := by
  intro x hx
  simp only [splice, List.mem_append, List.mem_filter] at hx
  rcases hx with (⟨hx, _⟩ | hx) | ⟨hx, _⟩
  · exact bl x hx
  · split at hx
    · simp at hx
    · rename_i ne
      have : x = t := by simpa using hx
      subst this
      constructor
      · -- otherwise nothing is below the cut, on either side
        refine Nat.le_of_not_lt fun lt => ne ?_
        rw [List.countP_eq_zero.2, List.countP_eq_zero.2]
        · intro y hy
          have := (bh y hy).1
          simp only [decide_eq_true_eq]
          omega
        · intro y hy
          have := (bl y hy).1
          simp only [decide_eq_true_eq]
          omega
      · -- otherwise everything is below the cut, and both lengths are even
        refine Nat.le_of_not_lt fun lt => ne ?_
        rw [List.countP_eq_length.2, List.countP_eq_length.2, hl.even, hh.even]
        · intro y hy
          have := (bh y hy).2
          simp only [decide_eq_true_eq]
          omega
        · intro y hy
          have := (bl y hy).2
          simp only [decide_eq_true_eq]
          omega
  · exact bh x hx

theorem splice_good (low high : List Nat) (t : Nat) (hl : Good low) (hh : Good high) :
    Good (splice low high t) := by
  constructor
  · unfold splice
    have mid : ∀ x ∈ (if low.countP (fun x => decide (x < t)) % 2
        = high.countP (fun x => decide (x ≤ t)) % 2 then [] else [t]), x = t := by
      intro x hx
      split at hx <;> simp at hx
      exact hx
    rw [List.pairwise_append, List.pairwise_append]
    refine ⟨⟨hl.sorted.filter _, ?_, ?_⟩, hh.sorted.filter _, ?_⟩
    · split <;> simp
    · intro x hx y hy
      rw [mid y hy]
      simpa using (List.mem_filter.1 hx).2
    · intro x hx y hy
      have hy' : t < y := by simpa using (List.mem_filter.1 hy).2
      rcases List.mem_append.1 hx with hx | hx
      · have : x < t := by simpa using (List.mem_filter.1 hx).2
        omega
      · rw [mid x hx]
        exact hy'
  · -- far to the right, membership is the parity of the length, and it is that of `high`
    let v := (splice low high t).sum + high.sum + t
    have far := mem_splice low high t v
    have h1 : mem (splice low high t) v = ((splice low high t).length % 2 == 1) :=
      mem_of_all_le _ _ fun x hx => by
        have := le_sum_of_mem _ x hx
        omega
    have h2 : mem high v = (high.length % 2 == 1) :=
      mem_of_all_le _ _ fun x hx => by
        have := le_sum_of_mem _ x hx
        omega
    have nv : ¬ v < t := by omega
    rw [h1, ite_eq_right nv, h2, hh.even] at far
    have : (splice low high t).length % 2 ≠ 1 := by simpa using far
    omega

/-! ## Binary search and copying -/

/-- `p` is true then false on `[0, n)`. -/
def Monotone (p : Nat → Bool) (n : Nat) : Prop := ∀ i j, i ≤ j → j < n → p j = true → p i = true

theorem search_spec (p : Nat → Bool) (n lo hi : Nat) (mono : Monotone p n)
    (hle : lo ≤ hi) (hn : hi ≤ n)
    (before : ∀ i < lo, p i = true) (after : ∀ i, hi ≤ i → i < n → p i = false) :
    search p lo hi ≤ n ∧ (∀ i < search p lo hi, p i = true) ∧
      (∀ i, search p lo hi ≤ i → i < n → p i = false) := by
  induction lo, hi using search.induct (p := p) with
  | case1 lo hi h mid hp ih =>
    have hm : mid = (lo + hi) / 2 := rfl
    rw [search]
    simp only [h, ↓reduceDIte, ← hm, hp, ↓reduceIte]
    refine ih (by omega) hn (fun i hi' => ?_) after
    exact mono i mid (by omega) (by omega) hp
  | case2 lo hi h mid hp ih =>
    have hm : mid = (lo + hi) / 2 := rfl
    rw [search]
    simp only [h, ↓reduceDIte, ← hm, hp, Bool.false_eq_true, ↓reduceIte]
    refine ih (by omega) (by omega) before (fun i hi' hin => ?_)
    cases hpi : p i with
    | false => rfl
    | true => exact absurd (mono mid i hi' hin hpi) hp
  | case3 lo hi h =>
    rw [search]
    simp only [h, ↓reduceDIte]
    exact ⟨by omega, before, fun i hi' hin => after i (by omega) hin⟩

/-- The search finds how many of `g 0`, …, `g (n - 1)` satisfy `p`, and they come first. -/
theorem search_filter (p : Nat → Bool) (n : Nat) (mono : Monotone p n) :
    let r := search p 0 n
    r ≤ n ∧ (List.range' 0 r).filter p = List.range' 0 r ∧
      (List.range' r (n - r)).filter p = [] := by
  intro r
  obtain ⟨le, yes, no⟩ := search_spec p n 0 n mono (by omega) (by omega)
    (fun i h => by omega) (fun i h h' => by omega)
  refine ⟨le, ?_, ?_⟩
  · rw [List.filter_eq_self]
    intro i hi
    rw [List.mem_range'_1] at hi
    exact yes i (by omega)
  · rw [List.filter_eq_nil_iff]
    intro i hi
    rw [List.mem_range'_1] at hi
    have : p i = false := no i hi.1 (by omega)
    simp [this]

theorem range'_cut (r n : Nat) (h : r ≤ n) :
    List.range' 0 n = List.range' 0 r ++ List.range' r (n - r) := by
  have := List.range'_append_1 (s := 0) (m := r) (n := n - r)
  rw [Nat.zero_add] at this
  rw [this]
  congr 1
  omega

theorem pushFromTo_toList (g : Nat → Nat) (i j : Nat) (out : Array Nat) :
    (pushFromTo g i j out).toList = out.toList ++ (List.range' i (j - i)).map g := by
  induction i, out using pushFromTo.induct (g := g) (j := j) with
  | case1 i out h ih =>
    rw [pushFromTo]
    simp only [h, ↓reduceDIte]
    rw [ih, show j - i = (j - (i + 1)) + 1 by omega, List.range'_succ]
    simp
  | case2 i out h =>
    rw [pushFromTo]
    simp only [h, ↓reduceDIte]
    rw [show j - i = 0 by omega]
    simp

theorem pairwise_map_range' (g : Nat → Nat) (n : Nat)
    (h : ((List.range' 0 n).map g).Pairwise (· < ·)) :
    ∀ i j, i < j → j < n → g i < g j := by
  intro i j hij hj
  have := List.pairwise_iff_getElem.1 h i j (by simp; omega) (by simp; omega) hij
  simpa using this

theorem glue_toList (low high : Nat → Nat) (n t : Nat)
    (sl : ((List.range' 0 n).map low).Pairwise (· < ·))
    (sh : ((List.range' 0 n).map high).Pairwise (· < ·)) :
    (glue low high n t).toList
      = splice ((List.range' 0 n).map low) ((List.range' 0 n).map high) t := by
  have ml : Monotone (fun i => decide (low i < t)) n := by
    intro i j hij hj h
    simp only [decide_eq_true_eq] at h ⊢
    rcases Nat.lt_or_eq_of_le hij with lt | rfl
    · have := pairwise_map_range' low n sl i j lt hj
      omega
    · exact h
  have mh : Monotone (fun i => decide (high i ≤ t)) n := by
    intro i j hij hj h
    simp only [decide_eq_true_eq] at h ⊢
    rcases Nat.lt_or_eq_of_le hij with lt | rfl
    · have := pairwise_map_range' high n sh i j lt hj
      omega
    · exact h
  obtain ⟨il, iyes, ino⟩ := search_filter _ n ml
  obtain ⟨jl, jyes, jno⟩ := search_filter _ n mh
  unfold glue splice
  generalize hi : search (fun i => decide (low i < t)) 0 n = i at *
  generalize hj : search (fun j => decide (high j ≤ t)) 0 n = j at *
  -- the three facts about the two lists
  have low_below : ((List.range' 0 n).map low).filter (fun x => decide (x < t))
      = (List.range' 0 i).map low := by
    rw [List.filter_map, range'_cut i n il, List.filter_append]
    simp only [Function.comp_def]
    rw [iyes, ino, List.append_nil]
  have low_count : ((List.range' 0 n).map low).countP (fun x => decide (x < t)) = i := by
    rw [List.countP_eq_length_filter, low_below]
    simp
  have high_count : ((List.range' 0 n).map high).countP (fun x => decide (x ≤ t)) = j := by
    rw [List.countP_eq_length_filter, List.filter_map, range'_cut j n jl, List.filter_append]
    simp only [Function.comp_def]
    rw [jyes, jno, List.append_nil]
    simp
  have high_above : ((List.range' 0 n).map high).filter (fun x => decide (t < x))
      = (List.range' j (n - j)).map high := by
    have flip : (fun k => decide (t < high k)) = fun k => !decide (high k ≤ t) := by
      funext k
      by_cases h : high k ≤ t
      · have : ¬ t < high k := by omega
        simp [h, this]
      · have : t < high k := by omega
        simp [h, this]
    rw [List.filter_map, range'_cut j n jl, List.filter_append]
    simp only [Function.comp_def]
    rw [flip]
    have a : (List.range' 0 j).filter (fun k => !decide (high k ≤ t)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro k hk
      have := (List.filter_eq_self.1 jyes) k hk
      simp only [this, Bool.not_true, Bool.false_eq_true, not_false_eq_true]
    have b : (List.range' j (n - j)).filter (fun k => !decide (high k ≤ t))
        = List.range' j (n - j) := by
      rw [List.filter_eq_self]
      intro k hk
      have := (List.filter_eq_nil_iff.1 jno) k hk
      simpa using this
    rw [a, b, List.nil_append]
  rw [low_below, low_count, high_count, high_above, pushFromTo_toList]
  by_cases e : i % 2 = j % 2
  · simp [e, pushFromTo_toList]
  · simp [e, pushFromTo_toList]

/-! ## Measuring -/

/-- The number of elements below `x` of the set with boundaries `c`. -/
def belowL : List Nat → Nat → Nat
  | a :: b :: r, x => (min b x - a) + belowL r x
  | _, _ => 0

/-- The total length of the first `i` intervals. -/
def total : List Nat → Nat → Nat
  | a :: b :: r, i + 1 => (b - a) + total r i
  | _, _ => 0

theorem countP_interval (a b x : Nat) :
    (List.range x).countP (fun v => decide (a ≤ v) && decide (v < b)) = min b x - a := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [List.range_succ, List.countP_append, ih]
    simp only [List.countP_cons, List.countP_nil, Bool.and_eq_true, decide_eq_true_eq]
    split <;> omega

theorem countP_or (l : List Nat) (p q : Nat → Bool) (h : ∀ v, p v = true → q v = false) :
    l.countP (fun v => p v || q v) = l.countP p + l.countP q := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons, ih]
    cases hp : p a with
    | false => cases q a <;> simp <;> omega
    | true => simp [h a hp]; omega

theorem Good.tail {a b : Nat} {r : List Nat} (h : Good (a :: b :: r)) :
    a < b ∧ (∀ x ∈ r, b < x) ∧ Good r := by
  have s := h.sorted
  rw [List.pairwise_cons, List.pairwise_cons] at s
  refine ⟨s.1 b (by simp), s.2.1, s.2.2, ?_⟩
  have := h.even
  simp only [List.length_cons] at this
  omega

theorem countP_none (r : List Nat) (v : Nat) (h : ∀ x ∈ r, v < x) :
    r.countP (fun x => decide (x ≤ v)) = 0 := by
  rw [List.countP_eq_zero]
  intro x hx
  have := h x hx
  simp only [decide_eq_true_eq]
  omega

theorem mem_cons_cons (a b v : Nat) (r : List Nat) (h : Good (a :: b :: r)) :
    mem (a :: b :: r) v = ((decide (a ≤ v) && decide (v < b)) || mem r v) := by
  obtain ⟨ab, br, _⟩ := h.tail
  unfold mem
  simp only [List.countP_cons, decide_eq_true_eq]
  by_cases h1 : v < b
  · have h2 : ¬ b ≤ v := by omega
    rw [countP_none r v (fun x hx => by have := br x hx; omega)]
    by_cases h3 : a ≤ v <;> simp [h1, h2, h3]
  · have h2 : b ≤ v := by omega
    have h3 : a ≤ v := by omega
    simp only [h1, h2, h3, ↓reduceIte, decide_false, Bool.and_false, Bool.false_or]
    congr 1
    omega

theorem countP_mem_range : ∀ (c : List Nat), Good c → ∀ x,
    (List.range x).countP (mem c) = belowL c x
  | [], _, x => by
    rw [List.countP_eq_zero.2] <;> simp [belowL, mem]
  | [a], h, _ => by have := h.even; simp at this
  | a :: b :: r, h, x => by
    obtain ⟨ab, br, good⟩ := h.tail
    have e : mem (a :: b :: r) = fun v => (decide (a ≤ v) && decide (v < b)) || mem r v := by
      funext v
      exact mem_cons_cons a b v r h
    rw [e, countP_or, countP_interval, countP_mem_range r good x]
    · rfl
    · intro v hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      unfold mem
      rw [countP_none r v (fun y hy => by have := br y hy; omega)]
      rfl

theorem countP_mem_interval (c : List Nat) (h : Good c) (lo hi : Nat) (le : lo ≤ hi) :
    (List.range' lo (hi - lo)).countP (mem c) = belowL c hi - belowL c lo := by
  rw [← countP_mem_range c h hi, ← countP_mem_range c h lo]
  have : List.range hi = List.range lo ++ List.range' lo (hi - lo) := by
    rw [List.range_eq_range', List.range_eq_range']
    exact range'_cut lo hi le
  rw [this, List.countP_append]
  omega

theorem belowL_zero (c : List Nat) (x : Nat) (h : Good c) (lt : ∀ y ∈ c, x < y) :
    belowL c x = 0 := by
  rw [← countP_mem_range c h x, List.countP_eq_zero]
  intro v hv
  rw [List.mem_range] at hv
  unfold mem
  rw [countP_none c v (fun y hy => by have := lt y hy; omega)]
  simp

/-- `belowL` read off the number `j` of boundaries `≤ x`: the whole intervals before, plus the
part of the current one if `x` is inside. -/
theorem belowL_eq : ∀ (c : List Nat), Good c → ∀ x,
    let j := c.countP (fun y => decide (y ≤ x))
    belowL c x = if j % 2 = 1 then total c (j / 2) + (x - c[j - 1]!) else total c (j / 2)
  | [], _, x => by simp [belowL, total]
  | [a], h, _ => by have := h.even; simp at this
  | a :: b :: r, h, x => by
    intro j
    obtain ⟨ab, br, good⟩ := h.tail
    by_cases h1 : x < b
    · have h2 : ¬ b ≤ x := by omega
      have z : belowL r x = 0 :=
        belowL_zero r x good (fun y hy => by have := br y hy; omega)
      have n : r.countP (fun y => decide (y ≤ x)) = 0 :=
        countP_none r x (fun y hy => by have := br y hy; omega)
      by_cases h3 : a ≤ x
      · have : j = 1 := by simp [j, n, h2, h3]
        rw [this]
        simp [belowL, total, z]
        omega
      · have : j = 0 := by simp [j, n, h2, h3]
        rw [this]
        simp [belowL, total, z]
        omega
    · have h2 : b ≤ x := by omega
      have h3 : a ≤ x := by omega
      have ih := belowL_eq r good x
      simp only at ih
      have e : j = r.countP (fun y => decide (y ≤ x)) + 2 := by
        simp [j, h2, h3]
      generalize hk : r.countP (fun y => decide (y ≤ x)) = k at ih e
      rw [e, show (k + 2) % 2 = k % 2 by omega, show (k + 2) / 2 = k / 2 + 1 by omega]
      simp only [belowL, total]
      rw [ih, show min b x = b by omega]
      split
      · rename_i odd
        rw [show k + 2 - 1 = (k - 1) + 1 + 1 by omega]
        simp only [List.getElem!_cons_succ]
        omega
      · rfl

theorem prefixSums_get (s : Array Nat) (i acc : Nat) (sums : Array Nat) :
    (∀ k < sums.size, (prefixSums s i acc sums)[k]! = sums[k]!) ∧
    (∀ k, 2 * k ≤ s.size - 2 * i →
      (prefixSums s i acc sums)[sums.size + k]! = acc + total (s.toList.drop (2 * i)) k) := by
  induction i, acc, sums using prefixSums.induct (s := s) with
  | case1 i acc sums h ih =>
    have e : prefixSums s i acc sums
        = prefixSums s (i + 1) (acc + (s[2 * i + 1] - s[2 * i]'(by omega))) (sums.push acc) := by
      rw [prefixSums]
      simp only [h, ↓reduceDIte]
    have d : s.toList.drop (2 * i)
        = s[2 * i]'(by omega) :: s[2 * i + 1] :: s.toList.drop (2 * (i + 1)) := by
      rw [List.drop_eq_getElem_cons (by simp; omega),
        List.drop_eq_getElem_cons (i := 2 * i + 1) (by simpa using h)]
      simp [Nat.mul_add]
    obtain ⟨old, new⟩ := ih
    rw [e]
    constructor
    · intro k hk
      rw [old k (by simp; omega)]
      simp [getElem!_pos, hk, Array.getElem_push_lt, Nat.lt_succ_of_lt hk]
    · intro k hk
      cases k with
      | zero =>
        have := old sums.size (by simp)
        have z : ∀ l, total l 0 = 0 := fun l => by
          rcases l with _ | ⟨_, _ | _⟩ <;> rfl
        simp only [Nat.add_zero, this, z]
        simp
      | succ k =>
        have := new k (by omega)
        rw [Array.size_push] at this
        rw [show sums.size + (k + 1) = sums.size + 1 + k by omega, this, d]
        simp only [total]
        omega
  | case2 i acc sums h =>
    have e : prefixSums s i acc sums = sums.push acc := by
      rw [prefixSums]
      simp only [h, ↓reduceDIte]
    rw [e]
    constructor
    · intro k hk
      simp [getElem!_pos, hk, Array.getElem_push_lt, Nat.lt_succ_of_lt hk]
    · intro k hk
      have : k = 0 := by omega
      subst this
      have z : ∀ l, total l 0 = 0 := fun l => by
        rcases l with _ | ⟨_, _ | _⟩ <;> rfl
      simp [z]

/-- The array version of `belowL`. -/
theorem below_eq (s sums0 : Array Nat) (empty : sums0.size = 0) (good : Good s.toList) (x : Nat) :
    below s (prefixSums s 0 0 sums0) x = belowL s.toList x := by
  have mono : Monotone (fun i => decide (s[i]! ≤ x)) s.size := by
    intro i j hij hj h
    simp only [decide_eq_true_eq] at h ⊢
    rcases Nat.lt_or_eq_of_le hij with lt | rfl
    · have := List.pairwise_iff_getElem.1 good.sorted i j (by simp; omega) (by simpa using hj) lt
      rw [getElem!_pos s i (by omega)]
      rw [getElem!_pos s j hj] at h
      simp only [Array.getElem_toList] at this
      omega
    · exact h
  have asList : (List.range' 0 s.size).map (fun i => s[i]!) = s.toList := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      have : i < s.size := by simpa using h2
      simp [this]
  have found : search (fun i => decide (s[i]! ≤ x)) 0 s.size
      = s.toList.countP (fun y => decide (y ≤ x)) := by
    obtain ⟨le, yes, no⟩ := search_filter _ s.size mono
    generalize search (fun i => decide (s[i]! ≤ x)) 0 s.size = r at *
    conv => rhs; rw [← asList]
    rw [List.countP_map, List.countP_eq_length_filter, range'_cut r s.size le, List.filter_append]
    simp only [Function.comp_def]
    rw [yes, no]
    simp
  have sums : ∀ k, 2 * k ≤ s.size → (prefixSums s 0 0 sums0)[k]! = total s.toList k := by
    intro k hk
    have := (prefixSums_get s 0 0 sums0).2 k (by omega)
    simpa [empty] using this
  have bound : s.toList.countP (fun y => decide (y ≤ x)) ≤ s.size := by
    simpa using List.countP_le_length (l := s.toList) (p := fun y => decide (y ≤ x))
  have main := belowL_eq s.toList good x
  simp only at main
  unfold below
  rw [found, main]
  simp only [beq_iff_eq]
  rw [sums _ (by omega)]
  split
  · simp [Array.getElem!_eq_getD]
  · rfl

end Aoc.Y2026.Day11.Proofs

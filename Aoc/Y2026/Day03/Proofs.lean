import Aoc.Y2026.Day03.Solution

/-! The proofs behind `Spec.lean`. Nothing to read here unless you are curious: the
statements worth reading are in that file; the two last theorems below are their unfolded
form.

Four steps:

* Geometry. Four different positions with equal sides and equal diagonals, going around, are
  a square given by a corner `p` and a side `v = (a, b)` from it, one way round or the other
  (`square_of_dist`). A square has four such descriptions (one per corner), and exactly one of
  them has `a > 0` and `b ≥ 0`: the *canonical* one (`canon_exists`, `canon_inj`). The
  grid-aligned squares are those with `b = 0`.
* Counting. The ways to go around the corners of the canonical `(p, v)` are its 8 rotations
  and reflections (`cyc8`): so the ways to go around squares of trees are `8` times as many as
  the canonical squares of trees (`count_squares`).
* The input. Its bytes are its chars, byte `y * (w + 1) + x` is cell `(x, y)` (`tree_iff`),
  and `tabs` holds, for each row and column, the trees of the row from that column on
  (`from_eq`).
* The loops. They count the tuples of a list `cands`, built by `flatMap` in the order of the
  loops, that pass `good` (`count_eq`). Those tuples, as `(p, v)`, are exactly the canonical
  squares of trees (`mem_canonList`) with `b ≤ bmax x y`: no restriction in part 2, `b = 0` in
  part 1. -/

namespace Aoc.Y2026.Day03.Proofs
open Aoc.Y2026.Day03

/-! ### The definitions of `Spec.lean`, again

`Spec.lean` imports this file, so they can't come from there. `from_proofs`, at the bottom,
turns the theorems about these into theorems about those of `Spec.lean`: it would fail to
build if the two disagreed. -/

abbrev Pos := Int × Int

def trees (grid : List (List Char)) : List Pos :=
  grid.zipIdx.flatMap fun (row, y) =>
    row.zipIdx.flatMap fun (c, x) => if c = '#' then [(↑x, ↑y)] else []

def dist2 (p q : Pos) : Int := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

def isSquare (p q r s : Pos) : Prop :=
  [p, q, r, s].Nodup ∧
    dist2 p q = dist2 q r ∧ dist2 q r = dist2 r s ∧ dist2 r s = dist2 s p ∧ dist2 p r = dist2 q s

instance : Decidable (isSquare p q r s) := by unfold isSquare; infer_instance

def picks (l : List Pos) : List (Pos × Pos × Pos × Pos) :=
  l.flatMap fun a => l.flatMap fun b => l.flatMap fun c => l.map fun d => (a, b, c, d)

/-! ### Geometry

A square as a corner `p` and a side `v` from it. -/

local instance : Add Pos := ⟨fun p q => (p.1 + q.1, p.2 + q.2)⟩

/-- The vector `v` turned a quarter turn. -/
def turn (v : Pos) : Pos := (-v.2, v.1)

theorem add_mk (x y a b : Int) : ((x, y) : Pos) + (a, b) = (x + a, y + b) := rfl
theorem turn_mk (a b : Int) : turn (a, b) = (-b, a) := rfl

/-- The corners of the square with a corner at `p` and a side `v` from it, in order. -/
def corners (p v : Pos) : List Pos := [p, p + v, p + v + turn v, p + turn v]

theorem corners_mk (x y a b : Int) :
    corners (x, y) (a, b) = [(x, y), (x + a, y + b), (x + a + -b, y + b + a), (x + -b, y + a)] :=
  rfl

/-- The corners of the square with a corner at `p` and a side `v` from it, in order. -/
def base (p v : Pos) : Pos × Pos × Pos × Pos := (p, p + v, p + v + turn v, p + turn v)

theorem base_mk (x y a b : Int) :
    base (x, y) (a, b) = ((x, y), (x + a, y + b), (x + a + -b, y + b + a), (x + -b, y + a)) :=
  rfl

def toList4 {α : Type} : α × α × α × α → List α
  | (a, b, c, d) => [a, b, c, d]

/-- The 8 ways to go around the corners `(a, b, c, d)`, in order: from each corner, both ways
round. -/
def cyc8 {α : Type} : α × α × α × α → List (α × α × α × α)
  | (a, b, c, d) => [(a, b, c, d), (b, c, d, a), (c, d, a, b), (d, a, b, c),
      (a, d, c, b), (d, c, b, a), (c, b, a, d), (b, a, d, c)]

theorem mem_cyc8_self {α : Type} (u : α × α × α × α) : u ∈ cyc8 u := by
  obtain ⟨a, b, c, d⟩ := u; simp [cyc8]

/-- Going around the corners from where going around them lands is going around them. -/
theorem mem_cyc8_trans {α : Type} {u v w : α × α × α × α} (hu : u ∈ cyc8 w) (hv : v ∈ cyc8 u) :
    v ∈ cyc8 w := by
  obtain ⟨a, b, c, d⟩ := w
  simp only [cyc8, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [cyc8, List.mem_cons, List.not_mem_nil, or_false] at hv <;>
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [cyc8]

/-- ... with the same corners. -/
theorem mem_cyc8 {α : Type} {u w : α × α × α × α} (h : u ∈ cyc8 w) (q : α) :
    q ∈ toList4 u ↔ q ∈ toList4 w := by
  obtain ⟨a, b, c, d⟩ := w
  simp only [cyc8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [toList4, List.mem_cons, List.not_mem_nil, or_false] <;> grind

theorem length_cyc8 {α : Type} (u : α × α × α × α) : (cyc8 u).length = 8 := by
  obtain ⟨a, b, c, d⟩ := u; rfl

/-- Proves one disjunct `u = w` of a disjunction of equations of tuples of integers, trying
them in turn (`omega` alone gives up on the whole disjunction). -/
macro "pick_disjunct" : tactic =>
  `(tactic| (
    repeat (first
      | (apply Or.inl; simp only [Prod.mk.injEq]; and_intros <;> first | trivial | omega)
      | apply Or.inr)
    all_goals (simp only [Prod.mk.injEq]; and_intros <;> first | trivial | omega)))

theorem mem_corners {qx qy x y a b : Int} :
    (qx, qy) ∈ corners (x, y) (a, b) ↔
      (qx = x ∧ qy = y) ∨ (qx = x + a ∧ qy = y + b) ∨ (qx = x + a + -b ∧ qy = y + b + a) ∨
        (qx = x + -b ∧ qy = y + a) := by
  simp only [corners_mk, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]

theorem sq_eq (x : Int) : x ^ 2 = x * x := by grind

theorem sq_add_sq_eq_zero {x y : Int} (h : x ^ 2 + y ^ 2 = 0) : x = 0 ∧ y = 0 := by
  have hx := Int.sq_nonneg x
  have hy := Int.sq_nonneg y
  have h1 : x ^ 2 = 0 := by omega
  have h2 : y ^ 2 = 0 := by omega
  rw [sq_eq] at h1 h2
  exact ⟨(Int.mul_eq_zero.1 h1).elim id id, (Int.mul_eq_zero.1 h2).elim id id⟩

/-! The polynomial identities behind `square_of_dist`, one at a time (`grind` proves each on its
own, not all together). -/

/-- With equal sides, `q` and `s` are on the perpendicular bisector of `p r`, and `p`, `r` on
that of `q s`. -/
theorem kite (x1 y1 x2 y2 x3 y3 x4 y4 : Int)
    (e1 : (x1 - x2) ^ 2 + (y1 - y2) ^ 2 = (x2 - x3) ^ 2 + (y2 - y3) ^ 2)
    (e2 : (x2 - x3) ^ 2 + (y2 - y3) ^ 2 = (x3 - x4) ^ 2 + (y3 - y4) ^ 2)
    (e3 : (x3 - x4) ^ 2 + (y3 - y4) ^ 2 = (x4 - x1) ^ 2 + (y4 - y1) ^ 2) :
    (x2 - x4) * (x3 - x1) + (y2 - y4) * (y3 - y1) = 0 ∧
      (x2 + x4 - x1 - x3) * (x3 - x1) + (y2 + y4 - y1 - y3) * (y3 - y1) = 0 ∧
      (x2 + x4 - x1 - x3) * (x2 - x4) + (y2 + y4 - y1 - y3) * (y2 - y4) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- A vector orthogonal to two vectors with a nonzero determinant is zero. -/
theorem cramer {e1 e2 f1 f2 v1 v2 : Int} (hf : e1 * f1 + e2 * f2 = 0)
    (hv : e1 * v1 + e2 * v2 = 0) :
    e1 * (f1 * v2 - f2 * v1) = 0 ∧ e2 * (f1 * v2 - f2 * v1) = 0 := by
  constructor <;> grind

/-- Two orthogonal vectors with a zero determinant: one of them is zero. -/
theorem lagrange {f1 f2 v1 v2 : Int} (hdot : f1 * v1 + f2 * v2 = 0)
    (hdet : f1 * v2 - f2 * v1 = 0) : (f1 ^ 2 + f2 ^ 2) * (v1 ^ 2 + v2 ^ 2) = 0 := by
  grind

/-- In the parallelogram `p q r s`: the sides from `p` and `q` are as long... -/
theorem para_sides (x1 y1 x2 y2 x3 y3 : Int)
    (e1 : (x1 - x2) ^ 2 + (y1 - y2) ^ 2 = (x2 - x3) ^ 2 + (y2 - y3) ^ 2) :
    (x2 - x1) ^ 2 + (y2 - y1) ^ 2 = (x3 - x2) ^ 2 + (y3 - y2) ^ 2 := by
  grind

/-- ... and orthogonal when the diagonals are as long. -/
theorem para_perp (x1 y1 x2 y2 x3 y3 : Int)
    (e4 : (x1 - x3) ^ 2 + (y1 - y3) ^ 2 =
      (x2 - (x1 + x3 - x2)) ^ 2 + (y2 - (y1 + y3 - y2)) ^ 2) :
    (x2 - x1) * (x3 - x2) + (y2 - y1) * (y3 - y2) = 0 := by
  grind

/-- Two orthogonal vectors `(a, b)` and `(c, d)` as long: their determinant is `±(a² + b²)`... -/
theorem turn_cases {a b c d : Int} (hN : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2) (hdot : a * c + b * d = 0) :
    (a * d - b * c - (a ^ 2 + b ^ 2)) * (a * d - b * c + (a ^ 2 + b ^ 2)) = 0 := by
  grind

/-- ... `+`: `(c, d)` is `(a, b)` turned a quarter turn, `(-b, a)`... -/
theorem turn_left {a b c d : Int} (hN : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2)
    (h : a * d - b * c - (a ^ 2 + b ^ 2) = 0) : (c + b) ^ 2 + (d - a) ^ 2 = 0 := by
  grind

/-- ... `-`: the other way, `(b, -a)`. -/
theorem turn_right {a b c d : Int} (hN : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2)
    (h : a * d - b * c + (a ^ 2 + b ^ 2) = 0) : (c - b) ^ 2 + (d + a) ^ 2 = 0 := by
  grind

/-- Four positions with equal sides and equal diagonals, the opposite ones different, are the
corners of a square given by the first one and a side from it, in one of the 8 orders. If the first side is vertical
or horizontal, so is that one. -/
theorem square_of_dist {x1 y1 x2 y2 x3 y3 x4 y4 : Int}
    (h13 : (x1, y1) ≠ (x3, y3)) (h24 : (x2, y2) ≠ (x4, y4))
    (h : isSquare (x1, y1) (x2, y2) (x3, y3) (x4, y4)) :
    ∃ a b, (a, b) ≠ (0, 0) ∧ (x1 = x2 ∨ y1 = y2 → a = 0 ∨ b = 0) ∧
      ((x1, y1), (x2, y2), (x3, y3), (x4, y4)) ∈ cyc8 (base (x1, y1) (a, b)) := by
  obtain ⟨-, e1, e2, e3, e4⟩ := h
  simp only [dist2] at e1 e2 e3 e4
  have hv : (x3 - x1) ^ 2 + (y3 - y1) ^ 2 ≠ 0 := fun h0 => h13 (by
    have := sq_add_sq_eq_zero h0; simp only [Prod.mk.injEq]; omega)
  have hf : (x2 - x4) ^ 2 + (y2 - y4) ^ 2 ≠ 0 := fun h0 => h24 (by
    have := sq_add_sq_eq_zero h0; simp only [Prod.mk.injEq]; omega)
  -- the diagonals cross at their middles: a parallelogram
  obtain ⟨hfv, hev, hef⟩ := kite x1 y1 x2 y2 x3 y3 x4 y4 e1 e2 e3
  have hdet : (x2 - x4) * (y3 - y1) - (y2 - y4) * (x3 - x1) ≠ 0 := fun h0 =>
    (Int.mul_eq_zero.1 (lagrange hfv h0)).elim hf hv
  obtain ⟨hx4, hy4⟩ := cramer hef hev
  have hx4 := (Int.mul_eq_zero.1 hx4).resolve_right hdet
  have hy4 := (Int.mul_eq_zero.1 hy4).resolve_right hdet
  obtain rfl : x4 = x1 + x3 - x2 := by omega
  obtain rfl : y4 = y1 + y3 - y2 := by omega
  -- the side from `q` is the side from `p` turned a quarter turn, one way or the other
  have hN := para_sides x1 y1 x2 y2 x3 y3 e1
  have hdot := para_perp x1 y1 x2 y2 x3 y3 e4
  rcases Int.mul_eq_zero.1 (turn_cases hN hdot) with hc | hc
  · have := sq_add_sq_eq_zero (turn_left hN hc)
    refine ⟨x2 - x1, y2 - y1, ?_, by omega, ?_⟩
    · simp only [ne_eq, Prod.mk.injEq] at h13 ⊢; omega
    · rw [base_mk]
      simp only [cyc8, List.mem_cons, List.not_mem_nil, or_false]; pick_disjunct
  · have := sq_add_sq_eq_zero (turn_right hN hc)
    refine ⟨y2 - y1, x1 - x2, ?_, by omega, ?_⟩
    · simp only [ne_eq, Prod.mk.injEq] at h13 ⊢; omega
    · rw [base_mk]
      simp only [cyc8, List.mem_cons, List.not_mem_nil, or_false]; pick_disjunct

/-- `(p, v)` is canonical, `a > 0` and `b ≥ 0` for `v = (a, b)`, and its corners satisfy `T`. -/
def Canon (T : Pos → Prop) (t : Pos × Pos) : Prop :=
  0 < t.2.1 ∧ 0 ≤ t.2.2 ∧ ∀ q ∈ corners t.1 t.2, T q

/-- Two canonical squares with the same corners are the same: the start is the corner with
the smallest `y` (the leftmost of the two if the top side is flat), and the side leads to the
corner after it. -/
theorem canon_inj {x y a b x' y' a' b' : Int} (ha : 0 < a) (hb : 0 ≤ b) (ha' : 0 < a')
    (hb' : 0 ≤ b') (h : ∀ q, q ∈ corners (x, y) (a, b) ↔ q ∈ corners (x', y') (a', b')) :
    x = x' ∧ y = y' ∧ a = a' ∧ b = b' := by
  have h1 := (h (x', y')).2 (mem_corners.2 (by omega))
  have h2 := (h (x, y)).1 (mem_corners.2 (by omega))
  rw [mem_corners] at h1 h2
  obtain ⟨rfl, rfl⟩ : x = x' ∧ y = y' := by omega
  have h3 := (h (x + a', y + b')).2 (mem_corners.2 (by omega))
  have h4 := (h (x + a, y + b)).1 (mem_corners.2 (by omega))
  rw [mem_corners] at h3 h4
  omega

/-- Every square has a canonical description: start from the right corner (going around the
same way). A grid-aligned one has a flat side from it. -/
theorem canon_exists {x y a b : Int} (hab : (a, b) ≠ (0, 0)) :
    ∃ x' y' a' b', 0 < a' ∧ 0 ≤ b' ∧ (a = 0 ∨ b = 0 → b' = 0) ∧
      base (x, y) (a, b) ∈ cyc8 (base (x', y') (a', b')) := by
  have hab' : a ≠ 0 ∨ b ≠ 0 := by
    rcases Classical.em (a = 0) with h | h
    · exact Or.inr fun hb => hab (by rw [h, hb])
    · exact Or.inl h
  -- the side from each of the four corners, turned a quarter turn each time
  by_cases h1 : 0 < a ∧ 0 ≤ b
  · exact ⟨x, y, a, b, h1.1, h1.2, by omega, mem_cyc8_self _⟩
  by_cases h2 : a ≤ 0 ∧ 0 < b
  · refine ⟨x - b, y + a, b, -a, h2.2, by omega, by omega, ?_⟩
    rw [base_mk, base_mk]
    simp only [cyc8, List.mem_cons, List.not_mem_nil, or_false]; pick_disjunct
  by_cases h3 : a < 0 ∧ b ≤ 0
  · refine ⟨x + a - b, y + b + a, -a, -b, by omega, by omega, by omega, ?_⟩
    rw [base_mk, base_mk]
    simp only [cyc8, List.mem_cons, List.not_mem_nil, or_false]; pick_disjunct
  · refine ⟨x + a, y + b, -b, a, by omega, by omega, by omega, ?_⟩
    rw [base_mk, base_mk]
    simp only [cyc8, List.mem_cons, List.not_mem_nil, or_false]; pick_disjunct

/-- Going around the corners of a square: it has a canonical description, with `b = 0` if the
first side is vertical or horizontal. -/
theorem square_canon {p q r s : Pos} (h : isSquare p q r s) :
    ∃ t : Pos × Pos, 0 < t.2.1 ∧ 0 ≤ t.2.2 ∧ (p.1 = q.1 ∨ p.2 = q.2 → t.2.2 = 0) ∧
      (p, q, r, s) ∈ cyc8 (base t.1 t.2) := by
  have hnd := h.1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨x1, y1⟩ := p; obtain ⟨x2, y2⟩ := q; obtain ⟨x3, y3⟩ := r; obtain ⟨x4, y4⟩ := s
  obtain ⟨a, b, hab, hal, hmem⟩ := square_of_dist hnd.1.2.1 hnd.2.1.2 h
  obtain ⟨x', y', a', b', ha', hb', hb0, hsame⟩ := canon_exists (x := x1) (y := y1) hab
  exact ⟨((x', y'), (a', b')), ha', hb', fun h => hb0 (hal h), mem_cyc8_trans hsame hmem⟩

/-- The 8 ways to go around the corners of a canonical square are different... -/
theorem nodup_cyc8 {x y a b : Int} (ha : 0 < a) : (cyc8 (base (x, y) (a, b))).Nodup := by
  rw [base_mk]
  simp only [cyc8, List.nodup_cons, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false,
    not_or, List.nodup_nil, not_false_eq_true, and_true]
  and_intros <;> omega

/-- ... and all go around a square: four different positions, equal sides and diagonals. The
first side is vertical or horizontal if `b = 0`. -/
theorem cyc_square {x y a b : Int} (ha : 0 < a) {u : Pos × Pos × Pos × Pos}
    (hu : u ∈ cyc8 (base (x, y) (a, b))) :
    isSquare u.1 u.2.1 u.2.2.1 u.2.2.2 ∧ (b = 0 → u.1.1 = u.2.1.1 ∨ u.1.2 = u.2.1.2) := by
  rw [base_mk] at hu
  simp only [cyc8, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun h => ?_⟩ <;>
    first
    | (simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false,
        not_or, List.nodup_nil, not_false_eq_true, and_true]; omega)
    | (simp only [dist2]; grind)
    | (simp only; omega)

theorem length_flatMap_cyc8 {β : Type} (f : β → Pos × Pos × Pos × Pos) :
    ∀ L : List β, (L.flatMap fun t => cyc8 (f t)).length = 8 * L.length
  | [] => rfl
  | t :: L => by
    rw [List.flatMap_cons, List.length_append, length_cyc8, length_flatMap_cyc8 f L,
      List.length_cons]
    omega

/-- Counting the ways to go around squares of `T` by their canonical descriptions: if those
that satisfy `Sq` are those of the canonical `t` that satisfy `C`, then there are `8` times as
many as `t` in a list without repetitions of exactly the canonical `t` of `T` that satisfy
`C`. -/
theorem count_squares (T : Pos → Prop) (Sq : Pos × Pos × Pos × Pos → Prop) (C : Pos × Pos → Prop)
    (hfwd : ∀ t : Pos × Pos, 0 < t.2.1 → 0 ≤ t.2.2 → C t → ∀ u ∈ cyc8 (base t.1 t.2), Sq u)
    (hbwd : ∀ u, Sq u → ∃ t : Pos × Pos, 0 < t.2.1 ∧ 0 ≤ t.2.2 ∧ C t ∧ u ∈ cyc8 (base t.1 t.2))
    (L : List (Pos × Pos)) (hL : L.Nodup) (hm : ∀ t, t ∈ L ↔ Canon T t ∧ C t) :
    ∃ squares : List (Pos × Pos × Pos × Pos), squares.Nodup ∧ squares.length = 8 * L.length ∧
      ∀ a b c d, (a, b, c, d) ∈ squares ↔ (∀ q ∈ [a, b, c, d], T q) ∧ Sq (a, b, c, d) := by
  refine ⟨L.flatMap fun t => cyc8 (base t.1 t.2), ?_, length_flatMap_cyc8 _ L,
    fun a b c d => ?_⟩
  · refine List.pairwise_flatMap.2 ⟨fun t ht => ?_,
      hL.imp_of_mem fun {t t'} ht ht' hne u hu u' hu' heq => hne ?_⟩
    · obtain ⟨⟨ha, -, -⟩, -⟩ := (hm t).1 ht
      obtain ⟨⟨x, y⟩, a, b⟩ := t
      exact nodup_cyc8 ha
    · subst heq
      obtain ⟨⟨ha, hb, -⟩, -⟩ := (hm t).1 ht
      obtain ⟨⟨ha', hb', -⟩, -⟩ := (hm t').1 ht'
      obtain ⟨⟨x, y⟩, a, b⟩ := t
      obtain ⟨⟨x', y'⟩, a', b'⟩ := t'
      obtain ⟨rfl, rfl, rfl, rfl⟩ :=
        canon_inj ha hb ha' hb' fun q => (mem_cyc8 hu q).symm.trans (mem_cyc8 hu' q)
      rfl
  · rw [List.mem_flatMap]
    constructor
    · rintro ⟨t, ht, hu⟩
      obtain ⟨⟨ha, hb, hT⟩, hC⟩ := (hm t).1 ht
      exact ⟨fun q hq => hT q ((mem_cyc8 hu q).1 hq), hfwd t ha hb hC _ hu⟩
    · rintro ⟨hpts, hsq⟩
      obtain ⟨t, ha, hb, hC, hu⟩ := hbwd _ hsq
      exact ⟨t, (hm t).2 ⟨⟨ha, hb, fun q hq => hpts q ((mem_cyc8 hu q).2 hq)⟩, hC⟩, hu⟩

/-! ### The input -/

/-- There is a tree at `p`, read from the rows. -/
def Tree (rows : List (List Char)) (p : Pos) : Prop :=
  ∃ x y : Nat, p = ((x : Int), (y : Int)) ∧ (rows[y]? >>= (·[x]?)) = some '#'

/-- The chars of the input. -/
def chars (rows : List (List Char)) : List Char := (rows.map (· ++ ['\n'])).flatten

/-- The byte of an ASCII char. -/
def byte (c : Char) : UInt8 := c.toNat.toUInt8

def IsMapChar (c : Char) : Prop := c = '#' ∨ c = '.' ∨ c = '\n'

theorem data_utf8Encode (l : List Char) :
    l.utf8Encode.data.toList = l.flatMap String.utf8EncodeChar := by
  induction l with
  | nil => simp [List.utf8Encode_nil]
  | cons c l ih => rw [List.utf8Encode_cons, List.utf8Encode_singleton]; simp [ih]

/-- The bytes of the input are the UTF-8 encodings of its chars. -/
theorem input_bytes (input : String) :
    input.toUTF8.data.toList = input.toList.flatMap String.utf8EncodeChar := by
  rw [← data_utf8Encode, ← String.toByteArray_ofList, String.ofList_toList]; rfl

theorem bytes_map (l : List Char) (h : ∀ c ∈ l, IsMapChar c) :
    l.flatMap String.utf8EncodeChar = l.map byte := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [List.flatMap_cons, List.map_cons, ih fun d hd => h d (by simp [hd])]
    rcases h c (by simp) with rfl | rfl | rfl <;> rfl

theorem chars_mapChar {rows : List (List Char)} (hc : ∀ r ∈ rows, ∀ c ∈ r, c = '#' ∨ c = '.') :
    ∀ c ∈ chars rows, IsMapChar c := by
  intro c h
  simp only [chars, List.mem_flatten, List.mem_map] at h
  obtain ⟨_, ⟨r, hr, rfl⟩, hcr⟩ := h
  rcases List.mem_append.1 hcr with h | h
  · rcases hc r hr c h with rfl | rfl <;> simp [IsMapChar]
  · simp at h; subst h; simp [IsMapChar]

theorem length_chars {rows : List (List Char)} {w : Nat} (hw : ∀ r ∈ rows, r.length = w) :
    (chars rows).length = rows.length * (w + 1) := by
  induction rows with
  | nil => simp [chars]
  | cons r rs ih =>
    simp only [chars, List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    rw [ih fun r' h => hw r' (by simp [h]), hw r (by simp)]
    rw [Nat.succ_mul]; omega

/-- Char `y * (w + 1) + x` is cell `(x, y)`, for `x < w`. -/
theorem chars_cell {rows : List (List Char)} {w : Nat} (hw : ∀ r ∈ rows, r.length = w)
    {x : Nat} (hx : x < w) : ∀ y, (chars rows)[y * (w + 1) + x]? = (rows[y]? >>= (·[x]?)) := by
  induction rows with
  | nil => intro y; simp [chars]
  | cons r rs ih =>
    have hr := hw r (by simp)
    intro y
    simp only [chars, List.map_cons, List.flatten_cons] at ih ⊢
    cases y with
    | zero =>
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by omega)]
      simp
    | succ y =>
      rw [List.getElem?_append_right (by simp; rw [Nat.succ_mul]; omega)]
      have := ih (fun r' h => hw r' (by simp [h])) y
      simp only [List.length_append, List.length_cons, List.length_nil, hr] at this ⊢
      rw [show (y + 1) * (w + 1) + x - (w + 0 + 1) = y * (w + 1) + x by rw [Nat.succ_mul]; omega,
        this]
      simp

/-- Char `w` is the first newline, when there is a row. -/
theorem chars_newline {r : List Char} {rs : List (List Char)} (hr : ∀ c ∈ r, c = '#' ∨ c = '.') :
    (chars (r :: rs))[r.length]? = some '\n' ∧
      ∀ i < r.length, ∃ c, (chars (r :: rs))[i]? = some c ∧ (c = '#' ∨ c = '.') := by
  simp only [chars, List.map_cons, List.flatten_cons]
  refine ⟨by rw [List.getElem?_append_left (by simp)]; simp, fun i hi => ?_⟩
  refine ⟨r[i], ?_, hr _ (List.getElem_mem hi)⟩
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left hi]; simp [hi]

theorem byte_of_mem {bytes : ByteArray} {l : List Char} (hb : bytes.data.toList = l.map byte)
    {i : Nat} (hi : i < bytes.size) : some bytes[i] = l[i]?.map byte := by
  rw [← List.getElem?_map, ← hb]; simp [ByteArray.getElem_eq_getElem_data]

theorem firstNewline_eq (bytes : ByteArray) (w : Nat) (hws : w ≤ bytes.size)
    (hne : ∀ i (h : i < bytes.size), i < w → bytes[i] ≠ 10)
    (hnl : ∀ h : w < bytes.size, bytes[w] = 10) :
    ∀ k i, w - i = k → i ≤ w → firstNewline bytes i = w := by
  intro k
  induction k with
  | zero =>
    intro i hk hi
    obtain rfl : i = w := by omega
    rw [firstNewline]
    by_cases h : i < bytes.size
    · rw [dite_eq_left h, ite_eq_left (by simp [hnl h])]
    · rw [dite_eq_right h]; omega
  | succ k ih =>
    intro i hk hi
    rw [firstNewline, dite_eq_left (by omega), ite_eq_right (by simpa using hne i (by omega) (by omega))]
    exact ih (i + 1) (by omega) (by omega)

/-- The grid read from the input: its width, its height, and its cells. -/
theorem grid_of (input : String) (rows : List (List Char)) (w : Nat)
    (hp : input.toList = chars rows) (hw : ∀ r ∈ rows, r.length = w)
    (hw0 : rows = [] → w = 0) (hc : ∀ r ∈ rows, ∀ c ∈ r, c = '#' ∨ c = '.') :
    (Grid.ofString input).w = w ∧ (Grid.ofString input).h = rows.length ∧
      ∀ x y, x < w → ((Grid.ofString input).cell x y = true ↔
        (rows[y]? >>= (·[x]?)) = some '#') := by
  have hb : input.toUTF8.data.toList = (chars rows).map byte := by
    rw [input_bytes, hp, bytes_map _ (chars_mapChar hc)]
  have hsize : input.toUTF8.size = rows.length * (w + 1) := by
    rw [← length_chars hw, ← List.length_map (f := byte), ← hb]; simp
  have hwid : firstNewline input.toUTF8 0 = w := by
    match rows, hw, hw0, hc, hp with
    | [], _, hw0, _, _ =>
      have h0 : input.toUTF8.size = 0 := by simpa using hsize
      rw [hw0 rfl, firstNewline, dite_eq_right (by omega), h0]
    | r :: rs, hw, _, hc, _ =>
      have hr := hw r (by simp)
      obtain ⟨hnl, hne⟩ := chars_newline (rs := rs) (hc r (by simp))
      rw [hr] at hnl hne
      refine firstNewline_eq _ w (by rw [hsize]; simp [Nat.succ_mul]; omega) ?_ ?_ _ 0 rfl
        (Nat.zero_le _)
      · intro i h hi
        obtain ⟨c, hci, hc'⟩ := hne i hi
        have := byte_of_mem hb h
        rw [hci] at this
        intro h10; rw [h10] at this
        rcases hc' with rfl | rfl <;> simp [byte] at this <;> contradiction
      · intro h
        have := byte_of_mem hb h
        rw [hnl] at this
        simpa [byte] using this
  have hcellChar : ∀ c, IsMapChar c → (byte c == 35) = (c == '#') := by
    intro c h; rcases h with rfl | rfl | rfl <;> rfl
  refine ⟨hwid, ?_, fun x y hx => ?_⟩
  · show input.toUTF8.size / (firstNewline input.toUTF8 0 + 1) = rows.length
    rw [hwid, hsize, Nat.mul_div_cancel _ (by omega)]
  · show (Grid.ofString input).cell x y = true ↔ _
    unfold Grid.cell
    simp only [Grid.ofString, hwid]
    rw [← chars_cell hw hx y]
    split
    · rename_i hi
      have := byte_of_mem hb hi
      cases hcy : (chars rows)[y * (w + 1) + x]? with
      | none => rw [hcy] at this; simp at this
      | some c =>
        rw [hcy] at this
        simp only [Option.map_some, Option.some.injEq] at this
        rw [this, hcellChar c (chars_mapChar hc c (List.mem_of_getElem? hcy))]
        simp
    · rename_i hi
      rw [List.getElem?_eq_none (by rw [length_chars hw]; rw [hsize] at hi; omega)]
      simp

/-- The trees, read from the grid. -/
theorem tree_iff (input : String) (rows : List (List Char))
    (hp : input.toList = chars rows) (hr : ∀ r ∈ rows, ∀ r' ∈ rows, r.length = r'.length)
    (hc : ∀ r ∈ rows, ∀ c ∈ r, c = '#' ∨ c = '.') (x y : Nat) :
    Tree rows ((x : Int), (y : Int)) ↔ x < (Grid.ofString input).w ∧ y < (Grid.ofString input).h ∧
      (Grid.ofString input).cell x y = true := by
  obtain ⟨w, hw, hw0⟩ : ∃ w, (∀ r ∈ rows, r.length = w) ∧ (rows = [] → w = 0) := by
    cases rows with
    | nil => exact ⟨0, by simp, fun _ => rfl⟩
    | cons r rs => exact ⟨r.length, fun r' h => hr r' h r (by simp), by simp⟩
  obtain ⟨hgw, hgh, hcell⟩ := grid_of input rows w hp hw hw0 hc
  rw [hgw, hgh]
  constructor
  · rintro ⟨x', y', heq, hget⟩
    simp only [Prod.mk.injEq, Int.natCast_inj] at heq
    obtain ⟨hx', hy'⟩ := heq
    subst hx' hy'
    cases hy : rows[y]? with
    | none => rw [hy] at hget; cases hget
    | some r =>
      rw [hy] at hget
      change r[x]? = some '#' at hget
      have hxr : x < r.length := by
        cases hxr : r[x]? with
        | none => rw [hxr] at hget; cases hget
        | some _ => exact (List.getElem?_eq_some_iff.1 hxr).1
      have hrw := hw r (List.mem_of_getElem? hy)
      refine ⟨by omega, (List.getElem?_eq_some_iff.1 hy).1, (hcell x y (by omega)).2 ?_⟩
      rw [hy]; exact hget
  · rintro ⟨hx, -, hcl⟩
    exact ⟨x, y, rfl, (hcell x y hx).1 hcl⟩

/-! ### The tables -/

/-- The trees of row `y` from column `x` on. -/
def rowFrom (g : Grid) (y x : Nat) : List Nat := (List.range' x (g.w - x)).filter (g.cell · y)

theorem rowFrom_succ (g : Grid) (y x : Nat) (hx : x < g.w) :
    rowFrom g y x = if g.cell x y then x :: rowFrom g y (x + 1) else rowFrom g y (x + 1) := by
  unfold rowFrom
  rw [show g.w - x = (g.w - (x + 1)) + 1 by omega, List.range'_succ, List.filter_cons]

theorem rowFrom_ge (g : Grid) (y x : Nat) (hx : g.w ≤ x) : rowFrom g y x = [] := by
  simp [rowFrom, show g.w - x = 0 by omega]

theorem sufGo_eq (g : Grid) (y : Nat) : ∀ n, n ≤ g.w → ∀ arr,
    (sufGo g y n (rowFrom g y n) arr).toList =
      arr.toList ++ (List.range n).map fun k => rowFrom g y (n - 1 - k)
  | 0, _, arr => by simp [sufGo]
  | n + 1, hn, arr => by
    simp only [sufGo]
    rw [← rowFrom_succ g y n (by omega), sufGo_eq g y n (by omega), Array.toList_push,
      List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [List.append_assoc, List.singleton_append, Nat.add_sub_cancel, Nat.sub_zero]
    congr 2
    apply List.map_congr_left; intro k _; simp only [Function.comp, Nat.succ_eq_add_one]
    congr 1; omega

theorem from_eq (g : Grid) (y x : Nat) :
    from' g g.tabs y x = if y < g.h then rowFrom g y x else [] := by
  unfold from' Grid.tabs
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  by_cases hy : y < g.h
  · rw [dite_eq_left hy, ite_eq_left hy, Option.getD_some, ← Array.getElem?_toList]
    have key : (sufGo g y g.w [] ((Array.mkEmpty (g.w + 1)).push [])).toList =
        (List.range (g.w + 1)).map (fun k => rowFrom g y (g.w - k)) := by
      have := sufGo_eq g y g.w (Nat.le_refl _) ((Array.mkEmpty (g.w + 1)).push [])
      rw [rowFrom_ge g y g.w (Nat.le_refl _)] at this
      rw [this, show ((Array.mkEmpty (g.w + 1)).push ([] : List Nat)).toList = [[]] from rfl,
        List.range_succ_eq_map, List.map_cons, List.map_map, Nat.sub_zero,
        rowFrom_ge g y g.w (Nat.le_refl _), List.singleton_append]
      congr 1; apply List.map_congr_left; intro k _; simp only [Function.comp]
      congr 1; omega
    rw [key, List.getElem?_map, List.getElem?_range (by omega), Option.map_some,
      Option.getD_some]
    by_cases hx : x ≤ g.w
    · congr 1; omega
    · rw [rowFrom_ge g y x (by omega), rowFrom_ge g y _ (by omega)]
  · rw [dite_eq_right hy, ite_eq_right hy]; rfl

theorem mem_from (g : Grid) (y x xq : Nat) :
    xq ∈ from' g g.tabs y x ↔ y < g.h ∧ x ≤ xq ∧ xq < g.w ∧ g.cell xq y = true := by
  rw [from_eq]
  split
  · simp only [rowFrom, List.mem_filter, List.mem_range'_1]; constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by assumption, h1, by omega, h3⟩
    · rintro ⟨-, h1, h2, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩
  · simp only [List.not_mem_nil, false_iff]; intro h; omega

theorem sorted_from (g : Grid) (y x : Nat) : (from' g g.tabs y x).Pairwise (· < ·) := by
  rw [from_eq]; split
  · exact (List.pairwise_lt_range' 1).filter _
  · exact List.Pairwise.nil

/-! ### The loops -/

def goodT (g : Grid) (c : Nat × Nat × Nat × Nat) : Bool := good g c.1 c.2.1 c.2.2.1 c.2.2.2

theorem countQ_eq (g : Grid) (x y b : Nat) : ∀ (qs : List Nat) (acc : Nat),
    qs.Pairwise (· < ·) → countQ g x y b acc qs = acc + qs.countP (good g x y b)
  | [], acc, _ => by simp [countQ]
  | xq :: qs, acc, hs => by
    rw [List.pairwise_cons] at hs
    simp only [countQ]
    split
    · rw [countQ_eq g x y b qs _ hs.2, List.countP_cons]
      rcases Bool.eq_false_or_eq_true (good g x y b xq) with h | h <;> rw [h] <;> simp <;> omega
    · rename_i hout
      have h0 : qs.countP (good g x y b) = 0 := List.countP_eq_zero.2 fun xq' hm => by
        have := hs.1 xq' hm
        simp only [good, Bool.and_eq_true, decide_eq_true_eq, not_and]
        intro _ h; omega
      rw [List.countP_cons, h0]
      have : good g x y b xq = false := by simp [good, hout]
      simp [this]

/-- The candidates `(x, y, b, xq)` that the loops go through, in their order. -/
def cands (g : Grid) (bmax : Nat → Nat → Nat) : List (Nat × Nat × Nat × Nat) :=
  (List.range g.h).flatMap fun y => (from' g g.tabs y 0).flatMap fun x =>
    (List.range (bmax x y + 1)).flatMap fun b =>
      (from' g g.tabs (y + b) (x + 1)).map fun xq => (x, y, b, xq)

theorem countB_eq (g : Grid) (x y : Nat) : ∀ n acc,
    countB g g.tabs x y acc n = acc + ((List.range n).flatMap fun b =>
      (from' g g.tabs (y + b) (x + 1)).map fun xq => (x, y, b, xq)).countP (goodT g)
  | 0, acc => by simp [countB]
  | n + 1, acc => by
    simp only [countB]
    rw [countB_eq g x y n, countQ_eq _ _ _ _ _ _ (sorted_from _ _ _), List.range_succ,
      List.flatMap_append, List.countP_append, List.flatMap_singleton, List.countP_map]
    have : (goodT g ∘ fun xq => (x, y, n, xq)) = good g x y n := rfl
    rw [this]; omega

theorem countX_eq (g : Grid) (bmax : Nat → Nat → Nat) (y : Nat) : ∀ (xs : List Nat) acc,
    countX g g.tabs bmax y acc xs = acc + (xs.flatMap fun x =>
      (List.range (bmax x y + 1)).flatMap fun b =>
        (from' g g.tabs (y + b) (x + 1)).map fun xq => (x, y, b, xq)).countP (goodT g)
  | [], acc => by simp [countX]
  | x :: xs, acc => by
    simp only [countX]
    rw [countX_eq g bmax y xs, countB_eq, List.flatMap_cons, List.countP_append]; omega

theorem countY_eq (g : Grid) (bmax : Nat → Nat → Nat) : ∀ n acc,
    countY g g.tabs bmax acc n = acc + ((List.range n).flatMap fun y =>
      (from' g g.tabs y 0).flatMap fun x => (List.range (bmax x y + 1)).flatMap fun b =>
        (from' g g.tabs (y + b) (x + 1)).map fun xq => (x, y, b, xq)).countP (goodT g)
  | 0, acc => by simp [countY]
  | n + 1, acc => by
    simp only [countY]
    rw [countY_eq g bmax n, countX_eq, List.range_succ, List.flatMap_append, List.countP_append,
      List.flatMap_singleton]; omega

theorem count_eq (g : Grid) (bmax : Nat → Nat → Nat) :
    count g bmax = (cands g bmax).countP (goodT g) := by
  rw [count, countY_eq, Nat.zero_add]; rfl

/-! ### The candidates that pass are the canonical squares -/

/-- `(x, y, b, xq)` as a corner and a side: `p = (x, y)`, `v = (xq - x, b)`. -/
def toSq (c : Nat × Nat × Nat × Nat) : Pos × Pos :=
  (((c.1 : Int), (c.2.1 : Int)), ((c.2.2.2 : Int) - c.1, (c.2.2.1 : Int)))

def canonList (g : Grid) (bmax : Nat → Nat → Nat) : List (Pos × Pos) :=
  ((cands g bmax).filter (goodT g)).map toSq

theorem nodup_flatMap {α β : Type} {l : List α} {f : α → List β} (key : β → α) (hl : l.Nodup)
    (hf : ∀ a ∈ l, (f a).Nodup) (hk : ∀ a ∈ l, ∀ z ∈ f a, key z = a) : (l.flatMap f).Nodup :=
  List.pairwise_flatMap.2 ⟨hf, hl.imp_of_mem fun ha hb hne z hz z' hz' heq =>
    hne (by rw [← hk _ ha z hz, ← hk _ hb z' hz', heq])⟩

theorem nodup_from (g : Grid) (y x : Nat) : (from' g g.tabs y x).Nodup :=
  (sorted_from g y x).imp Nat.ne_of_lt

theorem nodup_canonList (g : Grid) (bmax : Nat → Nat → Nat) : (canonList g bmax).Nodup := by
  have hc : (cands g bmax).Nodup := by
    refine nodup_flatMap (fun c => c.2.1) List.nodup_range (fun y _ => ?_) ?_
    · refine nodup_flatMap (fun c => c.1) (nodup_from _ _ _) (fun x _ => ?_) ?_
      · refine nodup_flatMap (fun c => c.2.2.1) List.nodup_range (fun b _ => ?_) ?_
        · exact List.pairwise_map.2 ((nodup_from _ _ _).imp fun h e => h (by cases e; rfl))
        · intro b _ z hz; simp only [List.mem_map] at hz; obtain ⟨_, _, rfl⟩ := hz; rfl
      · intro x _ z hz; simp only [List.mem_flatMap, List.mem_map] at hz
        obtain ⟨_, _, _, _, rfl⟩ := hz; rfl
    · intro y _ z hz; simp only [List.mem_flatMap, List.mem_map] at hz
      obtain ⟨_, _, _, _, _, _, rfl⟩ := hz; rfl
  refine ((hc.sublist List.filter_sublist).map toSq fun c c' hne heq => hne ?_)
  obtain ⟨x, y, b, xq⟩ := c
  obtain ⟨x', y', b', xq'⟩ := c'
  simp only [toSq, Prod.mk.injEq] at heq
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := heq
  simp only [Prod.mk.injEq]; omega

theorem mem_cands (g : Grid) (bmax : Nat → Nat → Nat) (x y b xq : Nat) :
    (x, y, b, xq) ∈ cands g bmax ↔ y < g.h ∧ x < g.w ∧ g.cell x y = true ∧ b ≤ bmax x y ∧
      y + b < g.h ∧ x < xq ∧ xq < g.w ∧ g.cell xq (y + b) = true := by
  constructor
  · intro h
    obtain ⟨y', hy', h⟩ := List.mem_flatMap.1 h
    obtain ⟨x', hx', h⟩ := List.mem_flatMap.1 h
    obtain ⟨b', hb', h⟩ := List.mem_flatMap.1 h
    obtain ⟨xq', hq', h⟩ := List.mem_map.1 h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    subst h1 h2 h3 h4
    rw [List.mem_range] at hy' hb'
    rw [mem_from] at hx' hq'
    exact ⟨hy', hx'.2.2.1, hx'.2.2.2, by omega, hq'.1, by omega, hq'.2.2.1, hq'.2.2.2⟩
  · rintro ⟨hy, hx, hcx, hb, hyb, hxq1, hxq, hcq⟩
    exact List.mem_flatMap.2 ⟨y, List.mem_range.2 hy, List.mem_flatMap.2 ⟨x,
      (mem_from _ _ _ _).2 ⟨hy, Nat.zero_le _, hx, hcx⟩, List.mem_flatMap.2 ⟨b,
        List.mem_range.2 (by omega), List.mem_map.2 ⟨xq,
          (mem_from _ _ _ _).2 ⟨hyb, by omega, hxq, hcq⟩, rfl⟩⟩⟩⟩

theorem goodT_iff (g : Grid) (x y b xq : Nat) :
    goodT g (x, y, b, xq) = true ↔ x < xq ∧ y + b + (xq - x) < g.h ∧
      g.cell (x - b) (y + (xq - x)) = true ∧ g.cell (xq - b) (y + b + (xq - x)) = true := by
  simp only [goodT, good, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- The canonical squares of trees (`T`) with `b ≤ bmax x y` are the candidates that pass. -/
theorem mem_canonList (g : Grid) (bmax : Nat → Nat → Nat) (T : Pos → Prop)
    (hT : ∀ x y : Nat, T ((x : Int), (y : Int)) ↔ x < g.w ∧ y < g.h ∧ g.cell x y = true)
    (hTnat : ∀ q, T q → ∃ x y : Nat, q = ((x : Int), (y : Int))) (hbx : ∀ x y, bmax x y ≤ x) (t : Pos × Pos) :
    t ∈ canonList g bmax ↔ Canon T t ∧ t.2.2.toNat ≤ bmax t.1.1.toNat t.1.2.toNat := by
  have hT' : ∀ (X Y : Int) (x y : Nat), X = x → Y = y →
      (T (X, Y) ↔ x < g.w ∧ y < g.h ∧ g.cell x y = true) := by
    rintro X Y x y rfl rfl; exact hT x y
  have hcorners : ∀ x y a b : Int, (∀ q ∈ corners (x, y) (a, b), T q) ↔
      T (x, y) ∧ T (x + a, y + b) ∧ T (x + a + -b, y + b + a) ∧ T (x + -b, y + a) := by
    intro x y a b
    simp only [corners, turn, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
      implies_true, and_true]
    exact Iff.rfl
  simp only [canonList, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨⟨x, y, b, xq⟩, ⟨hcand, hgood⟩, rfl⟩
    obtain ⟨hy, hx, hcx, hb, hyb, hxq1, hxq, hcq⟩ := (mem_cands _ _ _ _ _ _).1 hcand
    obtain ⟨hxxq, hout, hc3, hc4⟩ := (goodT_iff _ _ _ _ _).1 hgood
    have hbx' := hbx x y
    refine ⟨⟨by simp only [toSq]; omega, by simp only [toSq]; omega, ?_⟩, ?_⟩
    · simp only [toSq]
      rw [hcorners]
      refine ⟨(hT x y).2 ⟨hx, hy, hcx⟩, (hT' _ _ xq (y + b) (by omega) (by omega)).2
        ⟨hxq, by omega, hcq⟩, (hT' _ _ (xq - b) (y + b + (xq - x)) (by omega) (by omega)).2
        ⟨by omega, hout, hc4⟩, (hT' _ _ (x - b) (y + (xq - x)) (by omega) (by omega)).2
        ⟨by omega, by omega, hc3⟩⟩
    · simp only [toSq, Int.toNat_natCast]; omega
  · rintro ⟨⟨ha, hb, hcor⟩, hbm⟩
    obtain ⟨⟨X, Y⟩, A, B⟩ := t
    simp only at ha hb hbm hcor
    rw [hcorners] at hcor
    obtain ⟨h1, h2, h3, h4⟩ := hcor
    obtain ⟨x, y, e1⟩ := hTnat _ h1
    obtain ⟨xq, yq, e2⟩ := hTnat _ h2
    obtain ⟨x3, y3, e3⟩ := hTnat _ h3
    obtain ⟨x4, y4, e4⟩ := hTnat _ h4
    simp only [Prod.mk.injEq] at e1 e2 e3 e4
    obtain ⟨hx, hy, hcx⟩ := (hT' _ _ x y e1.1 e1.2).1 h1
    obtain ⟨hxq, hyq, hcq⟩ := (hT' _ _ xq yq e2.1 e2.2).1 h2
    obtain ⟨hx3, hy3, hc3⟩ := (hT' _ _ x3 y3 e3.1 e3.2).1 h3
    obtain ⟨hx4, hy4, hc4⟩ := (hT' _ _ x4 y4 e4.1 e4.2).1 h4
    refine ⟨(x, y, B.toNat, xq), ⟨?_, ?_⟩, ?_⟩
    · have hbm' : B.toNat ≤ bmax x y := by
        rw [show x = X.toNat by omega, show y = Y.toNat by omega]; exact hbm
      refine (mem_cands _ _ _ _ _ _).2 ⟨hy, hx, hcx, hbm', by omega, by omega, hxq, ?_⟩
      rw [show y + B.toNat = yq by omega]; exact hcq
    · refine (goodT_iff _ _ _ _ _).2 ⟨by omega, by omega, ?_, ?_⟩
      · rw [show x - B.toNat = x4 by omega, show y + (xq - x) = y4 by omega]; exact hc4
      · rw [show xq - B.toNat = x3 by omega, show y + B.toNat + (xq - x) = y3 by omega]
        exact hc3
    · simp only [toSq, Prod.mk.injEq]; omega

/-- In a canonical square of trees, the corner `p + turn v` is on the map: `b ≤ x`, and so is
the corner `p + v`: `y + b < h`. -/
theorem canon_bounds (g : Grid) (T : Pos → Prop)
    (hT : ∀ x y : Nat, T ((x : Int), (y : Int)) ↔ x < g.w ∧ y < g.h ∧ g.cell x y = true)
    (hTnat : ∀ q, T q → ∃ x y : Nat, q = ((x : Int), (y : Int))) (t : Pos × Pos) (h : Canon T t) :
    t.2.2.toNat ≤ min t.1.1.toNat (g.h - 1 - t.1.2.toNat) := by
  obtain ⟨⟨X, Y⟩, A, B⟩ := t
  obtain ⟨ha, hb, hcor⟩ := h
  have h1 := hcor (X, Y) (by simp [corners])
  have h2 := hcor ((X, Y) + (A, B)) (by simp [corners])
  have h4 := hcor ((X, Y) + turn (A, B)) (by simp [corners])
  obtain ⟨x, y, e1⟩ := hTnat _ h1
  obtain ⟨xq, yq, e2⟩ := hTnat _ h2
  obtain ⟨x4, y4, e4⟩ := hTnat _ h4
  rw [e2] at h2
  have hyq := ((hT xq yq).1 h2).2.1
  change ((X + A, Y + B) : Pos) = _ at e2
  change ((X + -B, Y + A) : Pos) = _ at e4
  simp only [Prod.mk.injEq] at e1 e2 e4 hb
  simp only; omega

/-! ### `trees` -/

/-- There is a tree at `p`. -/
def isTree (grid : List (List Char)) (p : Pos) : Prop :=
  ∃ (x y : Nat) (row : List Char), p = (↑x, ↑y) ∧ grid[y]? = some row ∧ row[x]? = some '#'

theorem bind_eq_some {rows : List (List Char)} {x y : Nat} {c : Char} :
    (rows[y]? >>= (·[x]?)) = some c ↔ ∃ row, rows[y]? = some row ∧ row[x]? = some c := by
  cases hy : rows[y]? with
  | none =>
    constructor
    · intro h; cases h
    · rintro ⟨_, h, _⟩; cases h
  | some row =>
    constructor
    · intro h; exact ⟨row, rfl, h⟩
    · rintro ⟨r, hr, h⟩; cases hr; exact h

theorem isTree_iff {rows : List (List Char)} {q : Pos} : isTree rows q ↔ Tree rows q := by
  constructor
  · rintro ⟨x, y, row, rfl, hrow, hx⟩
    exact ⟨x, y, rfl, bind_eq_some.2 ⟨row, hrow, hx⟩⟩
  · rintro ⟨x, y, rfl, h⟩
    obtain ⟨row, hrow, hx⟩ := bind_eq_some.1 h
    exact ⟨x, y, row, rfl, hrow, hx⟩

/-! ### The theorems of `Spec.lean`, unfolded -/

theorem treesT (input : String) (rows : List (List Char))
    (hp : input.toList = (rows.map (· ++ ['\n'])).flatten)
    (hr : ∀ r ∈ rows, ∀ r' ∈ rows, r.length = r'.length)
    (hc : ∀ r ∈ rows, ∀ c ∈ r, c = '#' ∨ c = '.') :
    (∀ x y : Nat, isTree rows ((x : Int), (y : Int)) ↔ x < (Grid.ofString input).w ∧
      y < (Grid.ofString input).h ∧ (Grid.ofString input).cell x y = true) ∧
      (∀ q, isTree rows q → ∃ x y : Nat, q = ((x : Int), (y : Int))) :=
  ⟨fun x y => isTree_iff.trans (tree_iff input rows hp hr hc x y), fun _ h => by
    obtain ⟨x, y, e, -⟩ := isTree_iff.1 h; exact ⟨x, y, e⟩⟩

theorem part1_tours (input : String) (rows : List (List Char))
    (hp : input.toList = (rows.map (· ++ ['\n'])).flatten)
    (hr : ∀ r ∈ rows, ∀ r' ∈ rows, r.length = r'.length)
    (hc : ∀ r ∈ rows, ∀ c ∈ r, c = '#' ∨ c = '.') :
    ∃ squares : List (Pos × Pos × Pos × Pos), squares.Nodup ∧ squares.length = 8 * part1 input ∧
      ∀ a b c d, (a, b, c, d) ∈ squares ↔
        (∀ q ∈ [a, b, c, d], isTree rows q) ∧ isSquare a b c d ∧ (a.1 = b.1 ∨ a.2 = b.2) := by
  obtain ⟨hT, hTnat⟩ := treesT input rows hp hr hc
  have : part1 input = (canonList (Grid.ofString input) fun _ _ => 0).length := by
    rw [part1, count_eq, List.countP_eq_length_filter, canonList, List.length_map]
  rw [this]
  refine count_squares (isTree rows)
    (fun u => isSquare u.1 u.2.1 u.2.2.1 u.2.2.2 ∧ (u.1.1 = u.2.1.1 ∨ u.1.2 = u.2.1.2))
    (fun t => t.2.2 = 0)
    (fun ⟨⟨_, _⟩, _, _⟩ ha _ hC _ hu => ⟨(cyc_square ha hu).1, (cyc_square ha hu).2 hC⟩)
    (fun ⟨_, _, _, _⟩ ⟨h, hal⟩ => by
      obtain ⟨t, ha, hb, hb0, hu⟩ := square_canon h
      exact ⟨t, ha, hb, hb0 hal, hu⟩)
    _ (nodup_canonList _ _) fun t => ?_
  rw [mem_canonList _ _ (isTree rows) hT hTnat (fun _ _ => Nat.zero_le _)]
  constructor
  · rintro ⟨h, hb⟩; exact ⟨h, by have := h.2.1; omega⟩
  · rintro ⟨h, hb⟩; exact ⟨h, by omega⟩

theorem part2_tours (input : String) (rows : List (List Char))
    (hp : input.toList = (rows.map (· ++ ['\n'])).flatten)
    (hr : ∀ r ∈ rows, ∀ r' ∈ rows, r.length = r'.length)
    (hc : ∀ r ∈ rows, ∀ c ∈ r, c = '#' ∨ c = '.') :
    ∃ squares : List (Pos × Pos × Pos × Pos), squares.Nodup ∧ squares.length = 8 * part2 input ∧
      ∀ a b c d, (a, b, c, d) ∈ squares ↔
        (∀ q ∈ [a, b, c, d], isTree rows q) ∧ isSquare a b c d := by
  obtain ⟨hT, hTnat⟩ := treesT input rows hp hr hc
  let g := Grid.ofString input
  have : part2 input = (canonList g fun x y => min x (g.h - 1 - y)).length := by
    rw [part2, count_eq, List.countP_eq_length_filter, canonList, List.length_map]
  rw [this]
  refine count_squares (isTree rows) (fun u => isSquare u.1 u.2.1 u.2.2.1 u.2.2.2)
    (fun _ => True) (fun ⟨⟨_, _⟩, _, _⟩ ha _ _ _ hu => (cyc_square ha hu).1)
    (fun ⟨_, _, _, _⟩ h => by
      obtain ⟨t, ha, hb, -, hu⟩ := square_canon h
      exact ⟨t, ha, hb, trivial, hu⟩)
    _ (nodup_canonList _ _) fun t => ?_
  rw [mem_canonList _ _ (isTree rows) hT hTnat (fun _ _ => Nat.min_le_left _ _)]
  constructor
  · rintro ⟨h, -⟩; exact ⟨h, trivial⟩
  · rintro ⟨h, -⟩; exact ⟨h, canon_bounds g _ hT hTnat t h⟩

/-! ### Counting the picks -/

theorem mem_picks {l : List Pos} {a b c d : Pos} :
    (a, b, c, d) ∈ picks l ↔ ∀ q ∈ [a, b, c, d], q ∈ l := by
  simp only [picks, List.mem_flatMap, List.mem_map, Prod.mk.injEq, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  constructor
  · rintro ⟨a', ha, b', hb, c', hc, d', hd, rfl, rfl, rfl, rfl⟩; exact ⟨ha, hb, hc, hd⟩
  · rintro ⟨ha, hb, hc, hd⟩; exact ⟨a, ha, b, hb, c, hc, d, hd, rfl, rfl, rfl, rfl⟩

theorem nodup_picks {l : List Pos} (hl : l.Nodup) : (picks l).Nodup := by
  unfold picks
  refine nodup_flatMap (·.1) hl (fun a _ => nodup_flatMap (·.2.1) hl (fun b _ =>
    nodup_flatMap (·.2.2.1) hl (fun c _ => ?_) ?_) ?_) ?_
  · exact List.pairwise_map.2 (hl.imp fun hne he => hne (by
      simp only [Prod.mk.injEq] at he; exact he.2.2.2))
  all_goals
    intro _ _ _ hz
    simp only [List.mem_flatMap, List.mem_map] at hz
    grind

/-- The picks of `l` that satisfy `P` are as many as the members of a list without repetitions
of exactly them. -/
theorem countP_picks (l : List Pos) (hl : l.Nodup) (P : Pos × Pos × Pos × Pos → Bool)
    (S : List (Pos × Pos × Pos × Pos)) (hS : S.Nodup)
    (hm : ∀ a b c d, (a, b, c, d) ∈ S ↔ (∀ q ∈ [a, b, c, d], q ∈ l) ∧ P (a, b, c, d)) :
    (picks l).countP P = S.length := by
  rw [List.countP_eq_length_filter]
  refine ((List.perm_ext_iff_of_nodup ((nodup_picks hl).filter P) hS).2 fun ⟨a, b, c, d⟩ => ?_).length_eq
  rw [List.mem_filter, mem_picks, hm]

theorem part1_picks (input : String) (rows : List (List Char))
    (hp : input.toList = (rows.map (· ++ ['\n'])).flatten)
    (hr : ∀ r ∈ rows, ∀ r' ∈ rows, r.length = r'.length)
    (hc : ∀ r ∈ rows, ∀ c ∈ r, c = '#' ∨ c = '.') :
    ∀ trees : List Pos, trees.Nodup → (∀ p, p ∈ trees ↔ isTree rows p) →
      (picks trees).countP (fun (a, b, c, d) => isSquare a b c d ∧ (a.1 = b.1 ∨ a.2 = b.2)) =
        8 * part1 input := by
  intro trees hn ht
  obtain ⟨S, hS, hlen, hm⟩ := part1_tours input rows hp hr hc
  rw [← hlen]
  exact countP_picks trees hn _ S hS fun a b c d => by simp only [hm, ht, decide_eq_true_eq]

theorem part2_picks (input : String) (rows : List (List Char))
    (hp : input.toList = (rows.map (· ++ ['\n'])).flatten)
    (hr : ∀ r ∈ rows, ∀ r' ∈ rows, r.length = r'.length)
    (hc : ∀ r ∈ rows, ∀ c ∈ r, c = '#' ∨ c = '.') :
    ∀ trees : List Pos, trees.Nodup → (∀ p, p ∈ trees ↔ isTree rows p) →
      (picks trees).countP (fun (a, b, c, d) => isSquare a b c d) = 8 * part2 input := by
  intro trees hn ht
  obtain ⟨S, hS, hlen, hm⟩ := part2_tours input rows hp hr hc
  rw [← hlen]
  exact countP_picks trees hn _ S hS fun a b c d => by simp only [hm, ht, decide_eq_true_eq]

theorem pairwise_zipIdx {α : Type} :
    ∀ (l : List α) (k : Nat), (l.zipIdx k).Pairwise fun a b => a.2 < b.2
  | [], _ => List.Pairwise.nil
  | a :: l, k => by
    rw [List.zipIdx_cons]
    refine List.Pairwise.cons (fun b hb => ?_) (pairwise_zipIdx l (k + 1))
    have := List.le_snd_of_mem_zipIdx hb
    simp only at this ⊢; omega

theorem mem_ite_tree {c : Char} {q p : Pos} : p ∈ (if c = '#' then [q] else []) ↔ c = '#' ∧ p = q := by
  split <;> simp [*]

theorem mem_trees {grid : List (List Char)} {p : Pos} : p ∈ trees grid ↔ isTree grid p := by
  simp only [trees, List.mem_flatMap, mem_ite_tree]
  constructor
  · rintro ⟨⟨row, y⟩, hrow, ⟨c, x⟩, hc, rfl, rfl⟩
    exact ⟨x, y, row, rfl, List.mem_zipIdx_iff_getElem?.1 hrow, List.mem_zipIdx_iff_getElem?.1 hc⟩
  · rintro ⟨x, y, row, rfl, hrow, hx⟩
    exact ⟨(row, y), List.mem_zipIdx_iff_getElem?.2 hrow, ('#', x),
      List.mem_zipIdx_iff_getElem?.2 hx, rfl, rfl⟩

theorem nodup_trees (grid : List (List Char)) : (trees grid).Nodup := by
  refine List.pairwise_flatMap.2 ⟨fun ⟨row, y⟩ _ => List.pairwise_flatMap.2 ⟨fun ⟨c, x⟩ _ => ?_, ?_⟩, ?_⟩
  · dsimp only; split <;> simp
  · refine (pairwise_zipIdx row 0).imp fun {a b} hab p hp q hq hpq => ?_
    simp only [mem_ite_tree] at hp hq
    obtain ⟨-, rfl⟩ := hp
    obtain ⟨-, rfl⟩ := hq
    simp only [Prod.mk.injEq] at hpq
    omega
  · refine (pairwise_zipIdx grid 0).imp fun {a b} hab p hp q hq hpq => ?_
    simp only [List.mem_flatMap, mem_ite_tree] at hp hq
    obtain ⟨_, _, -, rfl⟩ := hp
    obtain ⟨_, _, -, rfl⟩ := hq
    simp only [Prod.mk.injEq] at hpq
    omega

theorem part1_ok (input : String) (rows : List (List Char))
    (hp : input.toList = (rows.map (· ++ ['\n'])).flatten)
    (hr : ∀ r ∈ rows, ∀ r' ∈ rows, r.length = r'.length)
    (hc : ∀ r ∈ rows, ∀ c ∈ r, c = '#' ∨ c = '.') :
    (picks (trees rows)).countP (fun (a, b, c, d) => isSquare a b c d ∧ (a.1 = b.1 ∨ a.2 = b.2)) =
      8 * part1 input :=
  part1_picks input rows hp hr hc _ (nodup_trees rows) fun _ => mem_trees

theorem part2_ok (input : String) (rows : List (List Char))
    (hp : input.toList = (rows.map (· ++ ['\n'])).flatten)
    (hr : ∀ r ∈ rows, ∀ r' ∈ rows, r.length = r'.length)
    (hc : ∀ r ∈ rows, ∀ c ∈ r, c = '#' ∨ c = '.') :
    (picks (trees rows)).countP (fun (a, b, c, d) => isSquare a b c d) = 8 * part2 input :=
  part2_picks input rows hp hr hc _ (nodup_trees rows) fun _ => mem_trees

set_option hygiene false in
/-- Closes the goal of `Spec.part1_correct` / `Spec.part2_correct` from the unfolded theorem
`p` (`part1_ok` / `part2_ok`): this is all the glue between the two files, kept here so that
`Spec.lean` has nothing to show but statements. It unpacks `InputSpec` (`h`) and packs what
`p` proves into `PartNSpec`: the definitions are the same terms on both sides. -/
macro "from_proofs " p:term : tactic =>
  `(tactic| (
    obtain ⟨hp, hr, hc⟩ := h
    exact ⟨$p input _ hp hr hc⟩))

end Aoc.Y2026.Day03.Proofs

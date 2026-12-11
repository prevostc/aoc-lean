import Aoc.Y2026.Day11.Proofs.Parse
import Aoc.Y2026.Day11.Proofs.Sets

/-! Both parts are right.

All values stay within `3 * R` of zero, where `R = 2026 + Σ |x|`, and the bias is `4 * R`: so
no subtraction on naturals is ever truncated. -/

namespace Aoc.Y2026.Day11.Proofs
open Aoc.Y2026.Day11

/-! ## The program, on integers -/

def Ins.runs (i : Ins) (a : Int) : Bool :=
  match i.kind with
  | .always => true
  | .less => decide (a < i.y)
  | .greater => decide (i.y < a)

def Ins.exec (a : Int) (i : Ins) : Int :=
  if i.runs a then (match i.flip with | false => a + i.x | true => i.x - a) else a

/-- The total size of the constants: how far the program can move a value. -/
def weight : List Ins → Nat
  | [] => 0
  | i :: r => i.x.natAbs + weight r

theorem weight_append (l r : List Ins) : weight (l ++ r) = weight l + weight r := by
  induction l with
  | nil => simp [weight]
  | cons i l ih =>
    simp only [List.cons_append, weight, ih]
    omega

theorem exec_near (i : Ins) (a : Int) :
    (i.exec a).natAbs ≤ a.natAbs + i.x.natAbs ∧ a.natAbs ≤ (i.exec a).natAbs + i.x.natAbs := by
  unfold Ins.exec
  split
  · split <;> omega
  · omega

/-- A value that ends at `b` started close to it. -/
theorem start_near (l : List Ins) : ∀ a : Int, a.natAbs ≤ (l.foldl Ins.exec a).natAbs + weight l := by
  induction l with
  | nil => simp [weight]
  | cons i l ih =>
    intro a
    have h1 := ih (i.exec a)
    have h2 := (exec_near i a).2
    simp only [List.foldl_cons, weight]
    omega

theorem line_x (i : Ins) : i.line.x = i.x.natAbs := by
  unfold Ins.line
  cases i.kind <;> rfl

theorem reach_eq (prog : List Ins) : reach (prog.map Ins.line) = 2026 + weight prog := by
  have key : ∀ (l : List Ins) (n : Nat),
      (l.map Ins.line).foldl (fun r l => r + l.x) n = n + weight l := by
    intro l
    induction l with
    | nil => simp [weight]
    | cons i l ih =>
      intro n
      simp only [List.map_cons, List.foldl_cons, ih, line_x, weight]
      omega
  exact key prog 2026

/-! ## The biased instructions -/

/-- The instruction `i`, compiled with the bias for `R`. -/
def op (R : Nat) (i : Ins) : Op := compile (4 * R) i.line

theorem op_flip (R : Nat) (i : Ins) : (op R i).flip = i.flip := by
  unfold op compile Ins.line
  cases i.kind <;> rfl

theorem op_k (R : Nat) (i : Ins) (small : i.x.natAbs ≤ R) :
    ((op R i).k : Int) = (if i.flip then 8 * (R : Int) else 4 * (R : Int)) + i.x := by
  have e : (op R i).k = if decide (i.x < 0)
      then (if i.flip then 2 * (4 * R) else 4 * R) - i.x.natAbs
      else (if i.flip then 2 * (4 * R) else 4 * R) + i.x.natAbs := by
    unfold op compile Ins.line
    cases i.kind <;> rfl
  rw [e]
  by_cases neg : i.x < 0 <;> cases i.flip <;>
    simp only [neg, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true] <;> omega

theorem op_runs (R : Nat) (i : Ins) (a : Int) (v : Nat) (pos : 1 ≤ v)
    (e : (v : Int) = a + 4 * (R : Int)) : (op R i).runs v = i.runs a := by
  unfold op compile Ins.line Ins.runs Op.runs
  cases i.kind with
  | always => simp
  | less =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply decide_eq_decide.2
    by_cases neg : i.y < 0 <;> simp only [neg, decide_true, decide_false, ↓reduceIte,
      Bool.false_eq_true] <;> omega
  | greater =>
    simp only [↓reduceIte]
    apply decide_eq_decide.2
    by_cases neg : i.y < 0 <;> simp only [neg, decide_true, decide_false, ↓reduceIte,
      Bool.false_eq_true] <;> omega

/-- One biased instruction does what the instruction does. -/
theorem apply_eq (R : Nat) (hR : 1 ≤ R) (i : Ins) (small : i.x.natAbs ≤ R) (a : Int) (v : Nat)
    (near : a.natAbs ≤ 3 * R) (e : (v : Int) = a + 4 * (R : Int)) :
    (((op R i).apply (4 * R) v : Nat) : Int) = i.exec a + 4 * (R : Int) := by
  unfold Op.apply Ins.exec
  rw [op_runs R i a v (by omega) e]
  split
  · unfold Op.move
    rw [op_flip]
    have k := op_k R i small
    cases hf : i.flip <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at k ⊢ <;> omega
  · exact e

theorem foldl_eq (R : Nat) (hR : 1 ≤ R) : ∀ (l : List Ins) (a : Int) (v : Nat),
    weight l ≤ R → a.natAbs + weight l ≤ 3 * R → (v : Int) = a + 4 * (R : Int) →
    (((l.map (op R)).foldl (fun v o => o.apply (4 * R) v) v : Nat) : Int)
        = l.foldl Ins.exec a + 4 * (R : Int) ∧
      (l.foldl Ins.exec a).natAbs ≤ a.natAbs + weight l
  | [], a, v, _, _, e => by simpa [weight] using e
  | i :: l, a, v, small, near, e => by
    simp only [weight] at small near ⊢
    have one := apply_eq R hR i (by omega) a v (by omega) e
    have close := (exec_near i a).1
    obtain ⟨value, bound⟩ := foldl_eq R hR l (i.exec a) _ (by omega) (by omega) one
    simp only [List.map_cons, List.foldl_cons]
    exact ⟨value, by omega⟩

/-! ## Part 1 -/

theorem part1_ok (input : String) (prog : List Ins)
    (h : (input.splitOn "\n").filter (fun s => decide (s ≠ "")) = prog.map Ins.text) :
    part1 input = prog.foldl Ins.exec 2026 := by
  unfold part1
  simp only [parse_eq input prog h, reach_eq, biasOf]
  generalize hR : 2026 + weight prog = R
  have e : (prog.map Ins.line).foldl (fun v l => (compile (4 * R) l).apply (4 * R) v) (4 * R + 2026)
      = (prog.map (op R)).foldl (fun v o => o.apply (4 * R) v) (4 * R + 2026) := by
    rw [List.foldl_map, List.foldl_map]
    rfl
  have := (foldl_eq R (by omega) prog 2026 (4 * R + 2026) (by omega) (by omega) (by omega)).1
  rw [e, this]
  omega

/-! ## Going backwards -/

/-- A set whose boundaries are within `r` of the bias. -/
structure Near (R r : Nat) (c : List Nat) : Prop where
  good : Good c
  bounds : ∀ x ∈ c, 4 * R - r ≤ x ∧ x ≤ 4 * R + r + 1

theorem map_get (s : Array Nat) :
    (List.range' 0 s.size).map (fun i => s[i]!) = s.toList := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have : i < s.size := by simpa using h2
    simp [this]

theorem map_get_reverse (s : Array Nat) :
    (List.range' 0 s.size).map (fun i => s[s.size - 1 - i]!) = s.toList.reverse := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have : i < s.size := by simpa using h2
    have : s.size - 1 - i < s.size := by omega
    simp [this]

/-- The boundaries of the set of values that `o` moves into `s`. -/
def pulledList (B : Nat) (o : Op) (s : List Nat) : List Nat :=
  (if o.flip then s.reverse else s).map (o.pull B)

theorem map_pulled (B : Nat) (o : Op) (s : Array Nat) :
    (List.range' 0 s.size).map (o.pulled B s) = pulledList B o s.toList := by
  unfold pulledList
  cases h : o.flip
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← map_get s, List.map_map]
    apply List.map_congr_left
    intro i _
    simp [Op.pulled, h]
  · simp only [↓reduceIte]
    rw [← map_get_reverse s, List.map_map]
    apply List.map_congr_left
    intro i _
    simp [Op.pulled, h]

theorem pulled_near (R r : Nat) (i : Ins) (s : List Nat) (hs : Near R r s)
    (room : r + i.x.natAbs ≤ R) :
    Near R (r + i.x.natAbs) (pulledList (4 * R) (op R i) s) ∧
    ∀ v, R ≤ v → v ≤ 7 * R →
      mem (pulledList (4 * R) (op R i) s) v = mem s ((op R i).move (4 * R) v) := by
  have k := op_k R i (by omega)
  unfold pulledList Op.pull Op.move
  rw [op_flip]
  cases hf : i.flip <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at k ⊢
  · refine ⟨⟨⟨?_, by simpa using hs.good.even⟩, ?_⟩, ?_⟩
    · rw [List.pairwise_map]
      refine hs.good.sorted.imp_of_mem fun {a b} ha hb lt => ?_
      have := hs.bounds a ha
      omega
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      have := hs.bounds x hx
      omega
    · intro v lo hi
      unfold mem
      rw [List.countP_map]
      congr 2
      apply List.countP_congr
      intro x hx
      have := hs.bounds x hx
      simp only [Function.comp, decide_eq_true_eq]
      omega
  · refine ⟨⟨⟨?_, by simpa using hs.good.even⟩, ?_⟩, ?_⟩
    · rw [List.pairwise_map, List.pairwise_reverse]
      refine hs.good.sorted.imp_of_mem fun {a b} ha hb lt => ?_
      have := hs.bounds a ha
      have := hs.bounds b hb
      omega
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      have := hs.bounds x (List.mem_reverse.1 hx)
      omega
    · intro v lo hi
      unfold mem
      rw [List.countP_map, List.countP_reverse]
      -- the boundaries now counted are exactly those not counted before
      have other : s.countP ((fun x => decide (x ≤ v)) ∘ fun x => (op R i).k + 1 - x)
          = s.countP (fun x => !decide (x ≤ (op R i).k - v)) := by
        apply List.countP_congr
        intro x hx
        have := hs.bounds x hx
        simp only [Function.comp, decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true,
          decide_eq_false_iff_not]
        omega
      have both := List.length_eq_countP_add_countP (fun x => decide (x ≤ (op R i).k - v)) (l := s)
      have neg : s.countP (fun x => decide ¬(decide (x ≤ (op R i).k - v)) = true)
          = s.countP (fun x => !decide (x ≤ (op R i).k - v)) := by
        apply List.countP_congr
        intro x _
        simp
      rw [neg] at both
      rw [other]
      have even := hs.good.even
      congr 1
      omega

/-- `undo` gives the values sent into the set. -/
theorem undo_near (R r : Nat) (i : Ins) (s : Array Nat) (hs : Near R r s.toList)
    (room : r + i.x.natAbs ≤ R) :
    Near R (r + i.x.natAbs) (undo (4 * R) s (op R i)).toList ∧
    ∀ v, R ≤ v → v ≤ 7 * R →
      mem (undo (4 * R) s (op R i)).toList v = mem s.toList ((op R i).apply (4 * R) v) := by
  obtain ⟨hp, moved⟩ := pulled_near R r i s.toList hs room
  have hs' : Near R (r + i.x.natAbs) s.toList :=
    ⟨hs.good, fun x hx => by have := hs.bounds x hx; omega⟩
  have sorted1 : ((List.range' 0 s.size).map (fun j => s[j]!)).Pairwise (· < ·) := by
    rw [map_get]
    exact hs.good.sorted
  have sorted2 : ((List.range' 0 s.size).map ((op R i).pulled (4 * R) s)).Pairwise (· < ·) := by
    rw [map_pulled]
    exact hp.good.sorted
  unfold undo Op.apply Op.runs
  cases ha : (op R i).above
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [glue_toList _ _ _ _ sorted2 sorted1, map_pulled, map_get]
    refine ⟨⟨splice_good _ _ _ hp.good hs'.good,
      splice_bounds _ _ _ _ _ hp.good hs'.good hp.bounds hs'.bounds⟩, fun v lo hi => ?_⟩
    rw [mem_splice]
    by_cases lt : v < (op R i).t
    · simp only [lt, ↓reduceIte, decide_true]
      exact moved v lo hi
    · simp only [lt, ↓reduceIte, decide_false, Bool.false_eq_true]
  · simp only [↓reduceIte]
    rw [glue_toList _ _ _ _ sorted1 sorted2, map_pulled, map_get]
    refine ⟨⟨splice_good _ _ _ hs'.good hp.good,
      splice_bounds _ _ _ _ _ hs'.good hp.good hs'.bounds hp.bounds⟩, fun v lo hi => ?_⟩
    rw [mem_splice]
    by_cases lt : v < (op R i).t
    · have : ¬ (op R i).t ≤ v := by omega
      simp only [lt, this, ↓reduceIte, decide_false, Bool.false_eq_true]
    · have : (op R i).t ≤ v := by omega
      simp only [lt, this, ↓reduceIte, decide_true]
      exact moved v lo hi

/-- Walking `l` backwards from the target gives the values that `l` sends to it. -/
theorem backward (R : Nat) (big : 2026 ≤ R) : ∀ l : List Ins, 2026 + weight l ≤ R →
    let s := (l.map (op R)).foldr (fun o s => undo (4 * R) s o)
      #[4 * R + 2026, 4 * R + 2026 + 1]
    Near R (2026 + weight l) s.toList ∧
    ∀ v, R + (2026 + weight l) ≤ v → v + (2026 + weight l) ≤ 7 * R →
      mem s.toList v
        = decide ((l.map (op R)).foldl (fun v o => o.apply (4 * R) v) v = 4 * R + 2026)
  | [], _ => by
    refine ⟨⟨⟨by simp, by simp⟩, ?_⟩, fun v _ _ => ?_⟩
    · intro x hx
      simp [weight] at hx ⊢
      omega
    · simp only [List.map_nil, List.foldr_nil, List.foldl_nil, mem, List.countP_cons,
        List.countP_nil, decide_eq_true_eq, Nat.zero_add]
      rw [Bool.eq_iff_iff]
      simp only [beq_iff_eq, decide_eq_true_eq]
      split <;> split <;> omega
  | i :: l, room => by
    simp only [weight] at room ⊢
    obtain ⟨near, members⟩ := backward R big l (by omega)
    obtain ⟨near', members'⟩ := undo_near R _ i _ near (by omega)
    simp only [List.map_cons, List.foldr_cons, List.foldl_cons]
    refine ⟨?_, fun v lo hi => ?_⟩
    · rw [show 2026 + (i.x.natAbs + weight l) = 2026 + weight l + i.x.natAbs by omega]
      exact near'
    · rw [members' v (by omega) (by omega)]
      have step := apply_eq R (by omega) i (by omega) ((v : Int) - 4 * R) v (by omega) (by omega)
      have close := (exec_near i ((v : Int) - 4 * R)).1
      exact members _ (by omega) (by omega)

/-! ## Going forwards -/

theorem map_sub (k a n : Nat) (h : a + n ≤ k + 1) :
    (List.range' a n).map (fun v => k - v) = (List.range' (k + 1 - (a + n)) n).reverse := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have : i < n := by simpa using h1
    simp only [List.getElem_map, List.getElem_range', List.getElem_reverse, List.length_range']
    omega

theorem map_add (k B a n : Nat) (h : B ≤ a + k) :
    (List.range' a n).map (fun v => v + k - B) = List.range' (a + k - B) n := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range']
    omega

theorem countP_cut (p : Nat → Bool) (lo mid hi : Nat) (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    (List.range' lo (hi - lo)).countP p
      = (List.range' lo (mid - lo)).countP p + (List.range' mid (hi - mid)).countP p := by
  rw [← List.countP_append]
  have := List.range'_append_1 (s := lo) (m := mid - lo) (n := hi - mid)
  rw [show lo + (mid - lo) = mid by omega] at this
  rw [this, show mid - lo + (hi - mid) = hi - lo by omega]

/-- `count` counts the starting values in `[lo, hi)`, all within `d` of the bias, that the
instructions `l` send into the set. -/
theorem count_eq (R : Nat) (s sums0 : Array Nat) (empty : sums0.size = 0) (good : Good s.toList) :
    ∀ (l : List Ins) (d lo hi : Nat), d + weight l ≤ 3 * R → weight l ≤ R →
      4 * R ≤ lo + d → hi ≤ 4 * R + d + 1 →
      count (4 * R) s (prefixSums s 0 0 sums0) (l.map (op R)) lo hi
        = (List.range' lo (hi - lo)).countP (fun v =>
            mem s.toList ((l.map (op R)).foldl (fun v o => o.apply (4 * R) v) v))
  | [], d, lo, hi, _, _, _, _ => by
    simp only [List.map_nil, count, List.foldl_nil]
    split
    · rw [below_eq s sums0 empty good, below_eq s sums0 empty good,
        countP_mem_interval _ good lo hi (by omega)]
    · rw [show hi - lo = 0 by omega]
      rfl
  | i :: l, d, lo, hi, far, small, low, high => by
    simp only [weight] at far small
    have ih := count_eq R s sums0 empty good l (d + i.x.natAbs)
    simp only [List.map_cons, count, List.foldl_cons]
    by_cases nonempty : lo < hi
    case neg =>
      rw [ite_eq_right nonempty, show hi - lo = 0 by omega]
      rfl
    rw [ite_eq_left nonempty]
    generalize hmid : max lo (min (op R i).t hi) = mid
    have m1 : lo ≤ mid := by omega
    have m2 : mid ≤ hi := by omega
    generalize ha : (if (op R i).above = true then mid else lo) = a
    generalize hb : (if (op R i).above = true then hi else mid) = b
    generalize hc : (if (op R i).above = true then lo else mid) = c
    generalize he : (if (op R i).above = true then mid else hi) = e
    -- both pieces are inside `[lo, hi)`, and the instruction runs on the first one only
    have ranIn : lo ≤ a ∧ b ≤ hi := by
      cases h : (op R i).above <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at ha hb <;> omega
    have skipIn : lo ≤ c ∧ e ≤ hi := by
      cases h : (op R i).above <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at hc he <;> omega
    have runs : ∀ v ∈ List.range' a (b - a),
        (op R i).apply (4 * R) v = (op R i).move (4 * R) v := by
      intro v hv
      rw [List.mem_range'_1] at hv
      unfold Op.apply Op.runs
      cases h : (op R i).above <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at ha hb ⊢
      · have : v < (op R i).t := by omega
        simp [this]
      · have : (op R i).t ≤ v := by omega
        simp [this]
    have skips : ∀ v ∈ List.range' c (e - c), (op R i).apply (4 * R) v = v := by
      intro v hv
      rw [List.mem_range'_1] at hv
      unfold Op.apply Op.runs
      cases h : (op R i).above <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at hc he ⊢
      · have : ¬ v < (op R i).t := by omega
        simp [this]
      · have : ¬ (op R i).t ≤ v := by omega
        simp [this]
    let f := fun v => mem s.toList ((l.map (op R)).foldl (fun v o => o.apply (4 * R) v) v)
    have whole : (List.range' lo (hi - lo)).countP (fun v => f ((op R i).apply (4 * R) v))
        = (List.range' a (b - a)).countP (fun v => f ((op R i).move (4 * R) v))
          + (List.range' c (e - c)).countP f := by
      have ran : (List.range' a (b - a)).countP (fun v => f ((op R i).apply (4 * R) v))
          = (List.range' a (b - a)).countP (fun v => f ((op R i).move (4 * R) v)) :=
        List.countP_congr fun v hv => by rw [runs v hv]
      have skip : (List.range' c (e - c)).countP (fun v => f ((op R i).apply (4 * R) v))
          = (List.range' c (e - c)).countP f :=
        List.countP_congr fun v hv => by rw [skips v hv]
      rw [← ran, ← skip, countP_cut _ lo mid hi m1 m2]
      cases h : (op R i).above <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at ha hb hc he <;>
        subst ha hb hc he <;> omega
    show _ = (List.range' lo (hi - lo)).countP (fun v => f ((op R i).apply (4 * R) v))
    rw [whole]
    congr 1
    · by_cases some : a < b
      case neg =>
        rw [ite_eq_right some, show b - a = 0 by omega]
        rfl
      rw [ite_eq_left some]
      have k := op_k R i (by omega)
      have move : (op R i).move (4 * R)
          = fun v => if i.flip then (op R i).k - v else v + (op R i).k - 4 * R := by
        funext v
        unfold Op.move
        rw [op_flip]
      rw [move, op_flip]
      cases hf : i.flip <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at k ⊢
      · rw [ih (a + (op R i).k - 4 * R) (b + (op R i).k - 4 * R) (by omega) (by omega)
          (by omega) (by omega)]
        have image := map_add (op R i).k (4 * R) a (b - a) (by omega)
        rw [show b + (op R i).k - 4 * R - (a + (op R i).k - 4 * R) = b - a by omega, ← image,
          List.countP_map]
        rfl
      · rw [ih ((op R i).k + 1 - b) ((op R i).k + 1 - a) (by omega) (by omega)
          (by omega) (by omega)]
        have image := map_sub (op R i).k a (b - a) (by omega)
        rw [show a + (b - a) = b by omega] at image
        rw [show (op R i).k + 1 - a - ((op R i).k + 1 - b) = b - a by omega,
          ← List.countP_reverse, ← image, List.countP_map]
        rfl
    · exact ih c e (by omega) (by omega) (by omega) (by omega)

/-! ## Part 2 -/

theorem part2_ok (input : String) (prog : List Ins)
    (h : (input.splitOn "\n").filter (fun s => decide (s ≠ "")) = prog.map Ins.text) :
    ∃ locations : List Int,
      (∀ id, id ∈ locations ↔ prog.foldl Ins.exec id = 2026) ∧
      locations.Nodup ∧
      part2 input = locations.length := by
  generalize hR : 2026 + weight prog = R
  have big : 2026 ≤ R := by omega
  let hit : Nat → Bool := fun v => decide (prog.foldl Ins.exec ((v : Int) - 4 * R) = 2026)
  let starts := List.range' (4 * R - R) (4 * R + R + 1 - (4 * R - R))
  have answer : part2 input = (starts.countP hit : Int) := by
    unfold part2
    simp only [parse_eq input prog h, reach_eq, biasOf, hR]
    have ops : (prog.map Ins.line).map (compile (4 * R)) = prog.map (op R) := by
      rw [List.map_map]
      rfl
    rw [ops, ← List.map_drop, ← List.map_take]
    have parts : weight (prog.take split) + weight (prog.drop split) = weight prog := by
      rw [← weight_append, List.take_append_drop]
    obtain ⟨near, members⟩ := backward R big (prog.drop split) (by omega)
    rw [count_eq R _ _ (by simp) near.good (prog.take split) R _ _ (by omega) (by omega)
      (by omega) (by omega)]
    show Int.ofNat _ = Int.ofNat _
    congr 1
    apply List.countP_congr
    intro v hv
    rw [List.mem_range'_1] at hv
    have first := foldl_eq R (by omega) (prog.take split) ((v : Int) - 4 * R) v
      (by omega) (by omega) (by omega)
    have all := foldl_eq R (by omega) prog ((v : Int) - 4 * R) v (by omega) (by omega) (by omega)
    obtain ⟨value, bound⟩ := first
    rw [members _ (by omega) (by omega), ← List.foldl_append, ← List.map_append,
      List.take_append_drop]
    have := all.1
    simp only [hit, decide_eq_true_eq]
    omega
  refine ⟨(starts.filter hit).map (fun v : Nat => (v : Int) - 4 * R), fun id => ?_, ?_, ?_⟩
  · rw [List.mem_map]
    constructor
    · rintro ⟨v, hv, rfl⟩
      simpa [hit] using (List.mem_filter.1 hv).2
    · intro reaches
      have close := start_near prog id
      rw [reaches] at close
      refine ⟨(id + 4 * R).toNat, List.mem_filter.2 ⟨?_, ?_⟩, by omega⟩
      · simp only [starts, List.mem_range'_1]
        omega
      · have : (((id + 4 * R).toNat : Nat) : Int) - 4 * R = id := by omega
        simp only [hit, this, reaches, decide_true]
  · refine List.pairwise_map.2 ?_
    have distinct : (starts.filter hit).Nodup := List.Pairwise.filter _ List.nodup_range'
    exact List.Pairwise.imp (fun ne e => ne (by omega)) distinct
  · rw [answer, List.length_map, List.countP_eq_length_filter]

end Aoc.Y2026.Day11.Proofs

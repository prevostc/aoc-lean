import Aoc.Y2026.Day10.Solution

/-! `search` finds the length of a shortest path, in any graph on `0 … n - 1`, given an estimate
that drops by at most one along each edge. -/

namespace Aoc.Y2026.Day10.Proofs
open Aoc.Y2026.Day10

/-! ## Paths -/

inductive Path (E : Nat → Nat → Prop) (a : Nat) : Nat → Nat → Prop
  | nil : Path E a a 0
  | snoc {b c k} : Path E a b k → E b c → Path E a c (k + 1)

/-- `k` is the length of a shortest path from `a` to `b`. -/
structure ShortestPath (E : Nat → Nat → Prop) (a b k : Nat) : Prop where
  path : Path E a b k
  min : ∀ j, Path E a b j → k ≤ j

theorem Path.cons {E a b c k} (e : E a b) (p : Path E b c k) : Path E a c (k + 1) := by
  induction p with
  | nil => exact .snoc .nil e
  | snoc _ e' ih => exact .snoc ih e'

theorem Path.reverse {E a b k} (p : Path E a b k) : Path (fun x y => E y x) b a k := by
  induction p with
  | nil => exact .nil
  | snoc _ e ih => exact .cons e ih

theorem Path.mono {E E' : Nat → Nat → Prop} (P : Nat → Prop)
    (h : ∀ x y, P x → E x y → P y ∧ E' x y) {a b k} (ha : P a) (p : Path E a b k) :
    Path E' a b k ∧ P b := by
  induction p with
  | nil => exact ⟨.nil, ha⟩
  | snoc _ e ih =>
    have := h _ _ ih.2 e
    exact ⟨.snoc ih.1 this.2, this.1⟩

/-! ## The set of expanded states -/

def Good (n : Nat) : Seen → Prop
  | .dense ws => ws.size = n / 32 + 1
  | .sparse _ => True

theorem bit_get (w k : Nat) (hk : k < 64) :
    ((w.toUInt64 >>> k.toUInt64) &&& 1 != 0) = w.testBit k := by
  have h : ((w.toUInt64 >>> k.toUInt64) &&& 1).toNat = ((w % 2 ^ 64) >>> k) &&& 1 := by
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight]
    simp [Nat.mod_eq_of_lt (show k < 18446744073709551616 by omega), Nat.mod_eq_of_lt hk]
  have e : (w % 2 ^ 64).testBit k = w.testBit k := by
    rw [Nat.testBit_mod_two_pow]; simp [hk]
  rw [← e, Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]
  rw [Nat.and_one_is_mod] at h
  generalize hx : (w.toUInt64 >>> k.toUInt64) &&& 1 = x at h
  have : (x != 0) = decide (x.toNat ≠ 0) := by
    rw [Bool.eq_iff_iff]
    simp [← UInt64.toNat_inj]
  rw [this, h]
  rw [decide_eq_decide]
  omega

theorem bit_set (w k j : Nat) (hk : k < 64) (hj : j < 64) :
    ((w.toUInt64 ||| ((1 : UInt64) <<< k.toUInt64)).toNat).testBit j
      = (decide (j = k) || w.testBit j) := by
  have h : (w.toUInt64 ||| ((1 : UInt64) <<< k.toUInt64)).toNat
      = (w % 2 ^ 64) ||| ((1 <<< k) % 2 ^ 64) := by
    rw [UInt64.toNat_or, UInt64.toNat_shiftLeft]
    simp [Nat.mod_eq_of_lt (show k < 18446744073709551616 by omega), Nat.mod_eq_of_lt hk]
  rw [h, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.one_shiftLeft,
    Nat.testBit_two_pow]
  simp only [hj, decide_true, Bool.true_and]
  rw [Bool.or_comm]
  congr 1
  rw [decide_eq_decide]
  exact eq_comm

theorem good_empty (n : Nat) : Good n (Seen.empty n) := by
  unfold Seen.empty
  split <;> simp [Good]

theorem mem_empty (n x : Nat) : (Seen.empty n).mem x = false := by
  unfold Seen.empty
  split
  · have : (Array.replicate (n / 32 + 1) 0).getD (x / 32) 0 = 0 := by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
      split <;> rfl
    simp only [Seen.mem, this]
    rw [bit_get _ _ (by omega)]
    simp
  · simp [Seen.mem]

theorem good_insert {n s} (g : Good n s) (x : Nat) : Good n (s.insert x) := by
  cases s with
  | dense ws => simpa [Seen.insert, Good] using g
  | sparse s => trivial

theorem mem_insert {n s} (g : Good n s) {x : Nat} (hx : x < n) (y : Nat) :
    (s.insert x).mem y = (decide (y = x) || s.mem y) := by
  cases s with
  | sparse s =>
    simp only [Seen.insert, Seen.mem, Std.HashSet.contains_insert]
    congr 1
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq, decide_eq_true_eq]
    exact eq_comm
  | dense ws =>
    have hsz : x / 32 < ws.size := by
      simp only [Good] at g; omega
    simp only [Seen.insert, Seen.mem]
    rw [bit_get _ (y % 32) (by omega), bit_get _ (y % 32) (by omega)]
    by_cases hw : x / 32 = y / 32
    · have h1 : (ws.modify (x / 32) fun w =>
          (w.toUInt64 ||| ((1 : UInt64) <<< (x % 32).toUInt64)).toNat).getD (y / 32) 0
          = ((ws.getD (y / 32) 0).toUInt64 ||| ((1 : UInt64) <<< (x % 32).toUInt64)).toNat := by
        rw [← hw]
        simp only [Array.getD_eq_getD_getElem?]
        rw [Array.getElem?_eq_getElem (by simpa using hsz), Array.getElem?_eq_getElem hsz]
        simp [Array.getElem_modify]
      rw [h1, bit_set _ _ _ (by omega) (by omega)]
      congr 1
      rw [decide_eq_decide]
      omega
    · have h1 : (ws.modify (x / 32) fun w =>
          (w.toUInt64 ||| ((1 : UInt64) <<< (x % 32).toUInt64)).toNat).getD (y / 32) 0
          = ws.getD (y / 32) 0 := by
        simp [Array.getD_eq_getD_getElem?, Array.getElem?_modify, hw]
      have : y ≠ x := by intro h; subst h; exact hw rfl
      rw [h1]
      simp [this]

/-! ## The queue -/

/-- `x` is in bucket `b`. -/
def In (q : Array (Array Nat)) (b x : Nat) : Prop := x ∈ q.getD b #[]

/-- The number of entries. -/
def count (q : Array (Array Nat)) : Nat := (q.toList.map Array.size).sum

theorem sum_set (l : List Nat) (i v : Nat) (h : i < l.length) :
    (l.set i v).sum + l[i] = l.sum + v := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih =>
    cases i with
    | zero => simp; omega
    | succ i =>
      have := ih i (by simpa using h)
      simp; omega

theorem count_modify (q : Array (Array Nat)) (f : Nat) (g : Array Nat → Array Nat)
    (h : f < q.size) :
    count (q.modify f g) + q[f].size = count q + (g q[f]).size := by
  have e : (q.modify f g).toList.map Array.size
      = (q.toList.map Array.size).set f (g q[f]).size := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map, Array.toList_modify, List.getElem_modify, List.getElem_set]
      split
      · subst_vars; simp
      · simp
  unfold count
  rw [e]
  have := sum_set (q.toList.map Array.size) f (g q[f]).size (by simpa using h)
  simpa using this

theorem getD_modify (q : Array (Array Nat)) (f b : Nat) (g : Array Nat → Array Nat)
    (h : f < q.size) :
    (q.modify f g).getD b #[] = if f = b then g q[f] else q.getD b #[] := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  split
  · subst_vars; simp [h]
  · rfl

/-- `q` padded with empty buckets up to `f`. -/
def grow (q : Array (Array Nat)) (f : Nat) : Array (Array Nat) :=
  if f < q.size then q else q ++ Array.replicate (f + 1 - q.size) #[]

theorem lt_size_grow (q : Array (Array Nat)) (f : Nat) : f < (grow q f).size := by
  unfold grow
  split
  · assumption
  · simp; omega

theorem getD_grow (q : Array (Array Nat)) (f b : Nat) :
    (grow q f).getD b #[] = q.getD b #[] := by
  unfold grow
  split
  · rfl
  · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append, Array.getElem?_replicate]
    split
    · rfl
    · rw [Array.getElem?_eq_none (by omega : q.size ≤ b)]
      split <;> rfl

theorem count_grow (q : Array (Array Nat)) (f : Nat) : count (grow q f) = count q := by
  unfold grow count
  split
  · rfl
  · simp

theorem push_eq (q : Array (Array Nat)) (f s : Nat) :
    push q f s = (grow q f).modify f (·.push s) := rfl

theorem in_push (q : Array (Array Nat)) (f s b x : Nat) :
    In (push q f s) b x ↔ In q b x ∨ (b = f ∧ x = s) := by
  have hf := lt_size_grow q f
  unfold In
  rw [push_eq, getD_modify _ _ _ _ hf]
  split
  · subst b
    have : (grow q f)[f] = q.getD f #[] := by
      rw [← getD_grow q f f]
      simp [Array.getD_eq_getD_getElem?, hf]
    simp [this]
  · rename_i h
    rw [getD_grow]
    have : b ≠ f := fun e => h e.symm
    simp [this]

theorem count_push (q : Array (Array Nat)) (f s : Nat) : count (push q f s) = count q + 1 := by
  have hf := lt_size_grow q f
  have := count_modify (grow q f) f (·.push s) hf
  rw [push_eq]
  rw [count_grow] at this
  simp at this
  omega

section Neighbours
variable (est : Nat → Nat) (seen : Seen) (base : Nat)

theorem in_pushNew (q : Array (Array Nat)) (c b x : Nat) :
    In (pushNew est seen base q c) b x ↔
      In q b x ∨ (seen.mem c = false ∧ b = base + est c ∧ x = c) := by
  unfold pushNew
  split
  · simp [*]
  · rw [in_push]; simp [*]

theorem count_pushNew (q : Array (Array Nat)) (c : Nat) :
    count (pushNew est seen base q c) ≤ count q + 1 := by
  unfold pushNew
  split
  · omega
  · rw [count_push]; omega

theorem in_pushAll (cs : List Nat) (q : Array (Array Nat)) (b x : Nat) :
    In (cs.foldl (pushNew est seen base) q) b x ↔
      In q b x ∨ (x ∈ cs ∧ seen.mem x = false ∧ b = base + est x) := by
  induction cs generalizing q with
  | nil => simp
  | cons c cs ih =>
    rw [List.foldl_cons, ih, in_pushNew]
    constructor
    · rintro ((h | ⟨h1, h2, rfl⟩) | ⟨h1, h2⟩)
      · exact .inl h
      · exact .inr ⟨by simp, h1, h2⟩
      · exact .inr ⟨by simp [h1], h2⟩
    · rintro (h | ⟨h1, h2, h3⟩)
      · exact .inl (.inl h)
      · rcases List.mem_cons.1 h1 with rfl | h1
        · exact .inl (.inr ⟨h2, h3, rfl⟩)
        · exact .inr ⟨h1, h2, h3⟩

theorem count_pushAll (cs : List Nat) (q : Array (Array Nat)) :
    count (cs.foldl (pushNew est seen base) q) ≤ count q + cs.length := by
  induction cs generalizing q with
  | nil => simp
  | cons c cs ih =>
    rw [List.foldl_cons]
    have := ih (pushNew est seen base q c)
    have := count_pushNew est seen base q c
    simp; omega

end Neighbours

theorem pop_push_back {a : Array Nat} {s : Nat} (h : a.back? = some s) : a = a.pop.push s := by
  obtain ⟨l⟩ := a
  rcases List.eq_nil_or_concat l with rfl | ⟨l', x, rfl⟩
  · simp at h
  · simp at h
    subst h
    simp

theorem mem_of_back {a : Array Nat} {s : Nat} (h : a.back? = some s) : s ∈ a := by
  rw [pop_push_back h]
  exact Array.mem_push_self

theorem mem_of_pop {a : Array Nat} {x : Nat} (h : x ∈ a.pop) : x ∈ a := by
  rw [Array.mem_def, Array.toList_pop] at h
  exact Array.mem_def.2 ((List.dropLast_sublist _).subset h)

/-! ## A* -/

/-- What `search` needs of a graph, its estimate and the function that expands a state. -/
structure Graph (n : Nat) (succ : Nat → List Nat) (est : Nat → Nat)
    (expand : Seen → Nat → Nat → Array (Array Nat) → Array (Array Nat)) : Prop where
  closed : ∀ s < n, ∀ c ∈ succ s, c < n
  consistent : ∀ s < n, ∀ c ∈ succ s, est s ≤ est c + 1
  degree : ∀ s < n, (succ s).length ≤ 16
  expands : ∀ seen f s q, s < n →
    expand seen f s q = (succ s).foldl (pushNew est seen (f + 1 - est s)) q

abbrev Edge (succ : Nat → List Nat) : Nat → Nat → Prop := fun s c => c ∈ succ s

/-- The number of states below `n` not expanded yet. -/
def unseen (n : Nat) (seen : Seen) : Nat := (List.range n).countP fun x => !seen.mem x

theorem countP_remove (l : List Nat) (p : Nat → Bool) (a : Nat) (nd : l.Nodup) (ha : a ∈ l)
    (hp : p a = true) :
    l.countP (fun x => !decide (x = a) && p x) + 1 = l.countP p := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [List.nodup_cons] at nd
    by_cases h : b = a
    · subst h
      have : l.countP (fun x => !decide (x = b) && p x) = l.countP p := by
        apply List.countP_congr
        intro x hx
        have : x ≠ b := fun e => nd.1 (e ▸ hx)
        simp [this]
      simp [hp, this]
    · have ha' : a ∈ l := by
        rcases List.mem_cons.1 ha with e | e
        · exact absurd e.symm h
        · exact e
      have := ih nd.2 ha'
      simp only [List.countP_cons, h, decide_false, Bool.not_false, Bool.true_and]
      omega

theorem unseen_insert {n seen x} (g : Good n seen) (hx : x < n) (hm : seen.mem x = false) :
    unseen n (seen.insert x) + 1 = unseen n seen := by
  unfold unseen
  have e : (fun y => !(seen.insert x).mem y) = fun y => !decide (y = x) && !seen.mem y := by
    funext y
    rw [mem_insert g hx]
    simp
  rw [e]
  exact countP_remove _ (fun y => !seen.mem y) x List.nodup_range (by simpa using hx)
    (by simp [hm])

section AStar
variable {n : Nat} {succ : Nat → List Nat} {est : Nat → Nat}
  {expand : Seen → Nat → Nat → Array (Array Nat) → Array (Array Nat)} {start goal : Nat}

/-- What holds each time `astar` looks at bucket `f`. -/
structure Inv (n : Nat) (succ : Nat → List Nat) (est : Nat → Nat) (start goal : Nat)
    (f : Nat) (q : Array (Array Nat)) (seen : Seen) : Prop where
  good : Good n seen
  /-- An entry of bucket `b` was reached in `b - est x` moves. -/
  sound : ∀ b x, In q b x → x < n ∧ ∃ k, Path (Edge succ) start x k ∧ k + est x = b
  low : ∀ b x, In q b x → f ≤ b
  first : seen.mem start = true ∨ ∃ b, In q b start ∧ b ≤ est start
  /-- The neighbours of an expanded state are expanded, or waiting in a low enough bucket. -/
  next : ∀ s, s < n → seen.mem s = true → ∀ c ∈ succ s, seen.mem c = true ∨
    ∃ b, In q b c ∧ ∀ k, Path (Edge succ) start s k → b ≤ k + 1 + est c
  open_goal : seen.mem goal = false

/-- Every path ends on an expanded state, or something waiting is at least as promising. -/
theorem Inv.frontier (G : Graph n succ est expand) (hs : start < n) {f q seen}
    (I : Inv n succ est start goal f q seen) {x k} (p : Path (Edge succ) start x k) :
    x < n ∧ (seen.mem x = true ∨ ∃ b y, In q b y ∧ b ≤ k + est x) := by
  induction p with
  | nil =>
    refine ⟨hs, ?_⟩
    rcases I.first with h | ⟨b, h, hb⟩
    · exact .inl h
    · exact .inr ⟨b, start, h, by omega⟩
  | @snoc y c k p e ih =>
    obtain ⟨hy, ih⟩ := ih
    refine ⟨G.closed y hy c e, ?_⟩
    rcases ih with h | ⟨b, z, h, hb⟩
    · rcases I.next y hy h c e with h | ⟨b, h, hb⟩
      · exact .inl h
      · exact .inr ⟨b, c, h, hb k p⟩
    · have := G.consistent y hy c e
      exact .inr ⟨b, z, h, by omega⟩

theorem astar_spec (G : Graph n succ est expand) (hs : start < n) (hg : est goal = 0)
    (reach : ∃ k, Path (Edge succ) start goal k) (fuel f : Nat) (q : Array (Array Nat))
    (seen : Seen) (I : Inv n succ est start goal f q seen)
    (hfuel : 16 * unseen n seen + count q ≤ fuel) :
    ∃ L, astar expand goal fuel f q seen = some L ∧ ShortestPath (Edge succ) start goal L := by
  induction fuel, f, q, seen using astar.induct (expand := expand) (goal := goal) with
  | case1 fuel f q seen h hnone ih =>
    rw [astar]
    simp only [h, ↓reduceDIte, hnone]
    have hempty : ∀ x, ¬ In q f x := by
      intro x hx
      have : q[f] = #[] := by simpa using hnone
      simp [In, Array.getD_eq_getD_getElem?, h, this] at hx
    refine ih { I with low := ?_ } hfuel
    intro b x hx
    have := I.low b x hx
    have : b ≠ f := fun e => hempty x (e ▸ hx)
    omega
  | case2 f q seen h s hsome =>
    exfalso
    have : 0 < q[f].size := by
      rcases Nat.eq_zero_or_pos q[f].size with h0 | h0
      · have : q[f] = #[] := Array.eq_empty_of_size_eq_zero h0
        simp [this] at hsome
      · exact h0
    have := count_modify q f (fun _ => #[]) h
    simp at this
    omega
  | case3 f q seen h s hsome fuel q' hmem ih =>
    rw [astar]
    simp only [h, ↓reduceDIte, hsome]
    simp only [hmem, ↓reduceIte]
    have hq : q[f] = q[f].pop.push s := pop_push_back hsome
    have sub : ∀ b x, In q' b x → In q b x := by
      intro b x hx
      simp only [In, q', getD_modify _ _ _ _ h] at hx
      split at hx
      · subst b
        have : q.getD f #[] = q[f] := by simp [Array.getD_eq_getD_getElem?, h]
        rw [In, this]
        exact mem_of_pop hx
      · exact hx
    have keep : ∀ b x, In q b x → In q' b x ∨ x = s := by
      intro b x hx
      simp only [In, q', getD_modify _ _ _ _ h]
      split
      · subst b
        have e : q.getD f #[] = q[f] := by simp [Array.getD_eq_getD_getElem?, h]
        rw [In, e, hq, Array.mem_push] at hx
        exact hx
      · exact .inl hx
    have hcount : count q' + 1 = count q := by
      have := count_modify q f Array.pop h
      have hsz : q[f].size = q[f].pop.size + 1 := by
        have := congrArg Array.size hq
        simpa using this
      simp only [q']
      omega
    refine ih ?_ (by omega)
    refine
      { good := I.good
        sound := fun b x hx => I.sound b x (sub b x hx)
        low := fun b x hx => I.low b x (sub b x hx)
        first := ?_
        next := ?_
        open_goal := I.open_goal }
    · rcases I.first with h1 | ⟨b, h1, hb⟩
      · exact .inl h1
      · rcases keep b start h1 with h2 | h2
        · exact .inr ⟨b, h2, hb⟩
        · exact .inl (h2 ▸ hmem)
    · intro t ht htm c hc
      rcases I.next t ht htm c hc with h1 | ⟨b, h1, hb⟩
      · exact .inl h1
      · rcases keep b c h1 with h2 | h2
        · exact .inr ⟨b, h2, hb⟩
        · exact .inl (h2 ▸ hmem)
  | case4 f q seen h fuel hsome hmem =>
    rw [astar]
    simp only [h, ↓reduceDIte, hsome]
    simp only [hmem, Bool.false_eq_true, ↓reduceIte]
    refine ⟨f, rfl, ?_⟩
    have hin : In q f goal := by
      have e : q.getD f #[] = q[f] := by simp [Array.getD_eq_getD_getElem?, h]
      rw [In, e]
      exact mem_of_back hsome
    obtain ⟨_, k, p, hk⟩ := I.sound f goal hin
    have : k = f := by omega
    refine ⟨this ▸ p, fun j pj => ?_⟩
    rcases (I.frontier G hs pj).2 with h1 | ⟨b, y, h1, hb⟩
    · rw [I.open_goal] at h1; cases h1
    · have := I.low b y h1
      omega
  | case5 f q seen h s hsome fuel q' hmem hne seen' ih =>
    rw [astar]
    simp only [h, ↓reduceDIte, hsome]
    simp only [hmem, Bool.false_eq_true, ↓reduceIte, hne]
    have hm : seen.mem s = false := by simpa using hmem
    have hq : q[f] = q[f].pop.push s := pop_push_back hsome
    have e : q.getD f #[] = q[f] := by simp [Array.getD_eq_getD_getElem?, h]
    have hin : In q f s := by
      rw [In, e]; exact mem_of_back hsome
    obtain ⟨hsn, k0, p0, hk0⟩ := I.sound f s hin
    have sub : ∀ b x, In q' b x → In q b x := by
      intro b x hx
      simp only [In, q', getD_modify _ _ _ _ h] at hx
      split at hx
      · subst b
        rw [In, e]
        exact mem_of_pop hx
      · exact hx
    have keep : ∀ b x, In q b x → In q' b x ∨ x = s := by
      intro b x hx
      simp only [In, q', getD_modify _ _ _ _ h]
      split
      · subst b
        rw [In, e, hq, Array.mem_push] at hx
        exact hx
      · exact .inl hx
    have hcount : count q' + 1 = count q := by
      have := count_modify q f Array.pop h
      have hsz : q[f].size = q[f].pop.size + 1 := by
        have := congrArg Array.size hq
        simpa using this
      simp only [q']
      omega
    -- `s` could not be reached in fewer moves
    have best : ∀ k, Path (Edge succ) start s k → f ≤ k + est s := by
      intro k p
      rcases (I.frontier G hs p).2 with h1 | ⟨b, y, h1, hb⟩
      · rw [hm] at h1; cases h1
      · have := I.low b y h1
        omega
    have good' : Good n seen' := good_insert I.good s
    have mem' : ∀ y, seen'.mem y = (decide (y = s) || seen.mem y) := mem_insert I.good hsn
    have self : seen'.mem s = true := by rw [mem']; simp
    have old : ∀ y, seen.mem y = true → seen'.mem y = true := by
      intro y hy; rw [mem', hy]; simp
    have hex : expand seen' f s q'
        = (succ s).foldl (pushNew est seen' (f + 1 - est s)) q' := G.expands _ _ _ _ hsn
    have hin' : ∀ b x, In (expand seen' f s q') b x ↔
        In q' b x ∨ (x ∈ succ s ∧ seen'.mem x = false ∧ b = f + 1 - est s + est x) := by
      intro b x; rw [hex]; exact in_pushAll _ _ _ _ _ _ _
    have fuel' : 16 * unseen n seen' + count (expand seen' f s q') ≤ fuel := by
      have h1 := unseen_insert I.good hsn hm
      have h2 := count_pushAll est seen' (f + 1 - est s) (succ s) q'
      have h3 := G.degree s hsn
      rw [← hex] at h2
      simp only [seen'] at h2 h1 ⊢
      omega
    refine ih ?_ fuel'
    refine
      { good := good'
        sound := ?_
        low := ?_
        first := ?_
        next := ?_
        open_goal := ?_ }
    · intro b x hx
      rcases (hin' b x).1 hx with h1 | ⟨h1, _, h3⟩
      · exact I.sound b x (sub b x h1)
      · exact ⟨G.closed s hsn x h1, k0 + 1, .snoc p0 h1, by omega⟩
    · intro b x hx
      rcases (hin' b x).1 hx with h1 | ⟨h1, _, h3⟩
      · exact I.low b x (sub b x h1)
      · have := G.consistent s hsn x h1
        omega
    · rcases I.first with h1 | ⟨b, h1, hb⟩
      · exact .inl (old _ h1)
      · rcases keep b start h1 with h2 | h2
        · exact .inr ⟨b, (hin' _ _).2 (.inl h2), hb⟩
        · exact .inl (h2 ▸ self)
    · intro t ht htm c hc
      by_cases hts : t = s
      · subst t
        cases hcm : seen'.mem c with
        | true => exact .inl rfl
        | false =>
          refine .inr ⟨f + 1 - est s + est c, (hin' _ _).2 (.inr ⟨hc, hcm, rfl⟩), fun k p => ?_⟩
          have := best k p
          omega
      · have htm' : seen.mem t = true := by
          rw [mem'] at htm; simpa [hts] using htm
        rcases I.next t ht htm' c hc with h1 | ⟨b, h1, hb⟩
        · exact .inl (old _ h1)
        · rcases keep b c h1 with h2 | h2
          · exact .inr ⟨b, (hin' _ _).2 (.inl h2), hb⟩
          · exact .inl (h2 ▸ self)
    · rw [mem', I.open_goal]
      have : goal ≠ s := fun e => hne e.symm
      simp [this]
  | case6 fuel f q seen h =>
    exfalso
    obtain ⟨k, p⟩ := reach
    rcases (I.frontier G hs p).2 with h1 | ⟨b, y, h1, _⟩
    · rw [I.open_goal] at h1; cases h1
    · have hb := I.low b y h1
      have : q.getD b #[] = #[] := by
        simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega : q.size ≤ b)]
      simp [In, this] at h1

theorem search_spec (G : Graph n succ est expand) (hs : start < n) (hg : est goal = 0)
    (reach : ∃ k, Path (Edge succ) start goal k) {h : Nat} (hh : h = est start) :
    ∃ L, search expand h n start goal = some L ∧ ShortestPath (Edge succ) start goal L := by
  subst hh
  unfold search
  have hin : ∀ b x, In (push #[] (est start) start) b x ↔ b = est start ∧ x = start := by
    intro b x
    rw [in_push]
    simp [In]
  apply astar_spec G hs hg reach
  · refine
      { good := good_empty n
        sound := ?_
        low := ?_
        first := ?_
        next := ?_
        open_goal := mem_empty _ _ }
    · intro b x hx
      obtain ⟨rfl, rfl⟩ := (hin _ _).1 hx
      exact ⟨hs, 0, .nil, by omega⟩
    · intro b x hx
      have := ((hin _ _).1 hx).1
      omega
    · exact .inr ⟨est start, (hin _ _).2 ⟨rfl, rfl⟩, Nat.le_refl _⟩
    · intro s _ hm
      rw [mem_empty] at hm; cases hm
  · have h1 : unseen n (Seen.empty n) ≤ n := by
      unfold unseen
      exact Nat.le_trans List.countP_le_length (by simp)
    have h2 : count (push #[] (est start) start) = 1 := by
      rw [count_push]; simp [count]
    omega

end AStar

end Aoc.Y2026.Day10.Proofs

import Aoc.Y2026.Day06.Proofs.Defs

/-! `parse` reads what the manual says: `adj[i]` lists the lights linked to `i`, once each.

Three steps. `readEdges` folds `keyStep` and `edgesStep` over the tokens of the text (`Aoc.IntAscii`); on the
text of the labelled lines those tokens give the pairs `[a, b]` of the lines (`outAux`);
`Aoc.ofEdges` turns the pairs into adjacency arrays. -/

namespace Aoc.Y2026.Day06.Proofs
open Aoc.Y2026.Day06 Aoc.IntAscii

/-! ## Small general lemmas -/

/-- A character of an intercalated list is a separator or in one of the lists. -/
theorem mem_intercalate {α : Type} (sep : List α) (xs : List (List α)) (c : α)
    (h : c ∈ sep.intercalate xs) : c ∈ sep ∨ ∃ x ∈ xs, c ∈ x := by
  induction xs with
  | nil => simp [List.intercalate] at h
  | cons x xs ih =>
    cases xs with
    | nil => right; exact ⟨x, by simp, by simpa using h⟩
    | cons y ys =>
      rw [List.intercalate_cons_of_ne_nil (by simp), List.mem_append, List.mem_append] at h
      rcases h with (h | h) | h
      · exact Or.inr ⟨x, by simp, h⟩
      · exact Or.inl h
      · rcases ih h with h | ⟨z, hz, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨z, by simp [hz], h⟩

/-- `List.map` goes through `List.intercalate`. -/
theorem map_intercalate {α β : Type} (f : α → β) (sep : List α) (xs : List (List α)) :
    (sep.intercalate xs).map f = (sep.map f).intercalate (xs.map (List.map f)) := by
  induction xs with
  | nil => simp [List.intercalate]
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      have h1 := List.intercalate_cons_of_ne_nil (ys := sep) (l := x) (zs := y :: ys) (by simp)
      have h2 := List.intercalate_cons_of_ne_nil (ys := sep.map f) (l := x.map f)
        (zs := (y :: ys).map (List.map f)) (by simp)
      rw [h1, List.map_append, List.map_append, ih]
      simp only [List.map_cons] at h2 ⊢
      exact h2.symm

/-- The running maximum never goes below its start. -/
theorem le_foldl_max (l : List Nat) : ∀ acc, acc ≤ l.foldl max acc := by
  induction l with
  | nil => intro acc; simp
  | cons y l ih => intro acc; exact Nat.le_trans (Nat.le_max_left acc y) (ih _)

/-- An element of the list is at most the running maximum. -/
theorem mem_le_foldl_max (l : List Nat) : ∀ acc x, x ∈ l → x ≤ l.foldl max acc := by
  induction l with
  | nil => intro acc x h; simp at h
  | cons y l ih =>
    intro acc x h
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_trans (Nat.le_max_right acc x) (le_foldl_max l _)
    · exact ih _ _ h

/-- Modifying an element of an array: the element read back is the new one at that index, and
the old one elsewhere. -/
theorem modify_get (adj : Array (Array Nat)) (a i : Nat) (f : Array Nat → Array Nat)
    (ha : a < adj.size) :
    (adj.modify a f)[i]! = if a = i then f adj[a]! else adj[i]! := by
  by_cases h : a = i
  · subst h
    simp [getElem!_def, Array.getElem?_modify, Array.getElem?_eq_getElem ha]
  · simp [getElem!_def, Array.getElem?_modify, h]

/-- An array of empty arrays reads empty everywhere. -/
theorem getBang_replicate (n i : Nat) :
    ((Array.replicate n (#[] : Array Nat))[i]! : Array Nat) = #[] := by
  rw [getElem!_def, Array.getElem?_replicate]
  by_cases h : i < n <;> simp [h]
  rfl

/-! ## The loop of `readEdges` as a function on lists -/

/-- What `readEdges` pushes for the tokens `T`, given the current key `k`. -/
def outAux : Nat → List (Nat × UInt8) → List Nat
  | _, [] => []
  | k, (n, d) :: T => if d == 45 then outAux n T else k :: n :: outAux k T

theorem foldl_step (T : List (Nat × UInt8)) : ∀ st : Nat × Array Nat,
    (T.foldl (fun st t => (keyStep st.1 st.2 t.1 t.2, edgesStep st.1 st.2 t.1 t.2)) st).2.toList
      = st.2.toList ++ outAux st.1 T := by
  induction T with
  | nil => intro st; simp [outAux]
  | cons t T ih =>
    intro st
    obtain ⟨n, d⟩ := t
    rw [List.foldl_cons]
    by_cases hd : (d == 45) = true
    · have e1 : keyStep st.1 st.2 n d = n := by simp [keyStep, hd]
      have e2 : edgesStep st.1 st.2 n d = st.2 := by simp [edgesStep, hd]
      dsimp only
      rw [e1, e2, ih]
      simp [outAux, hd]
    · have e1 : keyStep st.1 st.2 n d = st.1 := by simp [keyStep, hd]
      have e2 : edgesStep st.1 st.2 n d = (st.2.push st.1).push n := by simp [edgesStep, hd]
      dsimp only
      rw [e1, e2, ih]
      simp [outAux, hd]

theorem readEdges_toList (input : String) :
    (readEdges input).toList = outAux 0 (tokens input.toUTF8) := by
  unfold readEdges
  rw [foldTokens2_eq, foldl_step]
  simp

/-! ## The text of the labelled lines -/

/-- The characters of `b1,b2,...`. -/
def bsChars : List Nat → List Char
  | [] => []
  | [b] => Nat.toDigits 10 b
  | b :: c :: bs => Nat.toDigits 10 b ++ ',' :: bsChars (c :: bs)

theorem label_toList (a : Nat) (bs : List Nat) :
    (Line.label (a, bs)).toList = Nat.toDigits 10 a ++ '-' :: bsChars bs := by
  have key : ∀ bs : List Nat, List.intercalate [','] (List.map String.toList (bs.map toString))
      = bsChars bs := by
    intro bs
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      cases bs with
      | nil => simp [bsChars]
      | cons c bs =>
        rw [List.map_cons, List.map_cons, List.intercalate_cons_of_ne_nil (by simp)]
        simp only [List.map_cons] at ih ⊢
        rw [ih, bsChars, toList_toString]
        simp
  have c1 : ",".toList = [','] := rfl
  have c2 : "-".toList = ['-'] := rfl
  simp only [Line.label, String.toList_append, toList_toString, String.toList_intercalate, c1, c2,
    key, List.append_assoc, List.singleton_append]

theorem bsChars_ascii (bs : List Nat) : ∀ c ∈ bsChars bs, c.toNat < 128 := by
  induction bs with
  | nil => simp [bsChars]
  | cons b bs ih =>
    cases bs with
    | nil => exact toDigits_ascii b
    | cons c' bs =>
      intro c hc
      simp only [bsChars, List.mem_append, List.mem_cons] at hc
      rcases hc with h | rfl | h
      · exact toDigits_ascii b c h
      · decide
      · exact ih c h

/-- The bytes of a line. -/
def code (l : Line) : List UInt8 := l.label.toList.map byte

/-- What is left to read after the last number of a line, once the number is emitted: nothing
if the text ends, the rest of the lines after a newline. -/
def endRest : List UInt8 → Nat → List Nat
  | [], _ => []
  | _ :: R, a => outAux a (tokensAux R 0 false)

theorem outAux_bs (a : Nat) : ∀ bs : List Nat, bs ≠ [] → ∀ T : List UInt8,
    (T = [] ∨ ∃ R, T = 10 :: R) → ∀ i : Bool,
    outAux a (tokensAux ((bsChars bs).map byte ++ T) 0 i)
      = bs.flatMap (fun b => [a, b]) ++ endRest T a := by
  intro bs
  induction bs with
  | nil => intro h; exact absurd rfl h
  | cons b bs ih =>
    intro _ T hT i
    cases bs with
    | nil =>
      rcases hT with rfl | ⟨R, rfl⟩
      · rw [bsChars, List.append_nil, tokens_number_end]
        simp [outAux, endRest]
      · rw [bsChars, tokens_number_sep b 10 (by decide)]
        simp [outAux, endRest]
    | cons c bs =>
      rw [bsChars, List.map_append, List.map_cons, List.append_assoc,
        List.cons_append, show byte ',' = 44 from by decide,
        tokens_number_sep b 44 (by decide)]
      have e : ((44 : UInt8) == 45) = false := by decide
      rw [outAux]
      simp only [e, Bool.false_eq_true, ↓reduceIte]
      rw [ih (by simp) T hT false]
      simp

theorem outAux_line (a : Nat) (bs : List Nat) (hbs : bs ≠ []) (T : List UInt8)
    (hT : T = [] ∨ ∃ R, T = 10 :: R) (k : Nat) (i : Bool) :
    outAux k (tokensAux (code (a, bs) ++ T) 0 i)
      = bs.flatMap (fun b => [a, b]) ++ endRest T a := by
  rw [code, label_toList, List.map_append, List.map_cons, List.append_assoc,
    List.cons_append, show byte '-' = 45 from by decide, tokens_number_sep a 45 (by decide)]
  rw [outAux]
  simp only [beq_self_eq_true, ↓reduceIte]
  exact outAux_bs a bs hbs T hT false

/-- The numbers `a, b` of the edges of the lines, one pair per link. -/
def pairs (ls : List Line) : List Nat := ls.flatMap fun l => l.2.flatMap fun b => [l.1, b]

theorem outAux_lines (ls : List Line) (hne : ∀ l ∈ ls, l.2 ≠ []) (T : List UInt8)
    (hT : T = [] ∨ T = [10]) :
    ∀ k, outAux k (tokensAux (List.intercalate [10] (ls.map code) ++ T) 0 false) = pairs ls := by
  induction ls with
  | nil =>
    intro k
    rcases hT with rfl | rfl <;> simp [pairs, tokensAux, outAux]
  | cons l ls ih =>
    intro k
    obtain ⟨a, bs⟩ := l
    have hbs : bs ≠ [] := hne (a, bs) (by simp)
    cases ls with
    | nil =>
      have h := outAux_line a bs hbs T (by rcases hT with rfl | rfl <;> simp) k false
      rw [List.map_cons, List.map_nil, List.intercalate_singleton, h]
      rcases hT with rfl | rfl <;> simp [pairs, endRest, tokensAux, outAux]
    | cons m ms =>
      rw [List.map_cons, List.intercalate_cons_of_ne_nil (by simp), List.append_assoc,
        List.append_assoc]
      have h := outAux_line a bs hbs (10 :: (List.intercalate [10] ((m :: ms).map code) ++ T))
        (Or.inr ⟨_, rfl⟩) k false
      rw [List.singleton_append, h, endRest, ih (fun l hl => hne l (by simp [hl])) a]
      simp [pairs]

/-- The whole text is read as the pairs of the lines. -/
theorem outAux_input (input : String) (ls : List Line)
    (h : input = "\n".intercalate (ls.map Line.label) ∨
         input = "\n".intercalate (ls.map Line.label) ++ "\n")
    (hne : ∀ l ∈ ls, l.2 ≠ []) :
    outAux 0 (tokens input.toUTF8) = pairs ls := by
  have c3 : "\n".toList = ['\n'] := rfl
  obtain ⟨t, ht, e⟩ : ∃ t, (t = [] ∨ t = ['\n']) ∧ input.toList =
      ['\n'].intercalate (ls.map fun l => l.label.toList) ++ t := by
    rcases h with rfl | rfl
    · refine ⟨[], Or.inl rfl, ?_⟩
      rw [String.toList_intercalate, c3, List.map_map]; simp; rfl
    · refine ⟨['\n'], Or.inr rfl, ?_⟩
      rw [String.toList_append, String.toList_intercalate, c3, List.map_map]; simp; rfl
  have ascii : ∀ c ∈ input.toList, c.toNat < 128 := by
    intro c hc
    rw [e, List.mem_append] at hc
    rcases hc with hc | hc
    · rcases mem_intercalate _ _ c hc with hc | ⟨x, hx, hc⟩
      · simp at hc; subst hc; decide
      · obtain ⟨l, _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨a, bs⟩ := l
        rw [label_toList] at hc
        simp only [List.mem_append, List.mem_cons] at hc
        rcases hc with hc | rfl | hc
        · exact toDigits_ascii a c hc
        · decide
        · exact bsChars_ascii bs c hc
    · rcases ht with rfl | rfl
      · simp at hc
      · simp at hc; subst hc; decide
  unfold tokens
  rw [string_bytes input ascii, e, List.map_append, map_intercalate, List.map_map]
  have e2 : (List.map byte ['\n']) = [10] := by decide
  have e3 : (List.map byte ∘ fun l : Line => l.label.toList) = code := rfl
  rw [e2, e3]
  rcases ht with rfl | rfl
  · exact outAux_lines ls hne [] (Or.inl rfl) 0
  · exact outAux_lines ls hne [10] (Or.inr rfl) 0

/-! ## From the pairs to the adjacency arrays -/

/-- The list of edges as the flat list of endpoints. -/
def flat (E : List (Nat × Nat)) : List Nat := E.flatMap fun p => [p.1, p.2]

/-- Adds the edge `p` both ways. -/
def step (adj : Array (Array Nat)) (p : Nat × Nat) : Array (Array Nat) :=
  link (link adj p.1 p.2) p.2 p.1

/-- The loop adds the edges one by one. -/
theorem buildFrom_eq (E : List (Nat × Nat)) :
    ∀ (es : Array Nat) (i : Nat) (adj : Array (Array Nat)),
      es.toList.drop i = flat E → buildFrom es i adj = E.foldl step adj := by
  induction E with
  | nil =>
    intro es i adj h
    rw [buildFrom, dite_eq_right]
    · rfl
    · intro hi
      have : (es.toList.drop i).length = 0 := by simp [flat] at h; simp [h]
      simp at this
      omega
  | cons p E ih =>
    intro es i adj h
    obtain ⟨a, b⟩ := p
    simp only [flat, List.flatMap_cons, List.cons_append, List.nil_append] at h
    have hi1 : i + 1 < es.size := by
      have := congrArg List.length h
      simp only [List.length_drop, Array.length_toList, List.length_cons] at this
      omega
    rw [List.drop_eq_getElem_cons (by simpa using (by omega : i < es.size)),
      List.drop_eq_getElem_cons (by simpa using hi1)] at h
    have h1 := List.cons.inj h
    have h2 := List.cons.inj h1.2
    have e0 : es[i] = a := by simpa using h1.1
    have e1 : es[i + 1] = b := by simpa using h2.1
    rw [buildFrom, dite_eq_left hi1, e0, e1, ih es (i + 2) _ h2.2]
    rfl

theorem size_link (adj : Array (Array Nat)) (a b : Nat) : (link adj a b).size = adj.size := by
  unfold link
  split <;> simp

theorem link_mem (adj : Array (Array Nat)) (a b : Nat) (ha : a < adj.size) (i j : Nat) :
    j ∈ ((link adj a b)[i]!).toList ↔ j ∈ (adj[i]!).toList ∨ (i = a ∧ j = b) := by
  unfold link
  by_cases hc : (adj[a]!).contains b = true
  · simp only [hc, ↓reduceIte]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨rfl, rfl⟩)
      · exact h
      · simpa using hc
  · have hc' : (adj[a]!).contains b = false := by simpa using hc
    simp only [hc', Bool.false_eq_true, ↓reduceIte]
    rw [modify_get adj a i _ ha]
    by_cases h : a = i
    · subst h
      simp
    · simp [h, Ne.symm h]

theorem link_nodup (adj : Array (Array Nat)) (a b : Nat) (ha : a < adj.size)
    (h : ∀ i : Nat, (adj[i]! : Array Nat).toList.Nodup) :
    ∀ i : Nat, ((link adj a b)[i]! : Array Nat).toList.Nodup := by
  intro i
  unfold link
  by_cases hc : (adj[a]!).contains b = true
  · simp only [hc, ↓reduceIte]; exact h i
  · have hc' : (adj[a]!).contains b = false := by simpa using hc
    simp only [hc', Bool.false_eq_true, ↓reduceIte]
    rw [modify_get adj a i _ ha]
    by_cases hai : a = i
    · subst hai
      simp only [ite_true]
      have hb : b ∉ (adj[a]! : Array Nat).toList := by simpa using hc
      simp only [Array.toList_push]
      refine List.nodup_append.mpr ⟨h a, by simp, ?_⟩
      intro x hx y hy hxy
      simp at hy
      subst hy; subst hxy
      exact hb hx
    · simp only [hai, ite_false]; exact h i

/-- Adding edges to arrays of size `n`, with endpoints below `n`, keeps the size, adds the
edges both ways to the neighbour lists, and keeps them free of duplicates. -/
theorem fold_inv (n : Nat) : ∀ (E : List (Nat × Nat)) (adj : Array (Array Nat)), adj.size = n →
    (∀ p ∈ E, p.1 < n ∧ p.2 < n) → (∀ i : Nat, (adj[i]! : Array Nat).toList.Nodup) →
    (E.foldl step adj).size = n ∧
    (∀ i j : Nat, j ∈ ((E.foldl step adj)[i]! : Array Nat).toList ↔
      j ∈ (adj[i]! : Array Nat).toList ∨ (i, j) ∈ E ∨ (j, i) ∈ E) ∧
    (∀ i : Nat, ((E.foldl step adj)[i]! : Array Nat).toList.Nodup) := by
  intro E
  induction E with
  | nil => intro adj hs _ hn; exact ⟨hs, by simp, hn⟩
  | cons p E ih =>
    intro adj hs hE hn
    obtain ⟨a, b⟩ := p
    have ha : a < n := (hE (a, b) (by simp)).1
    have hb : b < n := (hE (a, b) (by simp)).2
    have s1 : (link adj a b).size = n := by rw [size_link, hs]
    have s2 : (step adj (a, b)).size = n := by rw [step, size_link, s1]
    have n1 := link_nodup adj a b (by omega) hn
    have n2 := link_nodup (link adj a b) b a (by omega) n1
    obtain ⟨r1, r2, r3⟩ := ih (step adj (a, b)) s2 (fun q hq => hE q (by simp [hq])) n2
    refine ⟨r1, fun i j => ?_, r3⟩
    have e : step adj (a, b) = link (link adj a b) b a := rfl
    rw [List.foldl_cons, r2, e, link_mem (link adj a b) b a (by omega), link_mem adj a b (by omega)]
    simp only [List.mem_cons, Prod.mk.injEq]
    grind

/-- `ofEdges` reads the edges. If the endpoint array lists the edges `E`:
the graph has `max endpoint + 1` nodes, `adj[i]` holds `j` exactly when `(i, j)` or `(j, i)` is
an edge, and no neighbour is listed twice. Every endpoint is below the size. -/
theorem ofEdges_spec (es : Array Nat) (E : List (Nat × Nat)) (h : es.toList = flat E) :
    (ofEdges es).size = es.foldl max 0 + 1 ∧
    (∀ x ∈ es.toList, x < (ofEdges es).size) ∧
    (∀ i j : Nat, j ∈ ((ofEdges es)[i]! : Array Nat).toList ↔ (i, j) ∈ E ∨ (j, i) ∈ E) ∧
    (∀ i : Nat, ((ofEdges es)[i]! : Array Nat).toList.Nodup) := by
  have hM : ∀ x ∈ flat E, x ≤ es.foldl max 0 := by
    intro x hx
    rw [← Array.foldl_toList]
    exact mem_le_foldl_max _ 0 x (by rw [h]; exact hx)
  have hE : ∀ p ∈ E, p.1 < es.foldl max 0 + 1 ∧ p.2 < es.foldl max 0 + 1 := by
    intro p hp
    have h1 := hM p.1 (List.mem_flatMap.mpr ⟨p, hp, by simp⟩)
    have h2 := hM p.2 (List.mem_flatMap.mpr ⟨p, hp, by simp⟩)
    omega
  have hof : ofEdges es = E.foldl step (Array.replicate (es.foldl max 0 + 1) #[]) := by
    unfold ofEdges
    apply buildFrom_eq
    rw [h, List.drop_zero]
  obtain ⟨r1, r2, r3⟩ := fold_inv (es.foldl max 0 + 1) E
    (Array.replicate (es.foldl max 0 + 1) #[]) (by simp) hE
    (fun i => by rw [getBang_replicate]; simp)
  rw [hof]
  refine ⟨r1, fun x hx => ?_, fun i j => ?_, r3⟩
  · rw [r1]
    have := hM x (h ▸ hx)
    omega
  · rw [r2, getBang_replicate]
    simp


/-- The links of the lines, `(a, b)` for each `b` of the line of `a`. -/
def edges (ls : List Line) : List (Nat × Nat) := ls.flatMap fun l => l.2.map fun b => (l.1, b)

theorem pairs_eq (ls : List Line) : pairs ls = flat (edges ls) := by
  simp [pairs, edges, flat, List.flatMap_assoc, List.flatMap_map]

theorem mem_edges (ls : List Line) (a b : Nat) :
    (a, b) ∈ edges ls ↔ ∃ bs, (a, bs) ∈ ls ∧ b ∈ bs := by
  simp only [edges, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a', bs⟩, hl, b', hb, rfl, rfl⟩
    exact ⟨bs, hl, hb⟩
  · rintro ⟨bs, hl, hb⟩
    exact ⟨(a, bs), hl, b, hb, rfl, rfl⟩

/-- `parse` reads the lights and the links of the manual. -/
theorem parse_adj (input : String) (lines : List Line)
    (h : input = "\n".intercalate (lines.map Line.label) ∨
         input = "\n".intercalate (lines.map Line.label) ++ "\n")
    (hne : ∀ l ∈ lines, l.2 ≠ []) :
    Adj lines (parse input) := by
  show Adj lines (ofEdges (readEdges input))
  have hes : (readEdges input).toList = flat (edges lines) := by
    rw [readEdges_toList, outAux_input input lines h hne, pairs_eq]
  obtain ⟨_, r1, r2, r3⟩ := ofEdges_spec (readEdges input) (edges lines) hes
  refine ⟨fun i hi => ?_, fun i j => ?_, r3⟩
  · obtain ⟨a, bs, hab, hi⟩ := hi
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ (hne _ hab)
    apply r1
    rw [hes]
    rcases hi with rfl | hi
    · exact List.mem_flatMap.mpr ⟨(i, b), (mem_edges lines i b).mpr ⟨bs, hab, hb⟩, by simp⟩
    · exact List.mem_flatMap.mpr ⟨(a, i), (mem_edges lines a i).mpr ⟨bs, hab, hi⟩, by simp⟩
  · rw [r2, mem_edges, mem_edges]
    constructor
    · rintro (⟨bs, hl, hb⟩ | ⟨bs, hl, hb⟩)
      · exact ⟨i, bs, hl, Or.inl ⟨rfl, hb⟩⟩
      · exact ⟨j, bs, hl, Or.inr ⟨rfl, hb⟩⟩
    · rintro ⟨a, bs, hl, ⟨rfl, hb⟩ | ⟨rfl, hb⟩⟩
      · exact Or.inl ⟨bs, hl, hb⟩
      · exact Or.inr ⟨bs, hl, hb⟩

end Aoc.Y2026.Day06.Proofs

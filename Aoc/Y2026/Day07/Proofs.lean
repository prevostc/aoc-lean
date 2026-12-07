import Batteries.Data.String.Lemmas
import Aoc.Y2026.Day07.Solution

/-! The proofs behind `Spec.lean`. Nothing to read here unless you are curious: the
statements worth reading are in that file; `part1_ok` and `part2_ok` below are their unfolded
form.

* Reading. `String.splitOn` at one character is `List.splitOn` on the characters
  (`splitOn_singleton`, after Batteries' `splitToList_of_valid`); `split` computes the same
  words in one pass (`split_eq`); a line's words read back as the line (`readLine_words`).
* Linear combinations. `subst` scales the equation by a nonzero integer (`subst_val`) and
  leaves only free names (`keys_subst`).
* The system. `Inv` is kept by `System.add` (`add_inv`): rows with `d ≠ 0`, only free names
  in rows, the index of users complete, and the rows hold exactly when the equations do. With
  every free name at the origin, the rows give a solution (`pos0_holds`): `locate` finds the
  forced point (`locate_ok`).
* Following the lines back. Every point `evalName` gives is forced (`evalName_ok`).
* The lines have a solution (else every point would be forced), so `answer` is right
  (`answer_ok`). -/

namespace Aoc.Y2026.Day07.Proofs
open String Aoc.Y2026.Day07

attribute [local simp] Rat.add_zero Rat.zero_add Rat.mul_zero Rat.zero_mul Rat.one_mul
  Rat.mul_one Rat.intCast_zero Rat.intCast_one

/-! ## Reading -/
theorem singleton_get (c : Char) : Pos.Raw.get (String.singleton c) 0 = c := by
  rw [String.singleton_eq_ofList]; simpa using get_of_valid [] [c]

theorem singleton_rawEndPos (c : Char) : (String.singleton c).rawEndPos = ⟨c.utf8Size⟩ := by
  rw [String.singleton_eq_ofList, rawEndPos_ofList]; simp

theorem splitOnAux_singleton (c : Char) (l m r : List Char) (acc : List String) :
    splitOnAux (ofList (l ++ m ++ r)) (String.singleton c) ⟨utf8Len l⟩ ⟨utf8Len l + utf8Len m⟩ 0 acc
      = acc.reverse ++ (List.splitOnPPrepend (· == c) r m.reverse).map ofList := by
  unfold splitOnAux
  simp only [List.append_assoc, atEnd_iff, rawEndPos_ofList, utf8Len_append, Pos.Raw.mk_le_mk,
    Nat.add_le_add_iff_left, (by omega : utf8Len m + utf8Len r ≤ utf8Len m ↔ utf8Len r = 0),
    utf8Len_eq_zero]
  split
  · subst r
    simpa using extract_of_valid l m []
  · obtain ⟨c', r, rfl⟩ := r.exists_cons_of_ne_nil ‹_›
    have hget : Pos.Raw.get (ofList (l ++ (m ++ c' :: r))) ⟨utf8Len l + utf8Len m⟩ = c' := by
      simpa using get_of_valid (l ++ m) (c' :: r)
    have hnext : Pos.Raw.next (ofList (l ++ (m ++ c' :: r))) ⟨utf8Len l + utf8Len m⟩ =
        ⟨utf8Len l + utf8Len m + c'.utf8Size⟩ := by
      simpa using next_of_valid (l ++ m) c' r
    rw [hget, singleton_get]
    split <;> rename_i h
    · have hc : c' = c := by simpa using h
      subst hc
      have hn0 : Pos.Raw.next (String.singleton c') 0 = ⟨c'.utf8Size⟩ := by
        rw [String.singleton_eq_ofList]; simpa using next_of_valid [] c' []
      rw [hnext, hn0, singleton_rawEndPos, ite_eq_left (Pos.Raw.le_refl)]
      have hu : (⟨utf8Len l + utf8Len m + c'.utf8Size⟩ : Pos.Raw).unoffsetBy ⟨c'.utf8Size⟩ =
          ⟨utf8Len l + utf8Len m⟩ := by
        simp [Pos.Raw.unoffsetBy]
      rw [hu, (by simpa using extract_of_valid l m (c' :: r) :
        Pos.Raw.extract (ofList (l ++ (m ++ c' :: r))) ⟨utf8Len l⟩ ⟨utf8Len l + utf8Len m⟩ = ofList m)]
      have := splitOnAux_singleton c' (l ++ m ++ [c']) [] r (ofList m :: acc)
      simp only [List.append_assoc, List.cons_append, List.nil_append, utf8Len_append,
        utf8Len_cons, utf8Len_nil, List.append_nil, Nat.add_zero] at this
      rw [show utf8Len l + utf8Len m + c'.utf8Size = utf8Len l + (utf8Len m + (0 + c'.utf8Size))
        by omega, this]
      simp [List.splitOnPPrepend_cons_eq_ite]
    · have hu : (⟨utf8Len l + utf8Len m⟩ : Pos.Raw).unoffsetBy 0 = ⟨utf8Len l + utf8Len m⟩ := by
        simp [Pos.Raw.unoffsetBy]
      rw [hu, hnext]
      have := splitOnAux_singleton c l (m ++ [c']) r acc
      simp only [List.append_assoc, List.cons_append, List.nil_append, utf8Len_append,
        utf8Len_cons, utf8Len_nil] at this
      rw [show utf8Len l + utf8Len m + c'.utf8Size = utf8Len l + (utf8Len m + (0 + c'.utf8Size))
        by omega, this]
      simp [List.splitOnPPrepend_cons_eq_ite, h]
termination_by r.length

theorem splitOn_singleton (s : String) (c : Char) :
    s.splitOn (String.singleton c) = (s.toList.splitOn c).map ofList := by
  obtain ⟨cs, rfl⟩ := s.exists_eq_ofList
  have hne : (String.singleton c == "") = false := by
    rw [String.singleton_eq_ofList]; simp
  simp only [String.splitOn, hne, Bool.false_eq_true, ↓reduceIte, String.toList_ofList]
  simpa [List.splitOn_eq_splitOnP] using splitOnAux_singleton c [] [] cs []

example : "\n" = String.singleton '\n' := by decide
example : " " = String.singleton ' ' := by decide

/-- `split`, on the characters left. -/
def go : List Char → List Char → List String → List (List String) → List (List String)
  | [], m, ws, ls => ((ofList m :: ws).reverse :: ls).reverse
  | c :: r, m, ws, ls =>
    if c == '\n' then go r [] [] ((ofList m :: ws).reverse :: ls)
    else if c == ' ' then go r [] (ofList m :: ws) ls
    else go r (m ++ [c]) ws ls

theorem splitFrom_eq (l m r : List Char) (ws : List String) (ls : List (List String)) :
    splitFrom (ofList (l ++ m ++ r)) ⟨utf8Len l⟩ ⟨utf8Len l + utf8Len m⟩ ws ls = go r m ws ls := by
  unfold splitFrom
  simp only [List.append_assoc, atEnd_iff, rawEndPos_ofList, utf8Len_append, Pos.Raw.mk_le_mk,
    Nat.add_le_add_iff_left, (by omega : utf8Len m + utf8Len r ≤ utf8Len m ↔ utf8Len r = 0),
    utf8Len_eq_zero]
  split
  · subst r
    rw [(by simpa using extract_of_valid l m [] :
      Pos.Raw.extract (ofList (l ++ (m ++ []))) ⟨utf8Len l⟩ ⟨utf8Len l + utf8Len m⟩ = ofList m)]
    rfl
  · obtain ⟨c, r, rfl⟩ := r.exists_cons_of_ne_nil ‹_›
    have hget : Pos.Raw.get (ofList (l ++ (m ++ c :: r))) ⟨utf8Len l + utf8Len m⟩ = c := by
      simpa using get_of_valid (l ++ m) (c :: r)
    have hnext : Pos.Raw.next (ofList (l ++ (m ++ c :: r))) ⟨utf8Len l + utf8Len m⟩ =
        ⟨utf8Len l + utf8Len m + c.utf8Size⟩ := by
      simpa using next_of_valid (l ++ m) c r
    have hext : Pos.Raw.extract (ofList (l ++ (m ++ c :: r))) ⟨utf8Len l⟩
        ⟨utf8Len l + utf8Len m⟩ = ofList m := by
      simpa using extract_of_valid l m (c :: r)
    rw [hget, hnext, hext]
    simp only [go]
    split
    · have := splitFrom_eq (l ++ m ++ [c]) [] r [] ((ofList m :: ws).reverse :: ls)
      simp only [List.append_assoc, List.cons_append, List.nil_append, utf8Len_append,
        utf8Len_cons, utf8Len_nil, List.append_nil, Nat.add_zero] at this
      rw [show utf8Len l + utf8Len m + c.utf8Size = utf8Len l + (utf8Len m + (0 + c.utf8Size))
        by omega, this]
    · split
      · have := splitFrom_eq (l ++ m ++ [c]) [] r (ofList m :: ws) ls
        simp only [List.append_assoc, List.cons_append, List.nil_append, utf8Len_append,
          utf8Len_cons, utf8Len_nil, List.append_nil, Nat.add_zero] at this
        rw [show utf8Len l + utf8Len m + c.utf8Size = utf8Len l + (utf8Len m + (0 + c.utf8Size))
          by omega, this]
      · have := splitFrom_eq l (m ++ [c]) r ws ls
        simp only [List.append_assoc, List.cons_append, List.nil_append, utf8Len_append,
          utf8Len_cons, utf8Len_nil] at this
        rw [show utf8Len l + utf8Len m + c.utf8Size = utf8Len l + (utf8Len m + (0 + c.utf8Size))
          by omega, this]
termination_by r.length

/-- The words of each line of `cs`. -/
def nested (cs : List Char) : List (List String) :=
  (cs.splitOn '\n').map fun l => (l.splitOn ' ').map ofList

theorem modifyHead_id' {α : Type} (L : List α) : L.modifyHead (fun x => x) = L := by
  cases L <;> rfl

theorem splitOn_append_of_not_mem {a : Char} {xs : List Char} (h : a ∉ xs) (r : List Char) :
    (xs ++ r).splitOn a = (r.splitOn a).modifyHead (xs ++ ·) := by
  induction xs with
  | nil => rw [List.nil_append]; cases r.splitOn a <;> rfl
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at h
    rw [List.cons_append, List.splitOn_cons_eq_ite_modifyHead, ih h.2]
    have : (x == a) = false := by simpa using Ne.symm h.1
    rw [this]
    cases r.splitOn a <;> simp

theorem go_eq (r m : List Char) (ws : List String) (ls : List (List String))
    (hn : '\n' ∉ m) (hs : ' ' ∉ m) :
    go r m ws ls = ls.reverse ++ (nested (m ++ r)).modifyHead (ws.reverse ++ ·) := by
  induction r generalizing m ws ls with
  | nil =>
    simp [go, nested, List.splitOn_eq_singleton hn, List.splitOn_eq_singleton hs]
  | cons c r ih =>
    simp only [go]
    split <;> rename_i hc
    · have hc : c = '\n' := by simpa using hc
      subst hc
      rw [ih [] [] _ (by simp) (by simp)]
      simp [nested, List.splitOn_append_cons_self_of_not_mem hn, List.splitOn_eq_singleton hs,
        modifyHead_id']
    · split <;> rename_i hc'
      · have hc' : c = ' ' := by simpa using hc'
        subst hc'
        rw [ih [] _ _ (by simp) (by simp)]
        simp only [nested, List.nil_append]
        rw [splitOn_append_of_not_mem hn]
        rw [List.splitOn_cons_eq_ite_modifyHead]
        cases h : r.splitOn '\n' with
        | nil => exact absurd h (List.splitOn_ne_nil _ _)
        | cons first rest =>
          simp [List.splitOn_append_cons_self_of_not_mem hs]
      · have hn' : '\n' ∉ m ++ [c] := by simp at hc ⊢; exact ⟨hn, Ne.symm hc⟩
        have hs' : ' ' ∉ m ++ [c] := by simp at hc' ⊢; exact ⟨hs, Ne.symm hc'⟩
        rw [ih _ _ _ hn' hs']
        simp

theorem splitOn_nl (s : String) : s.splitOn "\n" = (s.toList.splitOn '\n').map ofList := by
  rw [show "\n" = String.singleton '\n' by decide]; exact splitOn_singleton s '\n'

theorem splitOn_sp (s : String) : s.splitOn " " = (s.toList.splitOn ' ').map ofList := by
  rw [show " " = String.singleton ' ' by decide]; exact splitOn_singleton s ' '

theorem split_eq (s : String) : split s = (s.splitOn "\n").map (·.splitOn " ") := by
  obtain ⟨cs, rfl⟩ := s.exists_eq_ofList
  have := splitFrom_eq [] [] cs [] []
  simp only [List.nil_append, utf8Len_nil, Nat.add_zero] at this
  rw [split, show (0 : Pos.Raw) = ⟨0⟩ from rfl, this, go_eq _ _ _ _ (by simp) (by simp),
    splitOn_nl]
  simp [nested, List.map_map, splitOn_sp, modifyHead_id', Function.comp_def]

/-! ### Numbers -/

theorem digit_ne {c : Char} (h : c.isDigit = true) : c ≠ ',' ∧ c ≠ '-' ∧ c ≠ '+' := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> exact absurd h (by decide)

theorem fold_digits_x (ds : List Char) (hd : ∀ c ∈ ds, c.isDigit = true) (st : PairState)
    (hc : st.comma = false) :
    ds.foldl pairStep st = { st with x := Nat.ofDigitChars 10 ds st.x } := by
  induction ds generalizing st with
  | nil => rfl
  | cons c ds ih =>
    obtain ⟨h1, h2, h3⟩ := digit_ne (hd c List.mem_cons_self)
    simp only [List.foldl]
    have : pairStep st c = { st with x := 10 * st.x + (c.toNat - '0'.toNat) } := by
      simp [pairStep, h1, h2, h3, hc]
    rw [this, ih (fun c h => hd c (List.mem_cons_of_mem _ h))
      { st with x := 10 * st.x + (c.toNat - '0'.toNat) } hc]
    rfl

theorem fold_digits_y (ds : List Char) (hd : ∀ c ∈ ds, c.isDigit = true) (st : PairState)
    (hc : st.comma = true) :
    ds.foldl pairStep st = { st with y := Nat.ofDigitChars 10 ds st.y } := by
  induction ds generalizing st with
  | nil => rfl
  | cons c ds ih =>
    obtain ⟨h1, h2, h3⟩ := digit_ne (hd c List.mem_cons_self)
    simp only [List.foldl]
    have : pairStep st c = { st with y := 10 * st.y + (c.toNat - '0'.toNat) } := by
      simp [pairStep, h1, h2, h3, hc]
    rw [this, ih (fun c h => hd c (List.mem_cons_of_mem _ h))
      { st with y := 10 * st.y + (c.toNat - '0'.toNat) } hc]
    rfl

theorem digits_isDigit (n : Nat) : ∀ d ∈ Nat.toDigits 10 n, d.isDigit = true :=
  fun _ h => Nat.isDigit_of_mem_toDigits (by omega) (by omega) h

/-- A number as printed, `-` or `+` in front or not, with its sign. -/
def Printed (x : Int) (cs : List Char) : Prop :=
  cs = (if x < 0 then ['-'] else []) ++ Nat.toDigits 10 x.natAbs ∨
    (0 ≤ x ∧ cs = '+' :: Nat.toDigits 10 x.natAbs)

theorem toString_toList (x : Int) :
    (toString x).toList = (if x < 0 then ['-'] else []) ++ Nat.toDigits 10 x.natAbs := by
  cases x with
  | ofNat m =>
    show (Nat.repr m).toList = _
    rw [Nat.toList_repr]; simp
  | negSucc m =>
    show ("-" ++ (m + 1).repr).toList = _
    rw [String.toList_append, Nat.toList_repr]
    simp [Int.negSucc_lt_zero]

theorem printed_toString (x : Int) : Printed x (toString x).toList :=
  Or.inl (toString_toList x)

def signed (v : Int) : String := if v < 0 then toString v else s!"+{v}"

theorem printed_signed (x : Int) : Printed x (signed x).toList := by
  unfold signed
  split <;> rename_i h
  · exact printed_toString x
  · right
    refine ⟨by omega, ?_⟩
    show ("+" ++ toString x).toList = _
    rw [String.toList_append, toString_toList]
    simp [h]

theorem fold_x (x : Int) (cs : List Char) (hp : Printed x cs) (st : PairState)
    (hc : st.comma = false) (h0 : st.x = 0) (hn : st.negX = false) :
    let st' := cs.foldl pairStep st
    signedInt st'.negX st'.x = x ∧ st'.comma = false ∧ st'.y = st.y ∧ st'.negY = st.negY := by
  obtain ⟨sx, sy, snx, sny, scomma⟩ := st
  simp only at hc h0 hn; subst hc h0 hn
  rcases hp with rfl | ⟨hx, rfl⟩
  · split <;> rename_i hneg
    · simp only [List.cons_append, List.nil_append, List.foldl]
      rw [show pairStep ⟨0, sy, false, sny, false⟩ '-' = ⟨0, sy, true, sny, false⟩ by rfl,
        fold_digits_x _ (digits_isDigit _) _ rfl]
      simp [signedInt, Nat.ofDigitChars_ten_toDigits]; omega
    · simp only [List.nil_append]
      rw [fold_digits_x _ (digits_isDigit _) _ rfl]
      simp [signedInt, Nat.ofDigitChars_ten_toDigits]; omega
  · simp only [List.foldl]
    rw [show pairStep ⟨0, sy, false, sny, false⟩ '+' = ⟨0, sy, false, sny, false⟩ by rfl,
      fold_digits_x _ (digits_isDigit _) _ rfl]
    simp [signedInt, Nat.ofDigitChars_ten_toDigits]; omega

theorem fold_y (y : Int) (cs : List Char) (hp : Printed y cs) (st : PairState)
    (hc : st.comma = true) (h0 : st.y = 0) (hn : st.negY = false) :
    let st' := cs.foldl pairStep st
    signedInt st'.negY st'.y = y ∧ st'.x = st.x ∧ st'.negX = st.negX := by
  obtain ⟨sx, sy, snx, sny, scomma⟩ := st
  simp only at hc h0 hn; subst hc h0 hn
  rcases hp with rfl | ⟨hy, rfl⟩
  · split <;> rename_i hneg
    · simp only [List.cons_append, List.nil_append, List.foldl]
      rw [show pairStep ⟨sx, 0, snx, false, true⟩ '-' = ⟨sx, 0, snx, true, true⟩ by rfl,
        fold_digits_y _ (digits_isDigit _) _ rfl]
      simp [signedInt, Nat.ofDigitChars_ten_toDigits]; omega
    · simp only [List.nil_append]
      rw [fold_digits_y _ (digits_isDigit _) _ rfl]
      simp [signedInt, Nat.ofDigitChars_ten_toDigits]; omega
  · simp only [List.foldl]
    rw [show pairStep ⟨sx, 0, snx, false, true⟩ '+' = ⟨sx, 0, snx, false, true⟩ by rfl,
      fold_digits_y _ (digits_isDigit _) _ rfl]
    simp [signedInt, Nat.ofDigitChars_ten_toDigits]; omega

theorem readPair_printed (x y : Int) (sx sy : String) (hx : Printed x sx.toList)
    (hy : Printed y sy.toList) : readPair (sx ++ "," ++ sy) = (x, y) := by
  unfold readPair
  rw [String.foldl_eq_foldl_toList, String.toList_append, String.toList_append, List.foldl_append,
    List.foldl_append]
  obtain ⟨ex, hc, hy0, hny⟩ := fold_x x _ hx {} rfl rfl rfl
  generalize List.foldl pairStep {} sx.toList = s1 at ex hc hy0 hny
  have hcomma : List.foldl pairStep s1 [','] = { s1 with comma := true } := by
    simp [pairStep]
  simp only [show (",").toList = [','] from rfl, hcomma]
  obtain ⟨ey, hxx, hnx⟩ := fold_y y _ hy { s1 with comma := true } rfl (by simpa using hy0)
    (by simpa using hny)
  simp only at hxx hnx
  rw [Prod.ext_iff]; exact ⟨by rw [hxx, hnx]; exact ex, ey⟩

/-! ### Lines -/

/-- The words of a line: `Spec.Line.words`, on the lines of the solution. -/
def words : Line → List String
  | (n, .absolute x y) => [n, "is", "at", s!"{x},{y}"]
  | (n, .relative dx dy r) => [n, "is", s!"{signed dx},{signed dy}", "from", r]
  | (n, .between a b) => [n, "is", "between", a, "and", b]

theorem readLine_words (l : Line) : readLine (words l) = some l := by
  obtain ⟨n, i⟩ := l
  cases i with
  | absolute x y =>
    show readLine [n, "is", "at", toString x ++ "," ++ toString y] = _
    simp only [readLine, readPair_printed x y _ _ (printed_toString x) (printed_toString y)]
  | relative dx dy r =>
    show readLine [n, "is", signed dx ++ "," ++ signed dy, "from", r] = _
    simp only [readLine, readPair_printed dx dy _ _ (printed_signed dx) (printed_signed dy)]
  | between a b => rfl

theorem parse_eq (input : String) (lines : List Line)
    (h : (input.splitOn "\n").map (·.splitOn " ") = lines.map words ++ [[""]]) :
    parse input = lines := by
  rw [parse, split_eq, h, List.filterMap_append, List.filterMap_map]
  have h1 : (readLine ∘ words) = some := funext readLine_words
  rw [h1, List.filterMap_some, show List.filterMap readLine [[""]] = [] from rfl, List.append_nil]

/-! ## Linear combinations -/

theorem intCast_eq_zero {a : Int} : (a : Rat) = 0 ↔ a = 0 := by
  rw [← Rat.intCast_zero, Rat.intCast_inj]

/-- The value of `e`, names valued by `f`. -/
def val (f : Name → Rat) : Expr → Rat
  | [] => 0
  | (v, c) :: e => (c : Rat) * f v + val f e

def keys (e : Expr) : List Name := e.map Prod.fst

theorem val_addTerm (f : Name → Rat) (v : Name) (c : Int) (e : Expr) :
    val f (addTerm v c e) = val f e + c * f v := by
  induction e with
  | nil =>
    simp only [addTerm]
    split <;> rename_i h
    · simp at h; subst h; simp [val]
    · simp [val]
  | cons t e ih =>
    obtain ⟨w, d⟩ := t
    simp only [addTerm]
    split <;> rename_i hw
    · have hw : w = v := by simpa using hw
      subst hw
      split <;> rename_i hs
      · have hs : ((d + c : Int) : Rat) = 0 := by simp at hs; simp [hs]
        rw [Rat.intCast_add] at hs
        simp only [val]; grind
      · simp only [val, Rat.intCast_add]; grind
    · simp only [val, ih]; grind

theorem val_map (f : Name → Rat) (a : Int) (e : Expr) :
    val f (e.map fun (v, c) => (v, a * c)) = a * val f e := by
  induction e with
  | nil => simp [val]
  | cons t e ih => obtain ⟨v, c⟩ := t; simp only [List.map, val, ih, Rat.intCast_mul]; grind

theorem val_fold (f : Name → Rat) (b : Int) (e acc : Expr) :
    val f (e.foldl (fun r (w, d) => addTerm w (b * d) r) acc) = val f acc + b * val f e := by
  induction e generalizing acc with
  | nil => simp [val]
  | cons t e ih =>
    obtain ⟨w, d⟩ := t
    simp only [List.foldl, ih, val_addTerm, val, Rat.intCast_mul]; grind

theorem val_combine (f : Name → Rat) (a b : Int) (acc e : Expr) :
    val f (combine a b acc e) = a * val f acc + b * val f e := by
  simp only [combine, val_fold, val_map]

/-- A coordinate of an integer vector. -/
def pr (j : Bool) (k : Vec) : Int := if j then k.1 else k.2

theorem pr_add (j : Bool) (a b : Vec) : pr j (Vec.add a b) = pr j a + pr j b := by
  cases j <;> rfl
theorem pr_smul (j : Bool) (c : Int) (a : Vec) : pr j (Vec.smul c a) = c * pr j a := by
  cases j <;> rfl

/-- What `subst` computes: the whole is scaled by a nonzero `λ`. -/
theorem subst_val (look : Name → Option Row) (hd : ∀ v r, look v = some r → r.d ≠ 0)
    (e acc : Expr) (k : Vec) (m : Int) :
    ∃ l : Int, l ≠ 0 ∧ (subst look acc e k m).2.2 = l * m ∧ ∀ j f,
      (∀ v r, look v = some r → (r.d : Rat) * f v = pr j r.k + val f r.e) →
      (pr j (subst look acc e k m).2.1 : Rat) + val f (subst look acc e k m).1
        = l * ((pr j k : Rat) + val f acc + m * val f e) := by
  induction e generalizing acc k m with
  | nil => exact ⟨1, by decide, by simp [subst], fun j f _ => by simp [subst, val]⟩
  | cons t e ih =>
    obtain ⟨v, c⟩ := t
    simp only [subst]
    split <;> rename_i hl
    · obtain ⟨l, hl0, hm, hv⟩ := ih (addTerm v (m * c) acc) k m
      refine ⟨l, hl0, hm, fun j f hrows => ?_⟩
      rw [hv j f hrows, val_addTerm, Rat.intCast_mul]; simp only [val]; grind
    · rename_i r
      have hr := hd v r hl
      have hg : ((Int.gcd r.d (m * c) : Nat) : Int) ∣ r.d := Int.gcd_dvd_left _ _
      have hg' : ((Int.gcd r.d (m * c) : Nat) : Int) ∣ m * c := Int.gcd_dvd_right _ _
      have ha := Int.ediv_mul_cancel hg
      have hb := Int.ediv_mul_cancel hg'
      generalize ((Int.gcd r.d (m * c) : Nat) : Int) = g at ha hb
      generalize hA : r.d / g = a at ha
      generalize hB : m * c / g = b at hb
      have ha0 : a ≠ 0 := by rintro rfl; simp at ha; exact hr ha.symm
      have hab : b * r.d = a * (m * c) := by rw [← ha, ← hb]; grind
      obtain ⟨l, hl0, hm, hv⟩ := ih (combine a b acc r.e) (Vec.add (k.smul a) (r.k.smul b)) (a * m)
      refine ⟨l * a, Int.mul_ne_zero hl0 ha0, by rw [hm]; grind, fun j f hrows => ?_⟩
      have hrow := hrows v r hl
      have hab' : (b : Rat) * r.d = a * (m * c) := by
        rw [← Rat.intCast_mul, ← Rat.intCast_mul, ← Rat.intCast_mul, hab]
      rw [hv j f hrows, val_combine, pr_add, pr_smul, pr_smul]
      simp only [val, Rat.intCast_add, Rat.intCast_mul]
      grind

/-! ### Names and normal form -/

theorem keys_addTerm {x v : Name} {c : Int} {e : Expr} (h : x ∈ keys (addTerm v c e)) :
    x = v ∨ x ∈ keys e := by
  induction e with
  | nil =>
    simp only [addTerm] at h
    split at h <;> simp_all [keys]
  | cons t e ih =>
    obtain ⟨w, d⟩ := t
    simp only [addTerm] at h
    split at h
    · split at h <;> simp_all [keys]
    · simp only [keys, List.map_cons, List.mem_cons] at h ⊢
      rcases h with h | h
      · exact Or.inr (Or.inl h)
      · rcases ih h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)

/-- No name twice, no zero coefficient. -/
def NZ (e : Expr) : Prop := (keys e).Nodup ∧ ∀ p ∈ e, p.2 ≠ 0

theorem nz_addTerm {v : Name} {c : Int} {e : Expr} (h : NZ e) : NZ (addTerm v c e) := by
  induction e with
  | nil =>
    simp only [addTerm]
    split <;> rename_i hc
    · exact ⟨List.nodup_nil, by simp⟩
    · exact ⟨by simp [keys], by simpa using hc⟩
  | cons t e ih =>
    obtain ⟨w, d⟩ := t
    obtain ⟨hnd, hnz⟩ := h
    simp only [keys, List.map_cons, List.nodup_cons] at hnd
    have he : NZ e := ⟨hnd.2, fun p hp => hnz p (List.mem_cons_of_mem _ hp)⟩
    simp only [addTerm]
    split <;> rename_i hw
    · split <;> rename_i hs
      · exact he
      · refine ⟨?_, ?_⟩
        · simp only [keys, List.map_cons, List.nodup_cons]; exact hnd
        · intro p hp
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hp
          · simpa using hs
          · exact hnz p (List.mem_cons_of_mem _ hp)
    · obtain ⟨ih1, ih2⟩ := ih he
      refine ⟨?_, ?_⟩
      · simp only [keys, List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih1⟩
        rcases keys_addTerm hm with h | h
        · simp at hw; exact hw h
        · exact hnd.1 h
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact hnz _ List.mem_cons_self
        · exact ih2 p hp

theorem keys_fold {x : Name} {b : Int} {e acc : Expr}
    (h : x ∈ keys (e.foldl (fun r (w, d) => addTerm w (b * d) r) acc)) :
    x ∈ keys acc ∨ x ∈ keys e := by
  induction e generalizing acc with
  | nil => exact Or.inl h
  | cons t e ih =>
    obtain ⟨w, d⟩ := t
    rcases ih h with h | h
    · rcases keys_addTerm h with rfl | h
      · exact Or.inr (by simp [keys])
      · exact Or.inl h
    · exact Or.inr (by simp [keys] at h ⊢; exact Or.inr h)

theorem nz_fold {b : Int} {e acc : Expr} (h : NZ acc) :
    NZ (e.foldl (fun r (w, d) => addTerm w (b * d) r) acc) := by
  induction e generalizing acc with
  | nil => exact h
  | cons t e ih => exact ih (nz_addTerm h)

theorem keys_map (a : Int) (e : Expr) : keys (e.map fun (v, c) => (v, a * c)) = keys e := by
  induction e with
  | nil => rfl
  | cons t e ih => simp [keys] at ih ⊢; try exact ih

theorem keys_combine {x : Name} {a b : Int} {acc e : Expr} (h : x ∈ keys (combine a b acc e)) :
    x ∈ keys acc ∨ x ∈ keys e := by
  rcases keys_fold h with h | h
  · rw [keys_map] at h; exact Or.inl h
  · exact Or.inr h

theorem nz_combine {a b : Int} {acc e : Expr} (ha : a ≠ 0) (h : NZ acc) :
    NZ (combine a b acc e) := by
  apply nz_fold
  refine ⟨by rw [keys_map]; exact h.1, fun p hp => ?_⟩
  simp only [List.mem_map] at hp
  obtain ⟨⟨v, c⟩, hm, rfl⟩ := hp
  exact Int.mul_ne_zero ha (h.2 _ hm)

/-- The names left by `subst`: from `acc`, or from `e` without a row, or from the rows used. -/
theorem keys_subst (look : Name → Option Row) (e acc : Expr) (k : Vec) (m : Int) {x : Name}
    (h : x ∈ keys (subst look acc e k m).1) :
    x ∈ keys acc ∨ (x ∈ keys e ∧ look x = none) ∨
      ∃ v r, v ∈ keys e ∧ look v = some r ∧ x ∈ keys r.e := by
  induction e generalizing acc k m with
  | nil => exact Or.inl h
  | cons t e ih =>
    obtain ⟨v, c⟩ := t
    simp only [subst] at h
    split at h <;> rename_i hl
    · rcases ih _ _ _ h with h | h | ⟨u, r, hu, hr, hx⟩
      · rcases keys_addTerm h with rfl | h
        · exact Or.inr (Or.inl ⟨by simp [keys], hl⟩)
        · exact Or.inl h
      · exact Or.inr (Or.inl ⟨by simp [keys] at h ⊢; exact Or.inr h.1, h.2⟩)
      · exact Or.inr (Or.inr ⟨u, r, by simp [keys] at hu ⊢; exact Or.inr hu, hr, hx⟩)
    · rename_i r
      rcases ih _ _ _ h with h | h | ⟨u, r', hu, hr, hx⟩
      · rcases keys_combine h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr ⟨v, r, by simp [keys], hl, h⟩)
      · exact Or.inr (Or.inl ⟨by simp [keys] at h ⊢; exact Or.inr h.1, h.2⟩)
      · exact Or.inr (Or.inr ⟨u, r', by simp [keys] at hu ⊢; exact Or.inr hu, hr, hx⟩)

theorem nz_subst (look : Name → Option Row) (hd : ∀ v r, look v = some r → r.d ≠ 0)
    (e acc : Expr) (k : Vec) (m : Int) (h : NZ acc) : NZ (subst look acc e k m).1 := by
  induction e generalizing acc k m with
  | nil => exact h
  | cons t e ih =>
    obtain ⟨v, c⟩ := t
    simp only [subst]
    split <;> rename_i hl
    · exact ih _ _ _ (nz_addTerm h)
    · rename_i r
      apply ih
      apply nz_combine _ h
      have hr := hd v r hl
      have ha := Int.ediv_mul_cancel (Int.gcd_dvd_left r.d (m * c))
      intro h0; rw [h0] at ha; simp at ha; exact hr ha.symm

/-! ### Rows -/

/-- A coordinate of a point. -/
def fj (j : Bool) (pos : Name → Rat × Rat) (n : Name) : Rat := if j then (pos n).1 else (pos n).2

/-- `pos` agrees with the row `r` of `u`. -/
def RowOK (pos : Name → Rat × Rat) (u : Name) (r : Row) : Prop :=
  ∀ j, (r.d : Rat) * fj j pos u = pr j r.k + val (fj j pos) r.e

def RowsHold (rows : Std.HashMap Name Row) (pos : Name → Rat × Rat) : Prop :=
  ∀ u r, rows[u]? = some r → RowOK pos u r

theorem getElem?_insert_str {β : Type} (m : Std.HashMap Name β) (k a : Name) (v : β) :
    (m.insert k v)[a]? = if k = a then some v else m[a]? := by
  rw [Std.HashMap.getElem?_insert]; simp

theorem getD_insert_str {β : Type} (m : Std.HashMap Name β) (k a : Name) (v d : β) :
    (m.insert k v).getD a d = if k = a then v else m.getD a d := by
  rw [Std.HashMap.getD_insert]; simp

theorem rowsHold_insert {rows : Std.HashMap Name Row} {u : Name} {r r' : Row}
    {pos : Name → Rat × Rat} (hu : rows[u]? = some r) (h : RowOK pos u r' ↔ RowOK pos u r) :
    RowsHold (rows.insert u r') pos ↔ RowsHold rows pos := by
  constructor
  · intro H v q hv
    by_cases e : u = v
    · subst e; rw [hu] at hv; cases hv; exact h.mp (H u r' (by simp))
    · exact H v q (by rw [getElem?_insert_str, ite_eq_right e]; exact hv)
  · intro H v q hv
    rw [getElem?_insert_str] at hv
    split at hv
    · rename_i e; subst e; cases hv; exact h.mpr (H u r hu)
    · exact H v q hv

/-- Replacing `w` by its row in the row of `u` keeps the row's meaning, when `w`'s row holds. -/
theorem elim_row {w u : Name} {rw r : Row} (hd : rw.d ≠ 0) :
    let s := subst (fun v => if v == w then some rw else none) [] r.e r.k 1
    ∃ l : Int, l ≠ 0 ∧ s.2.2 = l ∧ ∀ pos, RowOK pos w rw →
      (RowOK pos u ⟨s.2.2 * r.d, s.1, s.2.1⟩ ↔ RowOK pos u r) := by
  intro s
  obtain ⟨l, hl0, hm, hv⟩ := subst_val (fun v => if v == w then some rw else none)
    (fun v q h => by split at h <;> simp_all) r.e [] r.k 1
  have hm' : s.2.2 = l := hm.trans (Int.mul_one l)
  refine ⟨l, hl0, hm', fun pos hw => ?_⟩
  have hl : (l : Rat) ≠ 0 := by simpa using hl0
  have key : ∀ j, (pr j s.2.1 : Rat) + val (fj j pos) s.1 = l * ((pr j r.k : Rat) + val (fj j pos) r.e) := by
    intro j
    have := hv j (fj j pos) (fun v q h => by
      split at h
      · rename_i e; simp at e; subst e; cases h; exact hw j
      · cases h)
    simp only [val] at this; rw [this]; grind
  simp only [RowOK, hm', Rat.intCast_mul]
  constructor
  · intro H j; have := H j; rw [key j] at this
    grind
  · intro H j; rw [key j, ← H j]; grind

/-- While `w`'s users are processed: the rows of `R`, some with `w` replaced. -/
structure ElimInv (w : Name) (rw : Row) (R : Std.HashMap Name Row)
    (U : Std.HashMap Name (List Name)) (rows : Std.HashMap Name Row) (rem : List Name) : Prop where
  dom : ∀ x : Name, rows[x]? = none ↔ R[x]? = none
  d : ∀ (u : Name) (r : Row), rows[u]? = some r → r.d ≠ 0
  free : ∀ (u : Name) (r : Row), rows[u]? = some r → ∀ x ∈ keys r.e, R[x]? = none
  users : ∀ (u : Name) (r : Row), rows[u]? = some r → ∀ x ∈ keys r.e, x ≠ w → u ∈ U.getD x []
  pending : ∀ (u : Name) (r : Row), rows[u]? = some r → w ∈ keys r.e → u ∈ rem
  sem : ∀ pos, RowOK pos w rw → (RowsHold rows pos ↔ RowsHold R pos)

theorem elim_fold {w : Name} {rw : Row} {R : Std.HashMap Name Row}
    {U : Std.HashMap Name (List Name)} {us : List Name} (hd : rw.d ≠ 0)
    (hfree : ∀ x ∈ keys rw.e, R[x]? = none) (hw : w ∉ keys rw.e)
    (hU : ∀ x ∈ keys rw.e, ∀ u ∈ us, u ∈ U.getD x []) :
    ∀ (rem : List Name) (rows : Std.HashMap Name Row), (∀ u ∈ rem, u ∈ us) →
      ElimInv w rw R U rows rem → ElimInv w rw R U (rem.foldl (elimIn w rw) rows) [] := by
  intro rem
  induction rem with
  | nil => intro rows _ h; exact h
  | cons u rem ih =>
    intro rows hsub h
    simp only [List.foldl]
    apply ih _ (fun v hv => hsub v (List.mem_cons_of_mem _ hv))
    simp only [elimIn]
    split <;> rename_i hu
    · exact { h with
        pending := fun v r hv hwv => by
          rcases List.mem_cons.mp (h.pending v r hv hwv) with e | e
          · subst e; rw [hu] at hv; cases hv
          · exact e }
    · rename_i r
      obtain ⟨l, hl0, hm, hsem⟩ := elim_row (u := u) (r := r) hd
      generalize hs : subst (fun v => if v == w then some rw else none) [] r.e r.k 1 = s at hm hsem
      obtain ⟨e', k', m'⟩ := s
      simp only at hm hsem ⊢
      subst hm
      have hkeys : ∀ x ∈ keys e', (x ∈ keys r.e ∧ x ≠ w) ∨ x ∈ keys rw.e := by
        intro x hx
        have := keys_subst (fun v => if v == w then some rw else none) r.e [] r.k 1
          (x := x) (by rw [hs]; exact hx)
        rcases this with h1 | ⟨h1, h2⟩ | ⟨v, q, _, hq, hx⟩
        · simp [keys] at h1
        · left; refine ⟨h1, fun e => ?_⟩; subst e; simp at h2
        · right; split at hq
          · cases hq; exact hx
          · cases hq
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x; rw [getElem?_insert_str]; split
        · rename_i e; subst e; simp only [reduceCtorEq, false_iff]
          intro hx; have := (h.dom u).mpr hx; rw [hu] at this; cases this
        · exact h.dom x
      · intro v q hv; rw [getElem?_insert_str] at hv; split at hv
        · cases hv; exact Int.mul_ne_zero hl0 (h.d u r hu)
        · exact h.d v q hv
      · intro v q hv x hx; rw [getElem?_insert_str] at hv; split at hv
        · cases hv; rcases hkeys x hx with ⟨h1, _⟩ | h1
          · exact h.free u r hu x h1
          · exact hfree x h1
        · exact h.free v q hv x hx
      · intro v q hv x hx hxw; rw [getElem?_insert_str] at hv; split at hv
        · rename_i e; subst e; cases hv; rcases hkeys x hx with ⟨h1, _⟩ | h1
          · exact h.users u r hu x h1 hxw
          · exact hU x h1 u (hsub u List.mem_cons_self)
        · exact h.users v q hv x hx hxw
      · intro v q hv hwq; rw [getElem?_insert_str] at hv; split at hv
        · cases hv; rcases hkeys w hwq with ⟨_, h1⟩ | h1
          · exact absurd rfl h1
          · exact absurd h1 hw
        · rename_i e
          rcases List.mem_cons.mp (h.pending v q hv hwq) with e' | e'
          · exact absurd e'.symm e
          · exact e'
      · intro pos hpos
        rw [rowsHold_insert hu (hsem pos hpos)]
        exact h.sem pos hpos

theorem users_fold (w : Name) (us : List Name) (x u : Name) :
    ∀ (ws : Expr) (U : Std.HashMap Name (List Name)),
      let U' := ws.foldl (fun m (v, _) => m.insert v (w :: us ++ m.getD v [])) U
      (u ∈ U.getD x [] → u ∈ U'.getD x []) ∧ (x ∈ keys ws → u = w ∨ u ∈ us → u ∈ U'.getD x []) := by
  intro ws
  induction ws with
  | nil => intro U; exact ⟨id, fun h => by simp [keys] at h⟩
  | cons t ws ih =>
    intro U
    obtain ⟨v, c⟩ := t
    obtain ⟨ih1, ih2⟩ := ih (U.insert v (w :: us ++ U.getD v []))
    simp only [List.foldl]
    refine ⟨fun h => ih1 ?_, fun hx hu => ?_⟩
    · rw [getD_insert_str]; split
      · rename_i e; subst e; simp [h]
      · exact h
    · simp only [keys, List.map_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · apply ih1; rw [getD_insert_str, ite_eq_left rfl]
        rcases hu with rfl | hu
        · simp
        · simp [hu]
      · exact ih2 hx hu

theorem pick_mem (users : Std.HashMap Name (List Name)) (t : Name × Int) (e : Expr) :
    pick users t e ∈ t :: e := by
  unfold pick
  suffices ∀ (e : Expr) (b : Name × Int) (s : Expr), b ∈ s → (∀ x ∈ e, x ∈ s) →
      e.foldl (fun b t => if (users.getD t.1 []).length < (users.getD b.1 []).length then t else b) b ∈ s by
    exact this e t (t :: e) List.mem_cons_self (fun x hx => List.mem_cons_of_mem _ hx)
  intro e
  induction e with
  | nil => intro b s hb _; exact hb
  | cons x e ih =>
    intro b s hb hs
    simp only [List.foldl]
    apply ih _ _ _ (fun y hy => hs y (List.mem_cons_of_mem _ hy))
    split
    · exact hs x List.mem_cons_self
    · exact hb

theorem val_filter (f : Name → Rat) {w : Name} {c : Int} :
    ∀ (e : Expr), (keys e).Nodup → (w, c) ∈ e →
      val f e = c * f w + val f (e.filter (·.1 != w)) := by
  intro e
  induction e with
  | nil => intro _ h; cases h
  | cons t e ih =>
    obtain ⟨v, d⟩ := t
    intro hnd hm
    simp only [keys, List.map_cons, List.nodup_cons] at hnd
    by_cases hv : v = w
    · subst hv
      have hfil : e.filter (·.1 != v) = e := by
        apply List.filter_eq_self.mpr
        intro p hp; simp only [bne_iff_ne, ne_eq]
        intro e'; apply hnd.1; rw [← e']; exact List.mem_map_of_mem hp
      rcases List.mem_cons.mp hm with h | h
      · cases h; simp [val, hfil]
      · exact absurd (List.mem_map_of_mem (f := Prod.fst) h) hnd.1
    · have hm' : (w, c) ∈ e := by
        rcases List.mem_cons.mp hm with h | h
        · cases h; exact absurd rfl hv
        · exact h
      simp only [List.filter_cons, bne_iff_ne, ne_eq, hv, not_false_eq_true,
        ↓reduceIte, val, ih hnd.2 hm']
      grind

theorem keys_filter {x w : Name} {e : Expr} (h : x ∈ keys (e.filter (·.1 != w))) :
    x ∈ keys e ∧ x ≠ w := by
  simp only [keys, List.mem_map, List.mem_filter, bne_iff_ne, ne_eq] at h
  obtain ⟨p, ⟨hp, hw⟩, rfl⟩ := h
  exact ⟨List.mem_map_of_mem hp, hw⟩

theorem rowsHold_insert_new {rows : Std.HashMap Name Row} {u : Name} {r : Row}
    {pos : Name → Rat × Rat} (hu : rows[u]? = none) :
    RowsHold (rows.insert u r) pos ↔ RowOK pos u r ∧ RowsHold rows pos := by
  constructor
  · intro H
    refine ⟨H u r (by simp), fun v q hv => H v q ?_⟩
    rw [getElem?_insert_str, ite_eq_right (fun e => by subst e; rw [hu] at hv; cases hv)]; exact hv
  · rintro ⟨h1, h2⟩ v q hv
    rw [getElem?_insert_str] at hv; split at hv
    · rename_i e; subst e; cases hv; exact h1
    · exact h2 v q hv

/-! ### The system -/

def EqHolds (pos : Name → Rat × Rat) (q : Expr × Vec) : Prop :=
  ∀ j, (pr j q.2 : Rat) + val (fj j pos) q.1 = 0

/-- What `System.add` keeps true, `E` being the equations added so far. -/
structure Inv (s : System) (E : List (Expr × Vec)) : Prop where
  d : ∀ (u : Name) (r : Row), s.rows[u]? = some r → r.d ≠ 0
  free : ∀ (u : Name) (r : Row), s.rows[u]? = some r → ∀ x ∈ keys r.e, s.rows[x]? = none
  users : ∀ (u : Name) (r : Row), s.rows[u]? = some r → ∀ x ∈ keys r.e, u ∈ s.users.getD x []
  sem : ∀ pos, (∀ q ∈ E, EqHolds pos q) ↔ (s.bad = false ∧ RowsHold s.rows pos)

theorem inv_empty : Inv {} [] where
  d := by simp
  free := by simp
  users := by simp
  sem := fun pos => by simp [RowsHold]

theorem add_inv {s : System} {E : List (Expr × Vec)} {e : Expr} {k : Vec} (h : Inv s E) :
    Inv (s.add e k) (E ++ [(e, k)]) := by
  obtain ⟨rows, users, bad⟩ := s
  have hd : ∀ (v : Name) (r : Row), rows[v]? = some r → r.d ≠ 0 := h.d
  have hfree0 : ∀ (u : Name) (r : Row), rows[u]? = some r → ∀ x ∈ keys r.e, rows[x]? = none :=
    h.free
  have husers0 : ∀ (u : Name) (r : Row), rows[u]? = some r → ∀ x ∈ keys r.e,
      u ∈ users.getD x [] := h.users
  have hsem0 : ∀ pos, (∀ q ∈ E, EqHolds pos q) ↔ (bad = false ∧ RowsHold rows pos) := h.sem
  obtain ⟨l, hl0, -, hv⟩ := subst_val (fun x => rows[x]?) hd e [] k 1
  have hkeys := fun x => keys_subst (fun x => rows[x]?) e [] k 1 (x := x)
  have hnz := nz_subst (fun x => rows[x]?) hd e [] k 1 ⟨List.nodup_nil, by simp⟩
  -- The new equation, once the rows hold, is `k' + acc = 0`; its names are free.
  have heq : ∀ pos, RowsHold rows pos → (EqHolds pos (e, k) ↔
      ∀ j, (pr j (subst (fun x => rows[x]?) [] e k 1).2.1 : Rat)
        + val (fj j pos) (subst (fun x => rows[x]?) [] e k 1).1 = 0) := by
    intro pos hrows
    have H := fun j => hv j (fj j pos) (fun v r hr => hrows v r hr j)
    simp only [EqHolds, val] at H ⊢
    constructor
    · intro he j; rw [H j]; have := he j; grind
    · intro ha j; have := ha j; rw [H j] at this
      have hl : (l : Rat) ≠ 0 := by simpa using hl0
      grind
  have hfree : ∀ x ∈ keys (subst (fun x => rows[x]?) [] e k 1).1, rows[x]? = none := by
    intro x hx
    rcases hkeys x hx with h1 | ⟨_, h2⟩ | ⟨v, r, _, hr, hx⟩
    · simp [keys] at h1
    · exact h2
    · exact hfree0 v r hr x hx
  dsimp only [System.add]
  split
  next k' m' hS =>
    rw [hS] at heq hfree hnz
    simp only at heq
    refine ⟨hd, hfree0, husers0, fun pos => ?_⟩
    simp only [List.mem_append, List.mem_singleton, Bool.or_eq_false_iff, bne_eq_false_iff_eq]
    constructor
    · intro H
      have h1 := (hsem0 pos).mp (fun q hq => H q (Or.inl hq))
      have h2 := (heq pos h1.2).mp (H _ (Or.inr rfl))
      refine ⟨⟨h1.1, ?_⟩, h1.2⟩
      have a := h2 true; have b := h2 false
      simp only [val, pr, ite_true, Bool.false_eq_true, ite_false] at a b
      obtain ⟨k1, k2⟩ := k'
      simp only at a b
      have a' : k1 = 0 := intCast_eq_zero.mp (by simpa using a)
      have b' : k2 = 0 := intCast_eq_zero.mp (by simpa using b)
      rw [a', b']
    · rintro ⟨⟨hb, hk⟩, hrows⟩ q hq
      rcases hq with hq | rfl
      · exact (hsem0 pos).mpr ⟨hb, hrows⟩ q hq
      · apply (heq pos hrows).mpr; intro j; subst hk; cases j <;> simp [pr, val]
  next t e1 k' m' hS =>
    rw [hS] at heq hfree hnz
    simp only at heq hfree hnz
    have hmem := pick_mem users t e1
    generalize pick users t e1 = P at hmem ⊢
    obtain ⟨w, c⟩ := P
    simp only
    have hc : c ≠ 0 := hnz.2 _ hmem
    have hwk : w ∈ keys (t :: e1) := List.mem_map_of_mem (f := Prod.fst) hmem
    have hw_free : rows[w]? = none := hfree w hwk
    have hrw_free : ∀ x ∈ keys ((t :: e1).filter (·.1 != w)), rows[x]? = none :=
      fun x hx => hfree x (keys_filter hx).1
    have hw_not : w ∉ keys ((t :: e1).filter (·.1 != w)) := fun hx => (keys_filter hx).2 rfl
    have hrow : ∀ pos, RowOK pos w ⟨-c, (t :: e1).filter (·.1 != w), k'⟩ ↔
        ∀ j, (pr j k' : Rat) + val (fj j pos) (t :: e1) = 0 := by
      intro pos
      simp only [RowOK]
      refine forall_congr' fun j => ?_
      rw [val_filter _ _ hnz.1 hmem, Rat.intCast_neg]
      constructor <;> intro h <;> grind
    have hU := fun x u => users_fold w (users.getD w []) x u
      ((t :: e1).filter (·.1 != w)) users
    simp only at hU
    have E1 := elim_fold (w := w) (rw := ⟨-c, (t :: e1).filter (·.1 != w), k'⟩) (R := rows)
      (us := users.getD w []) (by simpa using hc) hrw_free hw_not
      (fun x hx u hu => (hU x u).2 hx (Or.inr hu)) (users.getD w []) rows (fun _ h => h)
      { dom := fun _ => Iff.rfl, d := hd, free := hfree0,
        users := fun u r hu x hx _ => (hU x u).1 (husers0 u r hu x hx),
        pending := fun u r hu hx => husers0 u r hu w hx,
        sem := fun _ _ => Iff.rfl }
    have hw1 := (E1.dom w).mpr hw_free
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u r hu
      simp only at hu
      rw [getElem?_insert_str] at hu; split at hu
      · cases hu; simpa using hc
      · exact E1.d u r hu
    · intro u r hu x hx
      simp only at hu ⊢
      have hxw : x ≠ w := by
        rw [getElem?_insert_str] at hu; split at hu
        · cases hu; exact fun e => hw_not (e ▸ hx)
        · exact fun e => by subst e; exact absurd (E1.pending u r hu hx) (by simp)
      rw [getElem?_insert_str, ite_eq_right (Ne.symm hxw), E1.dom x]
      rw [getElem?_insert_str] at hu; split at hu
      · cases hu; exact hrw_free x hx
      · exact E1.free u r hu x hx
    · intro u r hu x hx
      simp only at hu ⊢
      rw [getElem?_insert_str] at hu; split at hu
      · rename_i e; cases hu; exact e ▸ (hU x w).2 hx (Or.inl rfl)
      · exact E1.users u r hu x hx (fun e => by subst e; exact absurd (E1.pending u r hu hx) (by simp))
    · intro pos
      simp only [List.mem_append, List.mem_singleton]
      rw [rowsHold_insert_new hw1]
      constructor
      · intro H
        have h1 := (hsem0 pos).mp (fun q hq => H q (Or.inl hq))
        have h2 := (heq pos h1.2).mp (H _ (Or.inr rfl))
        have hr := (hrow pos).mpr h2
        exact ⟨h1.1, hr, (E1.sem pos hr).mpr h1.2⟩
      · rintro ⟨hb, hr, hrows⟩ q hq
        have hR := (E1.sem pos hr).mp hrows
        rcases hq with hq | rfl
        · exact (hsem0 pos).mpr ⟨hb, hR⟩ q hq
        · exact (heq pos hR).mpr ((hrow pos).mp hr)

theorem solve_inv (lines : List Line) : Inv (solve lines) (lines.map Line.eqn) := by
  suffices ∀ (ls : List Line) (s : System) (E : List (Expr × Vec)), Inv s E →
      Inv (ls.foldl (fun s l => s.add l.eqn.1 l.eqn.2) s) (E ++ ls.map Line.eqn) by
    simpa [solve] using this lines {} [] inv_empty
  intro ls
  induction ls with
  | nil => intro s E h; simpa using h
  | cons l ls ih =>
    intro s E h
    simp only [List.foldl, List.map_cons]
    have := ih _ _ (add_inv (e := l.eqn.1) (k := l.eqn.2) h)
    simpa using this

/-! ### Lines -/

/-- `pos` agrees with a line: the statement of `Spec.Solution`, on the lines of the solution. -/
def Holds (pos : Name → Rat × Rat) : Line → Prop
  | (n, .absolute x y) => pos n = ((x : Rat), (y : Rat))
  | (n, .relative dx dy r) => pos n = ((pos r).1 + dx, (pos r).2 + dy)
  | (n, .between a b) =>
    pos n = (((pos a).1 + (pos b).1) / ((2 : Nat) : Rat), ((pos a).2 + (pos b).2) / ((2 : Nat) : Rat))

theorem holds_iff (pos : Name → Rat × Rat) (l : Line) : Holds pos l ↔ EqHolds pos l.eqn := by
  obtain ⟨n, i⟩ := l
  cases i with
  | absolute x y =>
    simp only [Holds, Line.eqn, EqHolds, val, pr, fj, Prod.ext_iff, Bool.forall_bool, ite_true,
      Bool.false_eq_true, ite_false, Rat.intCast_neg]
    constructor <;> intro h <;> grind
  | relative dx dy r =>
    simp only [Holds, Line.eqn, EqHolds, val, pr, fj, Prod.ext_iff, Bool.forall_bool, ite_true,
      Bool.false_eq_true, ite_false, Rat.intCast_neg]
    constructor <;> intro h <;> grind
  | between a b =>
    simp only [Holds, Line.eqn, EqHolds, val, pr, fj, Prod.ext_iff, Bool.forall_bool, ite_true,
      Bool.false_eq_true, ite_false, Rat.intCast_neg, Rat.intCast_ofNat]
    constructor <;> intro h <;> grind

/-- The lines force `n` to be at `p`. -/
def Forces (lines : List Line) (n : Name) (p : Rat × Rat) : Prop :=
  ∀ pos, (∀ l ∈ lines, Holds pos l) → pos n = p

theorem val_free (f : Name → Rat) (e : Expr) (h : ∀ x ∈ keys e, f x = 0) : val f e = 0 := by
  induction e with
  | nil => rfl
  | cons t e ih =>
    obtain ⟨v, c⟩ := t
    simp only [keys, List.map_cons, List.mem_cons, forall_eq_or_imp] at h
    simp only [val, h.1, ih h.2]; grind

/-- The solution of the solved system with every free name at the origin. -/
def pos0 (rows : Std.HashMap Name Row) (n : Name) : Rat × Rat :=
  match rows[n]? with
  | some r => ((r.k.1 : Rat) / r.d, (r.k.2 : Rat) / r.d)
  | none => (0, 0)

theorem pos0_holds {s : System} {E : List (Expr × Vec)} (h : Inv s E) :
    RowsHold s.rows (pos0 s.rows) := by
  intro u r hu j
  have hd : (r.d : Rat) ≠ 0 := by simpa [intCast_eq_zero] using h.d u r hu
  rw [val_free _ _ (fun x hx => by simp [fj, pos0, h.free u r hu x hx])]
  simp only [fj, pos0, hu, pr]
  cases j <;> simp <;> grind

theorem locate_ok (lines : List Line) (target : Name) (x y : Int)
    (hsol : ∃ pos, ∀ l ∈ lines, Holds pos l) (hp : Forces lines target ((x : Rat), (y : Rat))) :
    locate lines target = (x, y) := by
  have hi := solve_inv lines
  obtain ⟨pos, hpos⟩ := hsol
  have hbad := ((hi.sem pos).mp (fun q hq => by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hq
    exact (holds_iff pos l).mp (hpos l hl))).1
  have h0 := hp (pos0 (solve lines).rows) (fun l hl =>
    (holds_iff _ l).mpr (((hi.sem _).mpr ⟨hbad, pos0_holds hi⟩) _ (List.mem_map_of_mem hl)))
  unfold locate
  simp only [pos0] at h0
  split <;> rename_i hr <;> rw [hr] at h0
  · rename_i r
    have hd : (r.d : Rat) ≠ 0 := by simpa [intCast_eq_zero] using hi.d target r hr
    simp only [Prod.ext_iff] at h0
    obtain ⟨h1, h2⟩ := h0
    have e1 : r.k.1 = x * r.d := Rat.intCast_inj.mp (by rw [Rat.intCast_mul]; grind)
    have e2 : r.k.2 = y * r.d := Rat.intCast_inj.mp (by rw [Rat.intCast_mul]; grind)
    rw [e1, e2, Int.mul_ediv_cancel _ (by simpa [intCast_eq_zero] using hd),
      Int.mul_ediv_cancel _ (by simpa [intCast_eq_zero] using hd)]
  · simp only [Prod.ext_iff] at h0
    obtain ⟨h1, h2⟩ := h0
    rw [Rat.intCast_inj.mp (h1.symm.trans Rat.intCast_zero.symm),
      Rat.intCast_inj.mp (h2.symm.trans Rat.intCast_zero.symm)]

/-! ### Following the lines back -/

def Forced (lines : List Line) (n : Name) (v : Vec) : Prop :=
  Forces lines n ((v.1 : Rat), (v.2 : Rat))

def MemoOK (lines : List Line) (memo : Memo) : Prop :=
  ∀ n v, memo[n]? = some (some v) → Forced lines n v

/-- `ev` only gives forced points, and keeps the memo correct. -/
def EvOK (lines : List Line) (ev : Memo → Name → Memo × Option Vec) : Prop :=
  ∀ memo n, MemoOK lines memo →
    MemoOK lines (ev memo n).1 ∧ ∀ v, (ev memo n).2 = some v → Forced lines n v

theorem defs_mem (lines : List Line) (n : Name) (i : Instr) (h : i ∈ (defs lines).getD n []) :
    (n, i) ∈ lines := by
  unfold defs at h
  suffices ∀ (ls : List Line) (m : Std.HashMap Name (List Instr)),
      i ∈ (ls.foldl (fun m (n, i) => m.insert n (i :: m.getD n [])) m).getD n [] →
      i ∈ m.getD n [] ∨ (n, i) ∈ ls by
    rcases this lines {} h with h | h
    · simp at h
    · exact h
  intro ls
  induction ls with
  | nil => intro m h; exact Or.inl h
  | cons l ls ih =>
    intro m h
    obtain ⟨n', i'⟩ := l
    simp only [List.foldl] at h
    rcases ih _ h with h1 | h1
    · rw [getD_insert_str] at h1
      split at h1
      · rename_i e; subst e
        rcases List.mem_cons.mp h1 with rfl | h2
        · exact Or.inr List.mem_cons_self
        · exact Or.inl h2
      · exact Or.inl h1
    · exact Or.inr (List.mem_cons_of_mem _ h1)

theorem two_mul_half {a : Int} (h : a % 2 = 0) : ((a / 2 : Int) : Rat) = (a : Rat) / ((2 : Nat) : Rat) := by
  have := Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero h)
  have h2 : ((a / 2 * 2 : Int) : Rat) = a := by rw [this]
  rw [Rat.intCast_mul] at h2
  simp only [Rat.intCast_ofNat] at h2 ⊢
  grind

theorem evalInstr_ok {lines : List Line} {ev : Memo → Name → Memo × Option Vec}
    (hev : EvOK lines ev) {n : Name} {i : Instr} (hi : (n, i) ∈ lines) {memo : Memo}
    (hm : MemoOK lines memo) :
    MemoOK lines (evalInstr ev memo i).1 ∧
      ∀ v, (evalInstr ev memo i).2 = some v → Forced lines n v := by
  cases i with
  | absolute x y =>
    refine ⟨hm, fun v hv => ?_⟩
    simp only [evalInstr, Option.some.injEq] at hv; subst hv
    intro pos hpos; exact hpos _ hi
  | relative dx dy r =>
    obtain ⟨h1, h2⟩ := hev memo r hm
    simp only [evalInstr]
    split
    next memo' x y heq =>
      rw [heq] at h1 h2; simp only at h1 h2
      refine ⟨h1, fun v hv => ?_⟩
      simp only [Option.some.injEq] at hv; subst hv
      intro pos hpos
      have hr := h2 _ rfl pos hpos
      have hn : Holds pos (n, .relative dx dy r) := hpos _ hi
      simp only [Holds] at hn; rw [hn, hr]; simp [Rat.intCast_add]
    next memo' heq =>
      rw [heq] at h1; exact ⟨h1, fun v hv => by cases hv⟩
  | between a b =>
    obtain ⟨h1, h2⟩ := hev memo a hm
    simp only [evalInstr]
    split
    next memo' heq =>
      rw [heq] at h1; exact ⟨h1, fun v hv => by cases hv⟩
    next memo' xa ya heq =>
      rw [heq] at h1 h2; simp only at h1 h2
      obtain ⟨h3, h4⟩ := hev memo' b h1
      split
      next memo'' xb yb heq' =>
        rw [heq'] at h3 h4; simp only at h3 h4
        split
        next hpar =>
          refine ⟨h3, fun v hv => ?_⟩
          simp only [Option.some.injEq] at hv; subst hv
          simp only [Bool.and_eq_true, beq_iff_eq] at hpar
          intro pos hpos
          have ha := h2 _ rfl pos hpos
          have hb := h4 _ rfl pos hpos
          have hn : Holds pos (n, .between a b) := hpos _ hi
          simp only [Holds] at hn
          rw [hn, ha, hb]
          simp only [two_mul_half hpar.1, two_mul_half hpar.2, Rat.intCast_add]
        next => exact ⟨h3, fun v hv => by cases hv⟩
      next memo'' heq' =>
        rw [heq'] at h3; exact ⟨h3, fun v hv => by cases hv⟩

theorem evalDefs_ok {lines : List Line} {ev : Memo → Name → Memo × Option Vec}
    (hev : EvOK lines ev) (n : Name) :
    ∀ (is : List Instr) (memo : Memo), (∀ i ∈ is, (n, i) ∈ lines) → MemoOK lines memo →
      MemoOK lines (evalDefs ev n memo is).1 ∧
        ∀ v, (evalDefs ev n memo is).2 = some v → Forced lines n v := by
  intro is
  induction is with
  | nil => intro memo _ hm; exact ⟨hm, fun v hv => by cases hv⟩
  | cons i is ih =>
    intro memo his hm
    obtain ⟨h1, h2⟩ := evalInstr_ok hev (his i List.mem_cons_self) hm
    simp only [evalDefs]
    split
    next memo' v0 heq =>
      rw [heq] at h1 h2; simp only at h1 h2
      refine ⟨fun m v hv => ?_, fun v hv => ?_⟩
      · rw [getElem?_insert_str] at hv; split at hv
        · rename_i e; subst e; simp only [Option.some.injEq] at hv; subst hv; exact h2 _ rfl
        · exact h1 m v hv
      · simp only [Option.some.injEq] at hv; subst hv; exact h2 _ rfl
    next memo' heq =>
      rw [heq] at h1; simp only at h1
      exact ih memo' (fun i hi => his i (List.mem_cons_of_mem _ hi)) h1

theorem evalName_ok (lines : List Line) : ∀ fuel, EvOK lines (evalName (defs lines) fuel) := by
  intro fuel
  induction fuel with
  | zero => intro memo n hm; exact ⟨hm, fun v hv => by cases hv⟩
  | succ fuel ih =>
    intro memo n hm
    simp only [evalName]
    split <;> rename_i hn
    · rename_i r
      refine ⟨hm, fun v hv => ?_⟩
      simp only at hv; subst hv; exact hm n v hn
    · apply evalDefs_ok ih n _ _ (fun i hi => defs_mem lines n i hi)
      intro m v hv
      rw [getElem?_insert_str] at hv; split at hv
      · cases hv
      · exact hm m v hv

/-! ### The answer -/

theorem answer_ok (lines : List Line) (target : Name)
    (hcons : ∀ n p q, Forces lines n p → Forces lines n q → p = q)
    (hx : ∃ x y : Int, Forces lines target ((x : Rat), (y : Rat))) :
    ∃ x y : Int, Forces lines target ((x : Rat), (y : Rat)) ∧ answer lines target = s!"{x},{y}" := by
  obtain ⟨x, y, hp⟩ := hx
  refine ⟨x, y, hp, ?_⟩
  have hsol : ∃ pos, ∀ l ∈ lines, Holds pos l := by
    apply Classical.byContradiction
    intro hno
    have := hcons target (0, 0) (1, 0) (fun pos h => absurd ⟨pos, h⟩ hno)
      (fun pos h => absurd ⟨pos, h⟩ hno)
    simp [Prod.ext_iff] at this
  unfold answer
  cases hv : (evalName (defs lines) (lines.length + 1) {} target).2 with
  | some v =>
    have hf := ((evalName_ok lines (lines.length + 1)) {} target (by simp [MemoOK])).2 v hv
    have := hcons target _ _ hf hp
    obtain ⟨v1, v2⟩ := v
    simp only [Prod.ext_iff] at this
    rw [Rat.intCast_inj.mp this.1, Rat.intCast_inj.mp this.2]
  | none =>
    simp only
    rw [locate_ok lines target x y hsol hp]


/-! ## The two parts

The statements of `Spec.lean`, on any type of lines `L` translated by `tr` into the lines of
the solution, `wordsL` and `sol` agreeing with `words` and `Holds`. -/

theorem part_ok {L : Type} (tr : L → Line) (wordsL : L → List String)
    (sol : List L → (Name → Rat × Rat) → Prop)
    (hw : ∀ l, wordsL l = words (tr l)) (hs : ∀ ls pos, sol ls pos ↔ ∀ l ∈ ls, Holds pos (tr l))
    (target : Name) (input : String) (lines : List L)
    (hparsed : (input.splitOn "\n").map (·.splitOn " ") = lines.map wordsL ++ [[""]])
    (hcons : ∀ n p q, (∀ pos, sol lines pos → pos n = p) → (∀ pos, sol lines pos → pos n = q) →
      p = q)
    (hx : ∃ x y : Int, ∀ pos, sol lines pos → pos target = ((x : Rat), (y : Rat))) :
    ∃ x y : Int, (∀ pos, sol lines pos → pos target = ((x : Rat), (y : Rat))) ∧
      answer (parse input) target = s!"{x},{y}" := by
  have hp : parse input = lines.map tr := by
    apply parse_eq
    rw [hparsed, List.map_map]
    congr 1
    exact List.map_congr_left fun l _ => hw l
  have hf : ∀ n p, Forces (lines.map tr) n p ↔ ∀ pos, sol lines pos → pos n = p := by
    intro n p
    simp only [Forces, List.forall_mem_map, hs]
  rw [hp]
  obtain ⟨x, y, h1, h2⟩ := answer_ok (lines.map tr) target
    (fun n p q a b => hcons n p q ((hf n p).mp a) ((hf n q).mp b))
    (by obtain ⟨x, y, h⟩ := hx; exact ⟨x, y, (hf _ _).mpr h⟩)
  exact ⟨x, y, (hf _ _).mp h1, h2⟩

/-- The unfolded form of `Spec.part1_correct`. -/
theorem part1_ok {L : Type} (tr : L → Line) (wordsL : L → List String)
    (sol : List L → (Name → Rat × Rat) → Prop)
    (hw : ∀ l, wordsL l = words (tr l)) (hs : ∀ ls pos, sol ls pos ↔ ∀ l ∈ ls, Holds pos (tr l))
    (input : String) (lines : List L)
    (hparsed : (input.splitOn "\n").map (·.splitOn " ") = lines.map wordsL ++ [[""]])
    (hcons : ∀ n p q, (∀ pos, sol lines pos → pos n = p) → (∀ pos, sol lines pos → pos n = q) →
      p = q)
    (hx : ∃ x y : Int, ∀ pos, sol lines pos → pos "SHOVEL" = ((x : Rat), (y : Rat))) :
    ∃ x y : Int, (∀ pos, sol lines pos → pos "SHOVEL" = ((x : Rat), (y : Rat))) ∧
      part1 input = s!"{x},{y}" :=
  part_ok tr wordsL sol hw hs "SHOVEL" input lines hparsed hcons hx

/-- The unfolded form of `Spec.part2_correct`. -/
theorem part2_ok {L : Type} (tr : L → Line) (wordsL : L → List String)
    (sol : List L → (Name → Rat × Rat) → Prop)
    (hw : ∀ l, wordsL l = words (tr l)) (hs : ∀ ls pos, sol ls pos ↔ ∀ l ∈ ls, Holds pos (tr l))
    (input : String) (lines : List L)
    (hparsed : (input.splitOn "\n").map (·.splitOn " ") = lines.map wordsL ++ [[""]])
    (hcons : ∀ n p q, (∀ pos, sol lines pos → pos n = p) → (∀ pos, sol lines pos → pos n = q) →
      p = q)
    (hx : ∃ x y : Int, ∀ pos, sol lines pos → pos "X" = ((x : Rat), (y : Rat))) :
    ∃ x y : Int, (∀ pos, sol lines pos → pos "X" = ((x : Rat), (y : Rat))) ∧
      part2 input = s!"{x},{y}" :=
  part_ok tr wordsL sol hw hs "X" input lines hparsed hcons hx

set_option hygiene false in
/-- Closes the goal of `Spec.part1_correct` from `part1_ok`: with `from_proofs2`, all the glue
between the two files, kept here so that `Spec.lean` has nothing to show but statements. Spec
lines are translated into lines of the solution: this would fail to build if the two files
disagreed on the words or the meaning of a line. -/
macro "from_proofs1" : tactic =>
  `(tactic| (
    obtain ⟨hp, hc, hs, _⟩ := h
    obtain ⟨x, y, hx, ha⟩ := Aoc.Y2026.Day07.Proofs.part1_ok
      (fun l => (l.1, match l.2 with
        | Instruction.absolute x y => Aoc.Y2026.Day07.Instr.absolute x y
        | Instruction.relative dx dy r => Aoc.Y2026.Day07.Instr.relative dx dy r
        | Instruction.between a b => Aoc.Y2026.Day07.Instr.between a b))
      Line.words Solution
      (fun l => by obtain ⟨n, i⟩ := l; cases i <;> rfl)
      (fun ls pos => forall_congr' fun l => imp_congr_right fun _ => by
        obtain ⟨n, i⟩ := l; cases i <;> exact Iff.rfl)
      input lines hp hc hs
    exact ⟨⟨x, y, hx, ha⟩⟩))

set_option hygiene false in
/-- Closes the goal of `Spec.part2_correct` from `part2_ok`. -/
macro "from_proofs2" : tactic =>
  `(tactic| (
    obtain ⟨hp, hc, _, hs⟩ := h
    obtain ⟨x, y, hx, ha⟩ := Aoc.Y2026.Day07.Proofs.part2_ok
      (fun l => (l.1, match l.2 with
        | Instruction.absolute x y => Aoc.Y2026.Day07.Instr.absolute x y
        | Instruction.relative dx dy r => Aoc.Y2026.Day07.Instr.relative dx dy r
        | Instruction.between a b => Aoc.Y2026.Day07.Instr.between a b))
      Line.words Solution
      (fun l => by obtain ⟨n, i⟩ := l; cases i <;> rfl)
      (fun ls pos => forall_congr' fun l => imp_congr_right fun _ => by
        obtain ⟨n, i⟩ := l; cases i <;> exact Iff.rfl)
      input lines hp hc hs
    exact ⟨⟨x, y, hx, ha⟩⟩))

end Aoc.Y2026.Day07.Proofs

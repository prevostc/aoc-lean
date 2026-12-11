import Batteries.Data.String.Lemmas
import Aoc.Lib.IntAscii
import Aoc.Y2026.Day11.Solution

/-! The byte reader reads back the instructions the input was written from. -/

namespace Aoc.Y2026.Day11.Proofs
open String Aoc.Y2026.Day11 Aoc.IntAscii

/-! ## `splitOn`, on characters (as in day 7) -/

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

/-! ## The instructions, as the spec writes them -/

/-- An instruction of the spec: `Spec.Instruction`, flattened. -/
structure Ins where
  flip : Bool
  x : Int
  kind : Kind
  y : Int

def Ins.text (i : Ins) : String :=
  let operation := match i.flip with
    | false => s!"acc = acc + {i.x}"
    | true => s!"acc = {i.x} - acc"
  let condition := match i.kind with
    | .always => ""
    | .less => s!" if acc < {i.y}"
    | .greater => s!" if acc > {i.y}"
  operation ++ condition

/-- What the reader should give for `i`. -/
def Ins.line (i : Ins) : Line :=
  match i.kind with
  | .always => ⟨i.flip, decide (i.x < 0), i.x.natAbs, .always, false, 0⟩
  | k => ⟨i.flip, decide (i.x < 0), i.x.natAbs, k, decide (i.y < 0), i.y.natAbs⟩

/-! ## The bytes of an instruction -/

def digits (n : Nat) : List UInt8 := (Nat.toDigits 10 n).map byte

def number (x : Int) : List UInt8 := if x < 0 then 45 :: digits x.natAbs else digits x.natAbs

/-- The characters of a printed integer. -/
def chars (x : Int) : List Char :=
  if x < 0 then '-' :: Nat.toDigits 10 x.natAbs else Nat.toDigits 10 x.natAbs

theorem toList_int (x : Int) : (toString x).toList = chars x := by
  unfold chars
  cases x with
  | ofNat n =>
    have : ¬ (Int.ofNat n) < 0 := by simp
    rw [ite_eq_right this]
    exact toList_toString n
  | negSucc n =>
    have : Int.negSucc n < 0 := Int.negSucc_lt_zero n
    rw [ite_eq_left this]
    show ("-" ++ Nat.repr (n + 1)).toList = _
    rw [String.toList_append, Nat.toList_repr]
    rfl

theorem chars_bytes (x : Int) : (chars x).map byte = number x := by
  unfold chars number digits
  split <;> simp [show byte '-' = 45 from rfl]

theorem chars_ascii (x : Int) : ∀ c ∈ chars x, c.toNat < 128 ∧ c ≠ '\n' := by
  intro c hc
  have digit : ∀ d ∈ Nat.toDigits 10 x.natAbs, d.toNat < 128 ∧ d ≠ '\n' := by
    intro d hd
    refine ⟨toDigits_ascii _ d hd, fun e => ?_⟩
    have := digits_isDigit _ d hd
    subst e
    exact absurd this (by decide)
  unfold chars at hc
  split at hc
  · rcases List.mem_cons.1 hc with rfl | hc
    · decide
    · exact digit c hc
  · exact digit c hc

def textChars (i : Ins) : List Char :=
  (match i.flip with
    | false => "acc = acc + ".toList ++ chars i.x
    | true => "acc = ".toList ++ chars i.x ++ " - acc".toList) ++
  (match i.kind with
    | .always => []
    | .less => " if acc < ".toList ++ chars i.y
    | .greater => " if acc > ".toList ++ chars i.y)

theorem toList_text (i : Ins) : i.text.toList = textChars i := by
  obtain ⟨flip, x, kind, y⟩ := i
  cases flip <;> cases kind <;>
    simp [Ins.text, textChars, toString, String.toList_append, ← toList_int]

theorem textChars_ascii (i : Ins) : ∀ c ∈ textChars i, c.toNat < 128 ∧ c ≠ '\n' := by
  have lit : ∀ s : String, (s.toList.all fun c => decide (c.toNat < 128 ∧ c ≠ '\n')) = true →
      ∀ c ∈ s.toList, c.toNat < 128 ∧ c ≠ '\n' := by
    intro s h c hc
    simpa using List.all_eq_true.1 h c hc
  intro c hc
  obtain ⟨flip, x, kind, y⟩ := i
  unfold textChars at hc
  rcases List.mem_append.1 hc with hc | hc
  · cases flip <;> simp only [List.mem_append] at hc
    · rcases hc with hc | hc
      · exact lit _ (by decide) c hc
      · exact chars_ascii _ c hc
    · rcases hc with (hc | hc) | hc
      · exact lit _ (by decide) c hc
      · exact chars_ascii _ c hc
      · exact lit _ (by decide) c hc
  · cases kind <;> simp only [List.mem_append, List.not_mem_nil] at hc
    · rcases hc with hc | hc
      · exact lit _ (by decide) c hc
      · exact chars_ascii _ c hc
    · rcases hc with hc | hc
      · exact lit _ (by decide) c hc
      · exact chars_ascii _ c hc

/-! ## Reading at a position -/

/-- The bytes of `b` from position `i` are `l`. -/
def At (b : ByteArray) (i : Nat) (l : List UInt8) : Prop := b.data.toList.drop i = l

theorem At.skip {b : ByteArray} {i : Nat} {x y : List UInt8} (h : At b i (x ++ y)) :
    At b (i + x.length) y := by
  unfold At at *
  rw [← List.drop_drop, h]
  simp

theorem At.lt {b : ByteArray} {i : Nat} {c : UInt8} {r : List UInt8} (h : At b i (c :: r)) :
    ∃ hi : i < b.size, b[i] = c ∧ At b (i + 1) r := by
  have hi : i < b.size := by
    refine Nat.lt_of_not_le fun le => ?_
    unfold At at h
    rw [List.drop_of_length_le (by simpa using le)] at h
    simp at h
  unfold At at h
  rw [drop_cons b i hi] at h
  injection h with h1 h2
  exact ⟨hi, h1, h2⟩

theorem At.end {b : ByteArray} {i : Nat} (h : At b i []) : ¬ i < b.size := by
  intro hi
  unfold At at h
  rw [drop_cons b i hi] at h
  simp at h

theorem At.peek {b : ByteArray} {i : Nat} {l : List UInt8} (h : At b i l) :
    peek b i = l.headD 0 := by
  cases l with
  | nil => simp [Day11.peek, h.end]
  | cons c r =>
    obtain ⟨hi, e, _⟩ := h.lt
    simp [Day11.peek, hi, e]

/-- `r` does not go on with a digit. -/
def Stops (r : List UInt8) : Prop := ∀ c ∈ r.head?, ¬ c - 48 < 10

theorem readNat_digits (b : ByteArray) (ds : List Char) (isDigit : ∀ d ∈ ds, d.isDigit)
    (r : List UInt8) (stops : Stops r) :
    ∀ i acc, At b i (ds.map byte ++ r) →
      readNat b i acc = (Nat.ofDigitChars 10 ds acc, i + ds.length) := by
  induction ds with
  | nil =>
    intro i acc h
    rw [readNat]
    cases r with
    | nil =>
      have : ¬ i < b.size := At.end h
      simp [this]
    | cons c r =>
      obtain ⟨hi, e, _⟩ := At.lt h
      have : ¬ c - 48 < 10 := stops c (by simp)
      simp [hi, e, this]
  | cons d ds ih =>
    intro i acc h
    obtain ⟨hi, e, rest⟩ := At.lt h
    obtain ⟨small, value, _⟩ := digit_byte (isDigit d (by simp))
    rw [readNat]
    simp only [hi, ↓reduceDIte, e, small, ↓reduceIte, value]
    rw [ih (fun x hx => isDigit x (by simp [hx])) _ _ rest]
    simp only [Nat.ofDigitChars_cons, show '0'.toNat = 48 from rfl, Nat.mul_comm 10,
      List.length_cons]
    congr 1
    omega

theorem readNat_number (b : ByteArray) (i n : Nat) (r : List UInt8) (stops : Stops r)
    (h : At b i (digits n ++ r)) : readNat b i 0 = (n, i + (digits n).length) := by
  rw [readNat_digits b _ (digits_isDigit n) r stops i 0 h, Nat.ofDigitChars_ten_toDigits]
  simp [digits]

/-- A printed number starts with a digit or a minus sign. -/
theorem digits_head (n : Nat) : ∃ c r, digits n = c :: r ∧ c - 48 < 10 := by
  unfold digits
  cases h : Nat.toDigits 10 n with
  | nil => exact absurd h Nat.toDigits_ne_nil
  | cons d ds =>
    refine ⟨byte d, ds.map byte, rfl, ?_⟩
    exact (digit_byte (digits_isDigit n d (by simp [h]))).1

theorem number_head (x : Int) (r : List UInt8) : (number x ++ r).headD 0 ≠ 97 := by
  unfold number
  split
  · simp
  · obtain ⟨c, t, e, small⟩ := digits_head x.natAbs
    rw [e]
    intro h
    simp only [List.cons_append, List.headD_cons] at h
    subst h
    exact absurd small (by decide)

theorem readNumber_eq (b : ByteArray) (i : Nat) (x : Int) (r : List UInt8) (stops : Stops r)
    (h : At b i (number x ++ r)) :
    readNumber b i = ⟨decide (x < 0), x.natAbs, i + (number x).length⟩ := by
  unfold readNumber
  unfold number at h ⊢
  by_cases neg : x < 0
  · rw [ite_eq_left neg] at h ⊢
    obtain ⟨_, _, rest⟩ := At.lt h
    have p : Day11.peek b i = 45 := by rw [At.peek h]; rfl
    rw [p, readNat_number b (i + 1) _ r stops rest]
    simp only [BEq.rfl, ↓reduceIte, neg, decide_true, List.length_cons, Number.mk.injEq,
      true_and]
    omega
  · rw [ite_eq_right neg] at h ⊢
    have p : Day11.peek b i ≠ 45 := by
      rw [At.peek h]
      obtain ⟨c, t, e, small⟩ := digits_head x.natAbs
      rw [e]
      intro h
      simp only [List.cons_append, List.headD_cons] at h
      subst h
      exact absurd small (by decide)
    rw [readNat_number b i _ r stops h]
    simp [p, neg]

/-! ## Reading a line -/

def condBytes (i : Ins) : List UInt8 :=
  match i.kind with
  | .always => []
  | .less => [32, 105, 102, 32, 97, 99, 99, 32, 60, 32] ++ number i.y
  | .greater => [32, 105, 102, 32, 97, 99, 99, 32, 62, 32] ++ number i.y

def textBytes (i : Ins) : List UInt8 :=
  (match i.flip with
    | false => [97, 99, 99, 32, 61, 32, 97, 99, 99, 32, 43, 32] ++ number i.x
    | true => [97, 99, 99, 32, 61, 32] ++ number i.x ++ [32, 45, 32, 97, 99, 99]) ++
  condBytes i

theorem textChars_bytes (i : Ins) : (textChars i).map byte = textBytes i := by
  obtain ⟨flip, x, kind, y⟩ := i
  have a : "acc = acc + ".toList.map byte = [97, 99, 99, 32, 61, 32, 97, 99, 99, 32, 43, 32] := by
    decide
  have s : "acc = ".toList.map byte = [97, 99, 99, 32, 61, 32] := by decide
  have m : " - acc".toList.map byte = [32, 45, 32, 97, 99, 99] := by decide
  have l : " if acc < ".toList.map byte = [32, 105, 102, 32, 97, 99, 99, 32, 60, 32] := by decide
  have g : " if acc > ".toList.map byte = [32, 105, 102, 32, 97, 99, 99, 32, 62, 32] := by decide
  cases flip <;> cases kind <;>
    simp only [textChars, textBytes, condBytes, List.map_append, List.map_nil, chars_bytes,
      a, s, m, l, g]

/-- The end of a line: the end of the text, or a newline. -/
def LineEnd (r : List UInt8) : Prop := r = [] ∨ ∃ t, r = 10 :: t

theorem LineEnd.stops {r : List UInt8} (h : LineEnd r) : Stops r := by
  rcases h with rfl | ⟨t, rfl⟩
  · intro c hc; simp at hc
  · intro c hc
    simp at hc
    subst hc
    decide

theorem LineEnd.not_space {r : List UInt8} (h : LineEnd r) : r.headD 0 ≠ 32 := by
  rcases h with rfl | ⟨t, rfl⟩ <;> simp

theorem stops_space (t : List UInt8) : Stops (32 :: t) := by
  intro c hc
  simp at hc
  subst hc
  decide

/-- What follows the number of the operation. -/
theorem readCond (b : ByteArray) (p : Nat) (i : Ins) (r : List UInt8) (le : LineEnd r)
    (h : At b p (condBytes i ++ r)) (flip xNeg : Bool) (x : Nat) :
    (if Day11.peek b p == 32 then
      let y := readNumber b (p + 10)
      let kind := if Day11.peek b (p + 8) == 60 then Kind.less else Kind.greater
      ((⟨flip, xNeg, x, kind, y.neg, y.mag⟩ : Line), y.stop)
    else (⟨flip, xNeg, x, .always, false, 0⟩, p))
    = (match i.kind with
      | .always => ⟨flip, xNeg, x, .always, false, 0⟩
      | k => ⟨flip, xNeg, x, k, decide (i.y < 0), i.y.natAbs⟩,
      p + (condBytes i).length) := by
  obtain ⟨_, _, kind, y⟩ := i
  cases kind
  · have : Day11.peek b p ≠ 32 := by
      rw [At.peek h]
      exact le.not_space
    simp [this, condBytes]
  all_goals
    simp only [condBytes, List.append_assoc] at h
    have first : Day11.peek b p = 32 := by rw [At.peek h]; rfl
    have h8 := At.skip (x := [32, 105, 102, 32, 97, 99, 99, 32]) (by simpa using h)
    have h10 := At.skip (x := [32, 105, 102, 32, 97, 99, 99, 32, _, 32]) (by simpa using h)
    have value := readNumber_eq b (p + 10) y r le.stops h10
    have op := At.peek h8
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at op
    simp only [List.headD_cons] at op
    simp [first, op, value, condBytes]
    omega

theorem readLine_eq (b : ByteArray) (p : Nat) (i : Ins) (r : List UInt8) (le : LineEnd r)
    (h : At b p (textBytes i ++ r)) :
    readLine b p = (i.line, p + (textBytes i).length) := by
  have condStops : Stops (condBytes i ++ r) := by
    unfold condBytes
    split
    · exact le.stops
    · exact stops_space _
    · exact stops_space _
  have line : i.line = (match i.kind with
      | .always => ⟨i.flip, decide (i.x < 0), i.x.natAbs, .always, false, 0⟩
      | k => ⟨i.flip, decide (i.x < 0), i.x.natAbs, k, decide (i.y < 0), i.y.natAbs⟩) := by
    unfold Ins.line
    cases i.kind <;> rfl
  rw [line]
  unfold readLine
  cases hf : i.flip
  · simp only [textBytes, hf, List.append_assoc] at h
    have h6 := At.skip (x := [97, 99, 99, 32, 61, 32]) (by simpa using h)
    have h12 := At.skip (x := [97, 99, 99, 32, 61, 32, 97, 99, 99, 32, 43, 32]) (by simpa using h)
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at h6 h12
    have six : Day11.peek b (p + 6) = 97 := by
      have := At.peek h6
      simpa using this
    have value := readNumber_eq b (p + 12) i.x _ condStops h12
    have rest := At.skip h12
    have c := readCond b _ i r le rest false (decide (i.x < 0)) i.x.natAbs
    have no : ((97 : UInt8) != 97) = false := by decide
    simp only [six, no, Bool.false_eq_true, ↓reduceIte, value]
    refine Eq.trans c ?_
    simp only [textBytes, hf, List.length_append, List.length_cons, List.length_nil]
    congr 1
    omega
  · simp only [textBytes, hf, List.append_assoc] at h
    have h6 := At.skip (x := [97, 99, 99, 32, 61, 32]) (by simpa using h)
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at h6
    have six : Day11.peek b (p + 6) ≠ 97 := by
      rw [At.peek h6]
      exact number_head _ _
    have value := readNumber_eq b (p + 6) i.x _ (stops_space _) h6
    have rest := At.skip (x := [32, 45, 32, 97, 99, 99]) (At.skip h6)
    have c := readCond b _ i r le rest true (decide (i.x < 0)) i.x.natAbs
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at c
    have yes : (Day11.peek b (p + 6) != 97) = true := by simpa using six
    simp only [yes, ↓reduceIte, value]
    refine Eq.trans c ?_
    simp only [textBytes, hf, List.length_append, List.length_cons, List.length_nil]
    congr 1
    omega

/-! ## Reading all the lines -/

/-- A line of the input: empty, or an instruction. -/
def segment : Option Ins → List UInt8
  | none => []
  | some i => textBytes i

def join : List (Option Ins) → List UInt8
  | [] => []
  | [s] => segment s
  | s :: t :: r => segment s ++ 10 :: join (t :: r)

theorem textBytes_head (i : Ins) : ∃ t, textBytes i = 97 :: t := by
  unfold textBytes
  cases i.flip <;> simp

theorem readLines_end (b : ByteArray) (p : Nat) (lines : Array Line) (h : At b p []) :
    readLines b p lines = lines := by
  rw [readLines]
  simp [h.end]

theorem readLines_newline (b : ByteArray) (p : Nat) (lines : Array Line) (r : List UInt8)
    (h : At b p (10 :: r)) : readLines b p lines = readLines b (p + 1) lines := by
  obtain ⟨hp, e, _⟩ := h.lt
  rw [readLines]
  simp [hp, e]

theorem readLines_instruction (b : ByteArray) (p : Nat) (lines : Array Line) (i : Ins)
    (r : List UInt8) (le : LineEnd r) (h : At b p (textBytes i ++ r)) :
    readLines b p lines = readLines b (p + (textBytes i).length) (lines.push i.line) := by
  obtain ⟨t, e⟩ := textBytes_head i
  have h' : At b p (97 :: (t ++ r)) := by simpa [e] using h
  obtain ⟨hp, first, _⟩ := h'.lt
  have no : ((97 : UInt8) == 10) = false := by decide
  have long : p + 1 ≤ p + (textBytes i).length := by simp [e]
  rw [readLines]
  simp only [hp, ↓reduceDIte, first, no, Bool.false_eq_true, ↓reduceIte,
    readLine_eq b p i r le h, Nat.max_eq_left long]

theorem readLines_join (b : ByteArray) : ∀ (segs : List (Option Ins)) (p : Nat)
    (lines : Array Line), At b p (join segs) →
    (readLines b p lines).toList = lines.toList ++ (segs.filterMap id).map Ins.line
  | [], p, lines, h => by
    rw [readLines_end b p lines h]
    simp
  | [none], p, lines, h => by
    rw [readLines_end b p lines h]
    simp
  | [some i], p, lines, h => by
    have h' : At b p (textBytes i ++ []) := by simpa [join, segment] using h
    rw [readLines_instruction b p lines i [] (Or.inl rfl) h', readLines_end b _ _ h'.skip]
    simp
  | none :: t :: r, p, lines, h => by
    have h' : At b p (10 :: join (t :: r)) := by simpa [join, segment] using h
    obtain ⟨_, _, next⟩ := h'.lt
    rw [readLines_newline b p lines _ h', readLines_join b (t :: r) _ _ next]
    simp
  | some i :: t :: r, p, lines, h => by
    have h' : At b p (textBytes i ++ 10 :: join (t :: r)) := by simpa [join, segment] using h
    have after := h'.skip
    obtain ⟨_, _, next⟩ := after.lt
    rw [readLines_instruction b p lines i _ (Or.inr ⟨_, rfl⟩) h',
      readLines_newline b _ _ _ after, readLines_join b (t :: r) _ _ next]
    simp

/-! ## From the lines of the spec -/

def segmentChars : Option Ins → List Char
  | none => []
  | some i => textChars i

/-- If the non-empty ones among `parts` are the texts of `prog`, then `parts` are the segments
of `prog` with some empty ones in between. -/
theorem segments : ∀ (parts : List (List Char)) (prog : List Ins),
    (parts.map String.ofList).filter (fun s => decide (s ≠ "")) = prog.map Ins.text →
    ∃ segs : List (Option Ins), segs.map segmentChars = parts ∧ segs.filterMap id = prog
  | [], prog, h => by
    cases prog with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons _ _ => simp at h
  | part :: parts, prog, h => by
    by_cases empty : part = []
    · subst empty
      obtain ⟨segs, a, b⟩ := segments parts prog (by simpa using h)
      exact ⟨none :: segs, by simp [a, segmentChars], by simpa using b⟩
    · have ne : String.ofList part ≠ "" := by simpa using empty
      rw [List.map_cons, List.filter_cons_of_pos (by simpa using ne)] at h
      cases prog with
      | nil => simp at h
      | cons i prog =>
        rw [List.map_cons] at h
        injection h with first rest
        obtain ⟨segs, a, b⟩ := segments parts prog rest
        have e : textChars i = part := by
          rw [← toList_text, ← first, String.toList_ofList]
        exact ⟨some i :: segs, by simp [a, segmentChars, e], by simp [b]⟩

theorem segment_bytes (s : Option Ins) : (segmentChars s).map byte = segment s := by
  cases s with
  | none => rfl
  | some i => exact textChars_bytes i

theorem intercalate_bytes : ∀ segs : List (Option Ins),
    (['\n'].intercalate (segs.map segmentChars)).map byte = join segs
  | [] => rfl
  | [s] => by simp [List.intercalate, join, segment_bytes]
  | s :: t :: r => by
    have ih := intercalate_bytes (t :: r)
    have e : ['\n'].intercalate ((s :: t :: r).map segmentChars)
        = segmentChars s ++ '\n' :: ['\n'].intercalate ((t :: r).map segmentChars) := by
      simp [List.intercalate]
    rw [e, List.map_append, List.map_cons, ih, segment_bytes]
    rfl

/-- Reading the input gives the instructions it was written from. -/
theorem parse_eq (input : String) (prog : List Ins)
    (h : (input.splitOn "\n").filter (fun s => decide (s ≠ "")) = prog.map Ins.text) :
    parse input = prog.map Ins.line := by
  rw [show "\n" = String.singleton '\n' by decide, splitOn_singleton] at h
  obtain ⟨segs, parts, instructions⟩ := segments _ prog h
  have whole : input.toList = ['\n'].intercalate (segs.map segmentChars) := by
    rw [parts, List.intercalate_splitOn]
  have ascii : ∀ c ∈ input.toList, c.toNat < 128 := by
    intro c hc
    rw [whole] at hc
    have all : ∀ segs : List (Option Ins), ∀ c ∈ ['\n'].intercalate (segs.map segmentChars),
        c.toNat < 128 := by
      have one : ∀ s : Option Ins, ∀ c ∈ segmentChars s, c.toNat < 128 := by
        intro s c hc
        cases s with
        | none => simp [segmentChars] at hc
        | some i => exact (textChars_ascii i c hc).1
      intro segs
      induction segs with
      | nil => simp [List.intercalate]
      | cons s r ih =>
        intro c hc
        cases r with
        | nil =>
          exact one s c (by simpa [List.intercalate] using hc)
        | cons t r =>
          have e : ['\n'].intercalate ((s :: t :: r).map segmentChars)
              = segmentChars s ++ '\n' :: ['\n'].intercalate ((t :: r).map segmentChars) := by
            simp [List.intercalate]
          rw [e, List.mem_append, List.mem_cons] at hc
          rcases hc with hc | rfl | hc
          · exact one s c hc
          · decide
          · exact ih c hc
    exact all segs c hc
  have bytes : At input.toUTF8 0 (join segs) := by
    unfold At
    rw [List.drop_zero, string_bytes input ascii, whole, intercalate_bytes]
  unfold parse
  rw [readLines_join _ segs 0 #[] bytes, instructions]
  simp

end Aoc.Y2026.Day11.Proofs

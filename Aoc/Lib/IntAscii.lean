/-! # Numbers in ASCII text

Fast reading of the numbers of a text, straight from its bytes (no `String` or `List`
allocated per number), with the theorems that say what it reads.

* `tokens` is the **specification**: the maximal runs of ASCII digits of a byte string, read in
  decimal, each paired with the byte right after it (`10`, a newline, if the text ends there).
  It is a plain recursive function on a list, easy to reason about, and slow.
* `foldTokens` is the **fast way** to consume the tokens: a single pass over the bytes.
  `foldTokens2` is the same with a state in two parts, which stays two loop variables instead of
  one allocated pair.
* `foldTokens_eq`, `foldTokens2_eq` tie them together: the fold is just `List.foldl` over
  `tokens bytes`. So to prove something about a solution built on them, reason about the list,
  then rewrite with the theorem.
* `nums`, `foldNats` and `natArray` are the same without the terminators, for the common case of
  a text where only the numbers matter (`foldNats_eq`, `natArray_toList`, `length_nums_le`).
* `intTokens`, `foldIntTokens`, `ints`, `foldInts` and `intArray` are the same with signs: a `-`
  right before a number makes it negative (`foldIntTokens_eq`, `foldInts_eq`, `intArray_toList`).
  `foldSliceInts` and `sliceInts` read them from the characters of a `String.Slice`, without a copy.
* The last theorems say what `tokens` reads from text written with `toString`
  (`tokens_number_sep`, `tokens_number_end`, `string_bytes`). With them one proves a reader
  correct for a format by induction on the structure the text was printed from.

Usage, on `input : String`:
```
IntAscii.foldNats (fun sum n => sum + n) 0 input.toUTF8      -- sum of the numbers
IntAscii.natArray input.toUTF8                                -- all of them, as an array
IntAscii.foldTokens2 keyStep edgesStep 0 #[] input.toUTF8     -- numbers and what ends each
```
`toUTF8` copies the text once into a `ByteArray`, which is cheap next to the pass itself.

Only runs of digits count (outside the signed readers): a `-` sign, spaces, newlines, letters are separators. A number is read
in full, however long (`Nat` has no overflow). Only the first non-digit byte after a number is
kept as its terminator: in `12,\n7` the token of 12 ends with `,` and the `\n` is dropped. A format
with such sequences needs another reader.

Why the loops are written with all their state in the arguments of a tail call, and not with a
`for` loop and `let mut`: a loop with several mutable variables allocates a fresh state object on
every iteration, which cost more than all the rest. Here the compiler turns the tail call into a
plain loop on unboxed scalars. `@[specialize]` makes it copy the function for each step function
it is called with, so the step is inlined instead of called through a closure at every number. -/

namespace Aoc.IntAscii

/-- Specification. The tokens of the bytes `bs`, given that a number `cur` is already being read
when `bs` starts if `inNum` (and none otherwise). A digit extends the current number; any other
byte ends it, if there is one, and is its terminator. At the end of the bytes, a number still
being read is emitted with the terminator `10` (a newline): the end of the text counts as the
end of a line.

(`UInt8` subtraction wraps around: a byte below `'0'` (48) gives a huge value, so
`b - 48 < 10` is exactly "`b` is an ASCII digit".) -/
def tokensAux : List UInt8 → Nat → Bool → List (Nat × UInt8)
  | [], cur, inNum => if inNum then [(cur, 10)] else []
  | b :: bs, cur, inNum =>
    if b - 48 < 10 then tokensAux bs (cur * 10 + (b - 48).toNat) true
    else if inNum then (cur, b) :: tokensAux bs 0 false
    else tokensAux bs 0 false

/-- The tokens of a byte string: its maximal runs of ASCII digits, read in decimal, each with
the byte that ends it. -/
def tokens (bytes : ByteArray) : List (Nat × UInt8) := tokensAux bytes.data.toList 0 false

/-- Folds `f` over the tokens of `bytes[i:]`, `cur` being the number already read if `inNum`;
`acc` is the accumulator. It follows `tokensAux` byte for byte, but applies `f` as soon as a
number is complete instead of building a list. All the state is in the arguments of a tail call,
which the compiler turns into a plain loop (see the module docstring for why). -/
@[specialize] def foldTokensFrom {α : Type} (f : α → Nat → UInt8 → α) (bytes : ByteArray)
    (i cur : Nat) (inNum : Bool) (acc : α) : α :=
  if h : i < bytes.size then
    let b := bytes[i]
    let d := b - 48
    if d < 10 then foldTokensFrom f bytes (i + 1) (cur * 10 + d.toNat) true acc
    else if inNum then foldTokensFrom f bytes (i + 1) 0 false (f acc cur b)
    else foldTokensFrom f bytes (i + 1) 0 false acc
  else if inNum then f acc cur 10 else acc
termination_by bytes.size - i

/-- Folds `f` over the tokens of `bytes`, left to right: `f acc number terminator`. -/
@[inline] def foldTokens {α : Type} (f : α → Nat → UInt8 → α) (init : α)
    (bytes : ByteArray) : α :=
  foldTokensFrom f bytes 0 0 false init

/-- `foldTokensFrom` with two accumulators `x` and `y`, kept as two separate arguments of the
loop. The compiler passes them in registers; folding with a pair as the single accumulator
allocates a pair per number, and so does a step function returning a pair. So each accumulator
has its own step function, `fx` and `fy`, both given the whole state. They are small, which
lets the compiler inline them. -/
@[specialize] def foldTokens2From {α β : Type} (fx : α → β → Nat → UInt8 → α)
    (fy : α → β → Nat → UInt8 → β)
    (bytes : ByteArray) (i cur : Nat) (inNum : Bool) (x : α) (y : β) : α × β :=
  if h : i < bytes.size then
    let b := bytes[i]
    let d := b - 48
    if d < 10 then foldTokens2From fx fy bytes (i + 1) (cur * 10 + d.toNat) true x y
    else if inNum then foldTokens2From fx fy bytes (i + 1) 0 false (fx x y cur b) (fy x y cur b)
    else foldTokens2From fx fy bytes (i + 1) 0 false x y
  else if inNum then (fx x y cur 10, fy x y cur 10) else (x, y)
termination_by bytes.size - i

/-- Folds over the tokens of `bytes`, left to right, with the state split in two parts: from
`(x, y)`, a token `(number, terminator)` gives `(fx x y number terminator, fy x y number
terminator)`. -/
@[inline] def foldTokens2 {α β : Type} (fx : α → β → Nat → UInt8 → α)
    (fy : α → β → Nat → UInt8 → β) (x : α) (y : β) (bytes : ByteArray) : α × β :=
  foldTokens2From fx fy bytes 0 0 false x y

/-! ## The fast loop is the specification -/

/-- Reading `bytes[i]` is taking the head of `bytes.data.toList.drop i`. -/
theorem drop_cons (bytes : ByteArray) (i : Nat) (h : i < bytes.size) :
    bytes.data.toList.drop i = bytes[i] :: bytes.data.toList.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using h)]
  simp
  rfl

/-- The loop is the specification, from any position and any state. One case per branch of the
loop: digit; separator ending a number; separator outside a number; end of the bytes with or
without a number pending. -/
theorem foldTokensFrom_eq {α : Type} (f : α → Nat → UInt8 → α) (bytes : ByteArray)
    (i cur : Nat) (inNum : Bool) (acc : α) :
    foldTokensFrom f bytes i cur inNum acc =
      (tokensAux (bytes.data.toList.drop i) cur inNum).foldl (fun a t => f a t.1 t.2) acc := by
  induction i, cur, inNum, acc using foldTokensFrom.induct (f := f) (bytes := bytes) with
  | case1 i cur inNum acc h b d hd ih =>
    have hd' : bytes[i] - 48 < 10 := hd
    rw [foldTokensFrom, dite_eq_left h, drop_cons bytes i h]
    simp only [tokensAux, hd', ↓reduceIte]
    exact ih
  | case2 i cur acc h b d hd ih =>
    have hd' : ¬ bytes[i] - 48 < 10 := hd
    rw [foldTokensFrom, dite_eq_left h, drop_cons bytes i h]
    simp only [tokensAux, hd', ↓reduceIte]
    rw [ih]
    rfl
  | case3 i cur inNum acc h b d hd hn ih =>
    have hd' : ¬ bytes[i] - 48 < 10 := hd
    rw [foldTokensFrom, dite_eq_left h, drop_cons bytes i h]
    simp only [tokensAux, hd', ↓reduceIte, hn]
    simpa using ih
  | case4 i cur acc h =>
    rw [foldTokensFrom, dite_eq_right h, List.drop_of_length_le (by simpa using Nat.le_of_not_lt h)]
    simp [tokensAux]
  | case5 i cur inNum acc h hn =>
    rw [foldTokensFrom, dite_eq_right h, List.drop_of_length_le (by simpa using Nat.le_of_not_lt h)]
    simp [tokensAux, hn]

/-- `foldTokens` is `List.foldl` over the specification. -/
theorem foldTokens_eq {α : Type} (f : α → Nat → UInt8 → α) (init : α) (bytes : ByteArray) :
    foldTokens f init bytes = (tokens bytes).foldl (fun a t => f a t.1 t.2) init := by
  unfold foldTokens tokens
  rw [foldTokensFrom_eq, List.drop_zero]

/-- The loop with two accumulators is the specification, from any position and any state. -/
theorem foldTokens2From_eq {α β : Type} (fx : α → β → Nat → UInt8 → α)
    (fy : α → β → Nat → UInt8 → β)
    (bytes : ByteArray) (i cur : Nat) (inNum : Bool) (x : α) (y : β) :
    foldTokens2From fx fy bytes i cur inNum x y =
      (tokensAux (bytes.data.toList.drop i) cur inNum).foldl
        (fun st t => (fx st.1 st.2 t.1 t.2, fy st.1 st.2 t.1 t.2)) (x, y) := by
  induction i, cur, inNum, x, y using foldTokens2From.induct (fx := fx) (fy := fy)
    (bytes := bytes) with
  | case1 i cur inNum x y h b d hd ih =>
    have hd' : bytes[i] - 48 < 10 := hd
    rw [foldTokens2From, dite_eq_left h, drop_cons bytes i h]
    simp only [tokensAux, hd', ↓reduceIte]
    exact ih
  | case2 i cur x y h b d hd ih =>
    have hd' : ¬ bytes[i] - 48 < 10 := hd
    rw [foldTokens2From, dite_eq_left h, drop_cons bytes i h]
    simp only [tokensAux, hd', ↓reduceIte]
    rw [ih]
    rfl
  | case3 i cur inNum x y h b d hd hn ih =>
    have hd' : ¬ bytes[i] - 48 < 10 := hd
    rw [foldTokens2From, dite_eq_left h, drop_cons bytes i h]
    simp only [tokensAux, hd', ↓reduceIte, hn]
    simpa using ih
  | case4 i cur x y h =>
    rw [foldTokens2From, dite_eq_right h, List.drop_of_length_le (by simpa using Nat.le_of_not_lt h)]
    simp [tokensAux]
  | case5 i cur inNum x y h hn =>
    rw [foldTokens2From, dite_eq_right h, List.drop_of_length_le (by simpa using Nat.le_of_not_lt h)]
    simp [tokensAux, hn]

/-- `foldTokens2` is `List.foldl` over the specification, with the pair as the state. -/
theorem foldTokens2_eq {α β : Type} (fx : α → β → Nat → UInt8 → α)
    (fy : α → β → Nat → UInt8 → β) (x : α) (y : β) (bytes : ByteArray) :
    foldTokens2 fx fy x y bytes = (tokens bytes).foldl
      (fun st t => (fx st.1 st.2 t.1 t.2, fy st.1 st.2 t.1 t.2)) (x, y) := by
  unfold foldTokens2 tokens
  rw [foldTokens2From_eq, List.drop_zero]

/-! ## Numbers alone

The same, when the byte that ends a number is of no interest. -/

/-- The numbers of a byte string: its maximal runs of ASCII digits, read in decimal. -/
def nums (bytes : ByteArray) : List Nat := (tokens bytes).map Prod.fst

/-- Folds `f` over the numbers of `bytes`, left to right. -/
@[inline] def foldNats {α : Type} (f : α → Nat → α) (init : α) (bytes : ByteArray) : α :=
  foldTokens (fun acc n _ => f acc n) init bytes

/-- The numbers of `bytes`, as an array. -/
@[inline] def natArray (bytes : ByteArray) : Array Nat :=
  foldNats (fun a n => a.push n) #[] bytes

/-- `foldNats` is `List.foldl` over the specification. -/
theorem foldNats_eq {α : Type} (f : α → Nat → α) (init : α) (bytes : ByteArray) :
    foldNats f init bytes = (nums bytes).foldl f init := by
  unfold foldNats nums
  rw [foldTokens_eq, List.foldl_map]

/-- `natArray` lists exactly the numbers of the specification, in order. -/
theorem natArray_toList (bytes : ByteArray) : (natArray bytes).toList = nums bytes := by
  -- pushing the elements of `l` one by one onto `a` appends `l` to it
  have key : ∀ (l : List Nat) (a : Array Nat), (l.foldl (fun a n => a.push n) a).toList = a.toList ++ l := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih => intro a; simp [List.foldl]
  unfold natArray
  rw [foldNats_eq, key]
  simp

/-- There are never more tokens than bytes plus one (really: at most half the bytes, since
numbers are separated, but this crude bound is all the callers need). Useful to bound counts,
for instance to pick a value above every possible number of occurrences. -/
theorem length_tokens_le (bytes : ByteArray) : (tokens bytes).length ≤ bytes.size + 1 := by
  -- the same, for the auxiliary function, by induction on the bytes
  have key : ∀ (bs : List UInt8) (cur : Nat) (inNum : Bool),
      (tokensAux bs cur inNum).length ≤ bs.length + 1 := by
    intro bs
    induction bs with
    | nil => intro cur inNum; simp [tokensAux]; split <;> simp
    | cons b bs ih =>
      intro cur inNum
      simp only [tokensAux]
      split
      · have := ih (cur * 10 + (b - 48).toNat) true; simp; omega
      · split
        · have := ih 0 false; simp; omega
        · have := ih 0 false; simp; omega
  have := key bytes.data.toList 0 false
  simpa [tokens] using this

/-- There are never more numbers than bytes plus one. -/
theorem length_nums_le (bytes : ByteArray) : (nums bytes).length ≤ bytes.size + 1 := by
  simpa [nums] using length_tokens_le bytes

/-! ## Signed numbers

The same, where a `-` right before a run of digits makes it negative: `-161` is `-161`, and
`3-4` is `3` (ended by `-`) then `-4`. Any other byte before the digits, `+` included, leaves
the number positive. -/

/-- `n`, negated if `neg`. -/
@[inline] def signed (neg : Bool) (n : Nat) : Int := if neg then -(n : Int) else n

/-- Specification. As `tokensAux`, with `neg`: the byte before the number being read (or the
next one, outside a number) is `-` (45). -/
def intTokensAux : List UInt8 → Nat → Bool → Bool → List (Int × UInt8)
  | [], cur, inNum, neg => if inNum then [(signed neg cur, 10)] else []
  | b :: bs, cur, inNum, neg =>
    if b - 48 < 10 then intTokensAux bs (cur * 10 + (b - 48).toNat) true neg
    else if inNum then (signed neg cur, b) :: intTokensAux bs 0 false (b == 45)
    else intTokensAux bs 0 false (b == 45)

/-- The signed tokens of a byte string: its maximal runs of ASCII digits, read in decimal,
negative after a `-`, each with the byte that ends it. -/
def intTokens (bytes : ByteArray) : List (Int × UInt8) :=
  intTokensAux bytes.data.toList 0 false false

/-- Folds `f` over the signed tokens of `bytes[i:]`: `foldTokensFrom` with the sign. -/
@[specialize] def foldIntTokensFrom {α : Type} (f : α → Int → UInt8 → α) (bytes : ByteArray)
    (i cur : Nat) (inNum neg : Bool) (acc : α) : α :=
  if h : i < bytes.size then
    let b := bytes[i]
    let d := b - 48
    if d < 10 then foldIntTokensFrom f bytes (i + 1) (cur * 10 + d.toNat) true neg acc
    else if inNum then foldIntTokensFrom f bytes (i + 1) 0 false (b == 45) (f acc (signed neg cur) b)
    else foldIntTokensFrom f bytes (i + 1) 0 false (b == 45) acc
  else if inNum then f acc (signed neg cur) 10 else acc
termination_by bytes.size - i

/-- Folds `f` over the signed tokens of `bytes`, left to right: `f acc number terminator`. -/
@[inline] def foldIntTokens {α : Type} (f : α → Int → UInt8 → α) (init : α)
    (bytes : ByteArray) : α :=
  foldIntTokensFrom f bytes 0 0 false false init

/-- The loop is the specification, from any position and any state. -/
theorem foldIntTokensFrom_eq {α : Type} (f : α → Int → UInt8 → α) (bytes : ByteArray)
    (i cur : Nat) (inNum neg : Bool) (acc : α) :
    foldIntTokensFrom f bytes i cur inNum neg acc =
      (intTokensAux (bytes.data.toList.drop i) cur inNum neg).foldl
        (fun a t => f a t.1 t.2) acc := by
  induction i, cur, inNum, neg, acc using foldIntTokensFrom.induct (f := f) (bytes := bytes) with
  | case1 i cur inNum neg acc h b d hd ih =>
    have hd' : bytes[i] - 48 < 10 := hd
    rw [foldIntTokensFrom, dite_eq_left h, drop_cons bytes i h]
    simp only [intTokensAux, hd', ↓reduceIte]
    exact ih
  | case2 i cur neg acc h b d hd ih =>
    have hd' : ¬ bytes[i] - 48 < 10 := hd
    rw [foldIntTokensFrom, dite_eq_left h, drop_cons bytes i h]
    simp only [intTokensAux, hd', ↓reduceIte]
    rw [ih]
    rfl
  | case3 i cur inNum neg acc h b d hd hn ih =>
    have hd' : ¬ bytes[i] - 48 < 10 := hd
    rw [foldIntTokensFrom, dite_eq_left h, drop_cons bytes i h]
    simp only [intTokensAux, hd', ↓reduceIte, hn]
    simpa using ih
  | case4 i cur neg acc h =>
    rw [foldIntTokensFrom, dite_eq_right h,
      List.drop_of_length_le (by simpa using Nat.le_of_not_lt h)]
    simp [intTokensAux]
  | case5 i cur inNum neg acc h hn =>
    rw [foldIntTokensFrom, dite_eq_right h,
      List.drop_of_length_le (by simpa using Nat.le_of_not_lt h)]
    simp [intTokensAux, hn]

/-- `foldIntTokens` is `List.foldl` over the specification. -/
theorem foldIntTokens_eq {α : Type} (f : α → Int → UInt8 → α) (init : α) (bytes : ByteArray) :
    foldIntTokens f init bytes = (intTokens bytes).foldl (fun a t => f a t.1 t.2) init := by
  unfold foldIntTokens intTokens
  rw [foldIntTokensFrom_eq, List.drop_zero]

/-- The signed numbers of a byte string. -/
def ints (bytes : ByteArray) : List Int := (intTokens bytes).map Prod.fst

/-- Folds `f` over the signed numbers of `bytes`, left to right. -/
@[inline] def foldInts {α : Type} (f : α → Int → α) (init : α) (bytes : ByteArray) : α :=
  foldIntTokens (fun acc n _ => f acc n) init bytes

/-- The signed numbers of `bytes`, as an array. -/
@[inline] def intArray (bytes : ByteArray) : Array Int :=
  foldInts (fun a n => a.push n) #[] bytes

/-- `foldInts` is `List.foldl` over the specification. -/
theorem foldInts_eq {α : Type} (f : α → Int → α) (init : α) (bytes : ByteArray) :
    foldInts f init bytes = (ints bytes).foldl f init := by
  unfold foldInts ints
  rw [foldIntTokens_eq, List.foldl_map]

/-- `intArray` lists exactly the signed numbers of the specification, in order. -/
theorem intArray_toList (bytes : ByteArray) : (intArray bytes).toList = ints bytes := by
  have key : ∀ (l : List Int) (a : Array Int),
      (l.foldl (fun a n => a.push n) a).toList = a.toList ++ l := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih => intro a; simp [List.foldl]
  unfold intArray
  rw [foldInts_eq, key]
  simp

/-! ## Signed numbers of a slice

The same reading, straight from the characters of a `String.Slice`, for a short piece of a
line: no copy to a `ByteArray`. The state is a tuple, allocated per character, which is fine for
a few characters but not for a whole input (use `foldInts` there). No theorems yet. -/

/-- One character of `foldSliceInts`: the state is `(acc, cur, inNum, neg)`, as in
`foldIntTokensFrom`. -/
@[inline] def sliceIntStep {α : Type} (f : α → Int → α) :
    α × Nat × Bool × Bool → Char → α × Nat × Bool × Bool
  | (acc, cur, inNum, neg), c =>
    if c.isDigit then (acc, cur * 10 + (c.toNat - 48), true, neg)
    else (if inNum then f acc (signed neg cur) else acc, 0, false, c == '-')

/-- Folds `f` over the signed numbers of `s`, left to right. -/
@[inline] def foldSliceInts {α : Type} (f : α → Int → α) (init : α) (s : String.Slice) : α :=
  let (acc, cur, inNum, neg) := s.foldl (sliceIntStep f) (init, 0, false, false)
  if inNum then f acc (signed neg cur) else acc

/-- The signed numbers of `s`, as an array. -/
@[inline] def sliceInts (s : String.Slice) : Array Int :=
  foldSliceInts (fun a n => a.push n) #[] s

/-! ## Reading what `toString` wrote -/

/-- The byte of an ASCII character. -/
def byte (c : Char) : UInt8 := c.toNat.toUInt8

/-- The bytes of a `String` made of ASCII characters are its characters, one byte each. -/
theorem string_bytes (s : String) (h : ∀ c ∈ s.toList, c.toNat < 128) :
    s.toUTF8.data.toList = s.toList.map byte := by
  have data_utf8Encode (l : List Char) :
      l.utf8Encode.data.toList = l.flatMap String.utf8EncodeChar := by
    induction l with
    | nil => simp [List.utf8Encode_nil]
    | cons c l ih => rw [List.utf8Encode_cons, List.utf8Encode_singleton]; simp [ih]
  have ascii : ∀ l : List Char, (∀ c ∈ l, c.toNat < 128) →
      l.flatMap String.utf8EncodeChar = l.map byte := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons c l ih =>
      intro h
      have hc : c.toNat < 128 := h c (by simp)
      have one : String.utf8EncodeChar c = [byte c] := by
        have size : c.utf8Size = 1 := Char.utf8Size_eq_one_iff.mpr
          (UInt32.le_iff_toNat_le.mpr (show c.toNat ≤ 127 by omega))
        have e : c.val.toUInt8 = byte c := (UInt8.ofNat_uInt32ToNat c.val).symm
        rw [String.utf8EncodeChar_eq_singleton size, e]
      rw [List.flatMap_cons, ih (fun x hx => h x (by simp [hx])), one]
      rfl
  have e : s.toUTF8.data.toList = s.toList.flatMap String.utf8EncodeChar := by
    rw [← data_utf8Encode, ← String.toByteArray_ofList, String.ofList_toList]; rfl
  rw [e]
  exact ascii _ h

/-- A digit character is a digit byte, with the same value, and is ASCII. -/
theorem digit_byte {c : Char} (h : c.isDigit) :
    byte c - 48 < 10 ∧ (byte c - 48).toNat = c.toNat - 48 ∧ c.toNat < 128 := by
  have r : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
    simp [Char.isDigit, UInt32.le_iff_toNat_le] at h
    exact h
  have b : (byte c).toNat = c.toNat := by
    simp [byte, Nat.toUInt8, UInt8.toNat_ofNat']; omega
  have s : (byte c - 48).toNat = c.toNat - 48 := by
    rw [UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.mpr (by rw [b]; exact r.1)), b]
    rfl
  refine ⟨UInt8.lt_iff_toNat_lt.mpr ?_, s, by omega⟩
  rw [s]; show c.toNat - 48 < 10; omega

/-- The characters of a printed number are digits. -/
theorem digits_isDigit (n : Nat) : ∀ d ∈ Nat.toDigits 10 n, d.isDigit :=
  fun _ h => Nat.isDigit_of_mem_toDigits (by omega) (by omega) h

/-- Printing a number gives its decimal digits. -/
theorem toList_toString (n : Nat) : (toString n).toList = Nat.toDigits 10 n := by
  rw [Nat.toString_eq_repr, Nat.toList_repr]

/-- The characters of a printed number are ASCII. -/
theorem toDigits_ascii (n : Nat) : ∀ c ∈ Nat.toDigits 10 n, c.toNat < 128 :=
  fun c h => (digit_byte (digits_isDigit n c h)).2.2

/-- Reading digits: the number grows by one digit per byte. -/
theorem tokensAux_digits (ds : List Char) (digits : ∀ d ∈ ds, d.isDigit) (hne : ds ≠ [])
    (rest : List UInt8) :
    ∀ (cur : Nat) (inNum : Bool),
      tokensAux (ds.map byte ++ rest) cur inNum = tokensAux rest (Nat.ofDigitChars 10 ds cur) true := by
  induction ds with
  | nil => exact absurd rfl hne
  | cons d ds ih =>
    intro cur inNum
    obtain ⟨lt, val, _⟩ := digit_byte (digits d (by simp))
    rw [List.map_cons, List.cons_append, tokensAux]
    simp only [lt, ↓reduceIte, val, Nat.ofDigitChars_cons]
    by_cases h : ds = []
    · subst h
      simp only [List.map_nil, List.nil_append, Nat.ofDigitChars, Nat.mul_comm 10]
      simp [show '0'.toNat = 48 from rfl]
    · rw [ih (fun x hx => digits x (by simp [hx])) h]
      simp only [show '0'.toNat = 48 from rfl, Nat.mul_comm 10]

/-- The printed digits of `n`, read from the start of a number, are the number `n`, still being
read. -/
theorem tokensAux_num (n : Nat) (rest : List UInt8) (inNum : Bool) :
    tokensAux ((Nat.toDigits 10 n).map byte ++ rest) 0 inNum = tokensAux rest n true := by
  rw [tokensAux_digits _ (digits_isDigit n) Nat.toDigits_ne_nil, Nat.ofDigitChars_ten_toDigits]

/-- A printed number followed by a separator `d` (a non-digit byte) is one token, then the
tokens of the rest. -/
theorem tokens_number_sep (n : Nat) (d : UInt8) (hd : ¬ d - 48 < 10) (rest : List UInt8)
    (inNum : Bool) :
    tokensAux ((Nat.toDigits 10 n).map byte ++ d :: rest) 0 inNum
      = (n, d) :: tokensAux rest 0 false := by
  rw [tokensAux_num]
  simp [tokensAux, hd]

/-- A printed number at the end of the text is one token, ended as by a newline. -/
theorem tokens_number_end (n : Nat) (inNum : Bool) :
    tokensAux ((Nat.toDigits 10 n).map byte) 0 inNum = [(n, 10)] := by
  have := tokensAux_num n [] inNum
  rw [List.append_nil] at this
  rw [this]
  simp [tokensAux]

end Aoc.IntAscii

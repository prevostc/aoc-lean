import Aoc.Y2026.Day04.Solution
import Aoc.Lib.IntAscii
import Batteries.Data.List.Basic

/-! The proofs behind `Spec.lean`. Nothing to read here unless you are curious: the
statements worth reading are in that file; the two last theorems below are their unfolded
form. -/

namespace Aoc.Y2026.Day04.Proofs
open Aoc.Y2026.Day04

/-! The definitions of `Spec.lean`, the same terms. -/

def colors : List Char := ['r', 'o', 'y', 'g', 'b', 'v']

abbrev Color := { c : Char // c ∈ colors }

def Matches (inst : List Color) (bar : List Char) : Prop :=
  let ribbon := (List.replicate bar.length inst).flatten
  inst ≠ [] ∧ ∀ want got, (want, got) ∈ bar.zip ribbon → want = '?' ∨ want = got

def Fewest (bar : List Char) (n : Nat) : Prop :=
  (∃ inst, inst.length = n ∧ Matches inst bar) ∧ ∀ inst, Matches inst bar → n ≤ inst.length

/-! ## The loops

The barcode the loops look at is `bs[lo:lo+len]`: bar `i` is `bs[lo + i]!`, and `?` is 63. -/

/-- The positions `i ≥ j` of the class of `j` are `j` itself, and the positions `i ≥ j + p` of
the class of `j + p`. -/
theorem class_step {p j i : Nat} (hp : 0 < p) :
    (j ≤ i ∧ i % p = j % p) ↔ (i = j ∨ (j + p ≤ i ∧ i % p = (j + p) % p)) := by
  rw [Nat.add_mod_right]
  constructor
  · rintro ⟨hji, hm⟩
    by_cases hij : i = j
    · exact Or.inl hij
    · right
      refine ⟨?_, hm⟩
      have hd : p ∣ i - j := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hm)
      have := Nat.le_of_dvd (by omega) hd
      omega
  · rintro (rfl | ⟨h1, h2⟩)
    · exact ⟨Nat.le_refl _, rfl⟩
    · exact ⟨by omega, h2⟩

/-- `classOk` from `j`: all the known bars of the class of `j`, from `j` on, are one color
`c`, which is `cur` unless `cur` is `?`. -/
theorem classOk_iff (bs : ByteArray) (lo len p : Nat) (hp : 0 < p) (j : Nat) (cur : UInt8) :
    classOk bs lo len p hp j cur = true ↔
      ∃ c, (cur = 63 ∨ cur = c) ∧
        ∀ i, j ≤ i → i < len → i % p = j % p → bs[lo + i]! = 63 ∨ bs[lo + i]! = c := by
  induction j, cur using classOk.induct bs lo len p hp with
  | case1 j cur hj _ hc ih =>
    have hc' : bs[lo + j]! = 63 := by simpa using hc
    rw [classOk, ite_eq_left hj]
    dsimp only
    rw [ite_eq_left hc, ih]
    constructor
    · rintro ⟨c, hcur, hall⟩
      refine ⟨c, hcur, fun i hi hil hm => ?_⟩
      rcases (class_step hp).1 ⟨hi, hm⟩ with rfl | ⟨h1, h2⟩
      · exact Or.inl hc'
      · exact hall i h1 hil h2
    · rintro ⟨c, hcur, hall⟩
      exact ⟨c, hcur, fun i h1 hil h2 =>
        hall i (by omega) hil ((class_step hp).2 (Or.inr ⟨h1, h2⟩)).2⟩
  | case2 j cur hj _ hc hcur ih =>
    have hc' : bs[lo + j]! ≠ 63 := by simpa using hc
    rw [classOk, ite_eq_left hj]
    dsimp only
    rw [ite_eq_right hc, ite_eq_left hcur, ih]
    have hcur' : cur = 63 ∨ cur = bs[lo + j]! := by simpa using hcur
    constructor
    · rintro ⟨c, h0, hall⟩
      have h0 : bs[lo + j]! = c := h0.resolve_left hc'
      refine ⟨c, h0 ▸ hcur', fun i hi hil hm => ?_⟩
      rcases (class_step hp).1 ⟨hi, hm⟩ with rfl | ⟨h1, h2⟩
      · exact Or.inr h0
      · exact hall i h1 hil h2
    · rintro ⟨c, -, hall⟩
      have h0 : bs[lo + j]! = c := (hall j (Nat.le_refl _) hj rfl).resolve_left hc'
      exact ⟨c, Or.inr h0, fun i h1 hil h2 =>
        hall i (by omega) hil ((class_step hp).2 (Or.inr ⟨h1, h2⟩)).2⟩
  | case3 j cur hj _ hc hcur =>
    have hc' : bs[lo + j]! ≠ 63 := by simpa using hc
    have hcur' : cur ≠ 63 ∧ cur ≠ bs[lo + j]! := by simpa [not_or] using hcur
    rw [classOk, ite_eq_left hj]
    dsimp only
    rw [ite_eq_right hc, ite_eq_right hcur]
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro c hcur'' hall
    have hc : cur = c := hcur''.resolve_left hcur'.1
    rcases hall j (Nat.le_refl _) hj rfl with h | h
    · exact hc' h
    · exact hcur'.2 (hc ▸ h.symm)
  | case4 j cur hj =>
    rw [classOk, ite_eq_right hj]
    simp only [true_iff]
    exact ⟨cur, Or.inr rfl, fun i h1 h2 _ => absurd h2 (by omega)⟩

/-- `periodOk` from `r`: each class `s` from `r` to `p - 1` has one color `c` that all its
known bars are. -/
theorem periodOk_iff (bs : ByteArray) (lo len p : Nat) (hp : 0 < p) (r : Nat) :
    periodOk bs lo len p hp r = true ↔
      ∀ s, r ≤ s → s < p →
        ∃ c, ∀ i, i < len → i % p = s → bs[lo + i]! = 63 ∨ bs[lo + i]! = c := by
  -- the class of `s < p`, as `classOk_iff` gives it
  have hclass : ∀ s, s < p → (classOk bs lo len p hp s 63 = true ↔
      ∃ c, ∀ i, i < len → i % p = s → bs[lo + i]! = 63 ∨ bs[lo + i]! = c) := by
    intro s hs
    rw [classOk_iff]
    constructor
    · rintro ⟨c, -, hall⟩
      exact ⟨c, fun i hi hm => hall i (hm ▸ Nat.mod_le i p) hi (by rw [hm, Nat.mod_eq_of_lt hs])⟩
    · rintro ⟨c, hall⟩
      exact ⟨c, Or.inl rfl, fun i _ hi hm => hall i hi (by rw [hm, Nat.mod_eq_of_lt hs])⟩
  induction r using periodOk.induct bs lo len p hp with
  | case1 r hr hok ih =>
    rw [periodOk, ite_eq_left hr, ite_eq_left hok]
    refine Iff.trans ih ?_
    constructor
    · intro h s hs hsp
      rcases Nat.eq_or_lt_of_le hs with rfl | hlt
      · exact (hclass r hr).1 hok
      · exact h s hlt hsp
    · intro h s hs hsp
      exact h s (by omega) hsp
  | case2 r hr hok =>
    rw [periodOk, ite_eq_left hr, ite_eq_right hok]
    simp only [Bool.false_eq_true, false_iff]
    intro h
    exact hok ((hclass r hr).2 (h r (Nat.le_refl _) hr))
  | case3 r hr =>
    rw [periodOk, ite_eq_right hr]
    simp only [true_iff]
    intro s h1 h2
    omega

/-- The barcode `bs[lo:lo+len]` has period `p`: one color per class, that its known bars
are. -/
def FitsB (bs : ByteArray) (lo len p : Nat) : Prop :=
  ∃ f : Nat → UInt8, ∀ i, i < len → bs[lo + i]! = 63 ∨ bs[lo + i]! = f (i % p)

theorem periodOk_iff_fits (bs : ByteArray) (lo len p : Nat) (hp : 0 < p) :
    periodOk bs lo len p hp 0 = true ↔ FitsB bs lo len p := by
  rw [periodOk_iff]
  constructor
  · intro h
    refine ⟨fun s => if hs : s < p then Classical.choose (h s (Nat.zero_le _) hs) else 0,
      fun i hi => ?_⟩
    have hs : i % p < p := Nat.mod_lt _ hp
    simp only [dite_eq_left hs]
    exact Classical.choose_spec (h (i % p) (Nat.zero_le _) hs) i hi rfl
  · rintro ⟨f, hf⟩ s _ _
    exact ⟨f s, fun i hi hm => by rw [← hm]; exact hf i hi⟩

/-- The whole barcode is always a period. -/
theorem fits_len (bs : ByteArray) (lo len : Nat) : FitsB bs lo len len :=
  ⟨fun s => bs[lo + s]!, fun i hi => Or.inr (by rw [Nat.mod_eq_of_lt hi])⟩

/-- `fewestFrom` from `p`: a period, and no `q` from `p` up to it is one. -/
theorem fewestFrom_spec (bs : ByteArray) (lo len p : Nat) (hp : 0 < p) (hpl : p ≤ len) :
    p ≤ fewestFrom bs lo len p hp ∧ FitsB bs lo len (fewestFrom bs lo len p hp) ∧
      ∀ q, p ≤ q → q < fewestFrom bs lo len p hp → ¬ FitsB bs lo len q := by
  induction p, hp using fewestFrom.induct bs lo len with
  | case1 p hp hpl' hok =>
    rw [fewestFrom, ite_eq_left hpl', ite_eq_left hok]
    exact ⟨Nat.le_refl _, (periodOk_iff_fits bs lo len p hp).1 hok,
      fun q h1 h2 => absurd h2 (by omega)⟩
  | case2 p hp hpl' hok ih =>
    rw [fewestFrom, ite_eq_left hpl', ite_eq_right hok]
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    refine ⟨by omega, h2, fun q hq hqr => ?_⟩
    rcases Nat.eq_or_lt_of_le hq with rfl | hlt
    · exact fun hf => hok ((periodOk_iff_fits bs lo len _ hp).2 hf)
    · exact h3 q hlt hqr
  | case3 p hp hpl' =>
    rw [fewestFrom, ite_eq_right hpl']
    exact ⟨hpl, fits_len bs lo len, fun q h1 h2 => absurd h2 (by omega)⟩

/-- `fewest`: a period, at least 1, and no smaller one from 1 up. -/
theorem fewest_spec (bs : ByteArray) (lo len : Nat) (hl : 0 < len) :
    0 < fewest bs lo len ∧ FitsB bs lo len (fewest bs lo len) ∧
      ∀ q, 0 < q → q < fewest bs lo len → ¬ FitsB bs lo len q :=
  fewestFrom_spec bs lo len 1 Nat.one_pos hl

/-! ## From bytes to colors, and to `Matches` -/

/-- The byte of an ASCII char. -/
def byte (c : Char) : UInt8 := c.toNat.toUInt8

/-- A bar of a barcode: a color, or `?`. -/
def IsBar (c : Char) : Prop := c ∈ colors ∨ c = '?'

theorem isBar_cases {c : Char} (h : IsBar c) :
    c = 'r' ∨ c = 'o' ∨ c = 'y' ∨ c = 'g' ∨ c = 'b' ∨ c = 'v' ∨ c = '?' := by
  simpa [IsBar, colors, or_assoc] using h

theorem byte_eq_q {c : Char} (h : IsBar c) : byte c = 63 ↔ c = '?' := by
  rcases isBar_cases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem byte_inj {c d : Char} (hc : IsBar c) (hd : IsBar d) : byte c = byte d ↔ c = d := by
  rcases isBar_cases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases isBar_cases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The barcode `bar` has period `p`: one color per class, that its known bars are. -/
def FitsC (bar : List Char) (p : Nat) : Prop :=
  ∃ f : Nat → Char, ∀ i (h : i < bar.length), bar[i] = '?' ∨ bar[i] = f (i % p)

/-- When the bytes `bs[lo:]` are those of `bar`, the loops' period is the barcode's. -/
theorem fitsB_iff_fitsC (bs : ByteArray) (lo : Nat) (bar : List Char)
    (hbar : ∀ c ∈ bar, IsBar c) (hseg : ∀ i (h : i < bar.length), bs[lo + i]! = byte bar[i])
    (p : Nat) : FitsB bs lo bar.length p ↔ FitsC bar p := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun r => (colors.find? (fun c => byte c == f r)).getD '?', fun i hi => ?_⟩
    have hb := hbar _ (List.getElem_mem hi)
    rcases hf i hi with h | h
    · rw [hseg i hi] at h
      exact Or.inl ((byte_eq_q hb).1 h)
    · rw [hseg i hi] at h
      by_cases hq : bar[i] = '?'
      · exact Or.inl hq
      · right
        have hcol : bar[i] ∈ colors := hb.resolve_right hq
        show bar[i] = (colors.find? (fun c => byte c == f (i % p))).getD '?'
        cases hfind : colors.find? (fun c => byte c == f (i % p)) with
        | none => exact absurd (by simp [h]) (List.find?_eq_none.1 hfind _ hcol)
        | some c =>
          have hc : byte c = f (i % p) := by simpa using List.find?_some hfind
          exact (byte_inj hb (Or.inl (List.mem_of_find?_eq_some hfind))).1 (h.trans hc.symm)
  · rintro ⟨f, hf⟩
    refine ⟨fun r => byte (f r), fun i hi => ?_⟩
    rw [hseg i hi]
    rcases hf i hi with h | h
    · rw [h]; exact Or.inl rfl
    · rw [h]; exact Or.inr rfl

theorem length_ribbon {α : Type} (l : List α) (n : Nat) :
    ((List.replicate n l).flatten).length = n * l.length := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, List.flatten_cons, List.length_append, ih, Nat.succ_mul]; omega

/-- Bar `i` of the ribbon is instruction `i % l.length`. -/
theorem getElem_ribbon {α : Type} (l : List α) (hl : 0 < l.length) :
    ∀ n i (h : i < ((List.replicate n l).flatten).length),
      ((List.replicate n l).flatten)[i] = l[i % l.length]'(Nat.mod_lt _ hl) := by
  intro n
  induction n with
  | zero => intro i h; simp at h
  | succ n ih =>
    intro i h
    simp only [List.replicate_succ, List.flatten_cons]
    by_cases hi : i < l.length
    · rw [List.getElem_append_left hi]
      simp only [Nat.mod_eq_of_lt hi]
    · have hlen := length_ribbon l n
      rw [List.getElem_append_right (by omega)]
      have hmod : i % l.length = (i - l.length) % l.length := by
        rw [← Nat.add_mod_right (i - l.length) l.length, Nat.sub_add_cancel (by omega)]
      simp only [hmod]
      exact ih _ (by rw [hlen]; rw [length_ribbon, Nat.succ_mul] at h; omega)

/-- `Matches`, bar by bar: bar `i` is `?` or instruction `i % inst.length`. -/
theorem matches_bars {inst : List Color} {bar : List Char} (hm : Matches inst bar) :
    ∃ hl : 0 < inst.length, ∀ i (h : i < bar.length),
      bar[i] = '?' ∨ bar[i] = (inst[i % inst.length]'(Nat.mod_lt _ hl)).val := by
  obtain ⟨hne, hall⟩ := hm
  have hl := List.length_pos_iff.2 hne
  refine ⟨hl, fun i hi => ?_⟩
  have hlen := length_ribbon inst bar.length
  have hz : i < (bar.zip (List.replicate bar.length inst).flatten).length := by
    rw [List.length_zip, hlen]
    have : bar.length ≤ bar.length * inst.length := Nat.le_mul_of_pos_right _ hl
    omega
  have hmem := List.getElem_mem hz
  rw [List.getElem_zip] at hmem
  have := hall _ _ hmem
  rwa [getElem_ribbon inst hl] at this

theorem matches_fitsC {inst : List Color} {bar : List Char} (hm : Matches inst bar) :
    0 < inst.length ∧ FitsC bar inst.length := by
  obtain ⟨hl, hall⟩ := matches_bars hm
  refine ⟨hl, fun r => if h : r < inst.length then inst[r].val else '?', fun i hi => ?_⟩
  simp only [dite_eq_left (Nat.mod_lt i hl)]
  exact hall i hi

theorem fitsC_matches {bar : List Char} {p : Nat} (hp : 0 < p) (hbar : ∀ c ∈ bar, IsBar c)
    (hf : FitsC bar p) : ∃ inst : List Color, inst.length = p ∧ Matches inst bar := by
  obtain ⟨f, hf⟩ := hf
  let inst : List Color := List.ofFn (n := p) fun r =>
    if h : f r ∈ colors then ⟨f r, h⟩ else ⟨'r', by simp [colors]⟩
  have hl : inst.length = p := List.length_ofFn
  refine ⟨inst, hl, List.length_pos_iff.1 (hl ▸ hp), fun want got hmem => ?_⟩
  obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.1 hmem
  rw [List.getElem_zip] at hkv
  simp only [Prod.mk.injEq] at hkv
  obtain ⟨hw, hg⟩ := hkv
  have hkb : k < bar.length := by rw [List.length_zip] at hk; omega
  rw [← hw, ← hg, getElem_ribbon inst (hl ▸ hp)]
  simp only [inst, List.getElem_ofFn, hl]
  rcases hf k hkb with h | h
  · exact Or.inl h
  · by_cases hq : bar[k] = '?'
    · exact Or.inl hq
    · right
      have hcol : f (k % p) ∈ colors := h ▸ (hbar _ (List.getElem_mem hkb)).resolve_right hq
      simp only [dite_eq_left hcol]
      exact h

/-- What `fewest` computes is the fewest instructions, for the bytes of a barcode. -/
theorem fewest_correct (bs : ByteArray) (lo : Nat) (bar : List Char) (hne : bar ≠ [])
    (hbar : ∀ c ∈ bar, IsBar c) (hseg : ∀ i (h : i < bar.length), bs[lo + i]! = byte bar[i]) :
    Fewest bar (fewest bs lo bar.length) := by
  obtain ⟨hpos, hfit, hmin⟩ := fewest_spec bs lo bar.length (List.length_pos_iff.2 hne)
  have key := fitsB_iff_fitsC bs lo bar hbar hseg
  refine ⟨fitsC_matches hpos hbar ((key _).1 hfit), fun inst hm => ?_⟩
  obtain ⟨hl, hf⟩ := matches_fitsC hm
  exact Nat.le_of_not_lt fun hlt => hmin _ hl hlt ((key _).2 hf)

/-! ## The input -/

/-- A char of the input: a bar, or a newline. -/
def IsChar (c : Char) : Prop := IsBar c ∨ c = '\n'

/-- The chars of the input. -/
def chars (bars : List (List Char)) : List Char := (bars.map (· ++ ['\n'])).flatten

theorem chars_cons (bar : List Char) (bars : List (List Char)) :
    chars (bar :: bars) = bar ++ '\n' :: chars bars := by
  simp [chars]

theorem chars_isChar {bars : List (List Char)} (hc : ∀ bar ∈ bars, ∀ c ∈ bar, IsBar c) :
    ∀ c ∈ chars bars, IsChar c := by
  intro c h
  simp only [chars, List.mem_flatten, List.mem_map] at h
  obtain ⟨_, ⟨bar, hbar, rfl⟩, hcb⟩ := h
  rcases List.mem_append.1 hcb with h | h
  · exact Or.inl (hc bar hbar c h)
  · simp at h; exact Or.inr h

theorem data_utf8Encode (l : List Char) :
    l.utf8Encode.data.toList = l.flatMap String.utf8EncodeChar := by
  induction l with
  | nil => simp [List.utf8Encode_nil]
  | cons c l ih => rw [List.utf8Encode_cons, List.utf8Encode_singleton]; simp [ih]

/-- The bytes of the input are the UTF-8 encodings of its chars. -/
theorem input_bytes (input : String) :
    input.toUTF8.data.toList = input.toList.flatMap String.utf8EncodeChar := by
  rw [← data_utf8Encode, ← String.toByteArray_ofList, String.ofList_toList]; rfl

theorem bytes_map (l : List Char) (h : ∀ c ∈ l, IsChar c) :
    l.flatMap String.utf8EncodeChar = l.map byte := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [List.flatMap_cons, List.map_cons, ih fun d hd => h d (by simp [hd])]
    rcases h c (by simp) with hb | rfl
    · rcases isBar_cases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rfl

/-- The bytes of the input, one per char. -/
theorem input_eq (input : String) (bars : List (List Char)) (hp : input.toList = chars bars)
    (hc : ∀ bar ∈ bars, ∀ c ∈ bar, IsBar c) :
    input.toUTF8.data.toList = (chars bars).map byte := by
  rw [input_bytes, hp, bytes_map _ (chars_isChar hc)]

theorem byte_ne_nl {c : Char} (h : IsBar c) : byte c ≠ 10 := by
  rcases isBar_cases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Byte `i + k` is element `k` of the bytes from `i` on. -/
theorem get_of_drop {bs : ByteArray} {i : Nat} {l : List UInt8} (h : bs.data.toList.drop i = l)
    {k : Nat} (hk : k < l.length) : bs[i + k]! = l[k] := by
  subst h
  have hk' : i + k < bs.size := by simp at hk; omega
  rw [getElem!_pos bs (i + k) hk', List.getElem_drop]
  simp [ByteArray.getElem_eq_getElem_data]

/-- The bytes from `i` on start with `b`. -/
theorem drop_eq_cons {bs : ByteArray} {i : Nat} {b : UInt8} {l : List UInt8}
    (h : bs.data.toList.drop i = b :: l) :
    ∃ hi : i < bs.size, bs[i] = b ∧ bs.data.toList.drop (i + 1) = l := by
  have hi : i < bs.size := by
    have := congrArg List.length h
    simp at this
    omega
  refine ⟨hi, ?_⟩
  rw [Aoc.IntAscii.drop_cons bs i hi] at h
  exact List.cons.inj h

/-! ### Part 2: the bytes without their newlines -/

theorem joinGo_data (bs : ByteArray) (i : Nat) (out : ByteArray) :
    (joinGo bs i out).data.toList = out.data.toList ++ (bs.data.toList.drop i).filter (· != 10) := by
  induction i, out using joinGo.induct bs with
  | case1 i out h ih =>
    rw [joinGo, dite_eq_left h]
    refine ih.trans ?_
    rw [Aoc.IntAscii.drop_cons bs i h]
    by_cases h10 : bs[i] = 10
    · simp [h10]
    · simp [h10, ByteArray.data_push]
  | case2 i out h =>
    rw [joinGo, dite_eq_right h, List.drop_of_length_le (by simp; omega)]
    simp

theorem filter_chars {bars : List (List Char)} (hc : ∀ bar ∈ bars, ∀ c ∈ bar, IsBar c) :
    ((chars bars).map byte).filter (· != 10) = bars.flatten.map byte := by
  induction bars with
  | nil => rfl
  | cons bar bars ih =>
    rw [chars_cons, List.map_append, List.filter_append, List.map_cons, List.filter_cons,
      ih fun b hb => hc b (by simp [hb]), List.filter_eq_self.2]
    · simp [byte]
    · intro a ha
      obtain ⟨c, hcm, rfl⟩ := List.mem_map.1 ha
      simpa using byte_ne_nl (hc bar (by simp) c hcm)

/-- The unfolded form of `Spec.part2_correct`. -/
theorem part2_ok (input : String) (bars : List (List Char))
    (hp : input.toList = (bars.map (· ++ ['\n'])).flatten) (hs : bars ≠ [])
    (hn : ∀ bar ∈ bars, bar ≠ []) (hc : ∀ bar ∈ bars, ∀ c ∈ bar, c ∈ colors ∨ c = '?') :
    Fewest bars.flatten (part2 input) := by
  have hdata : (joinGo input.toUTF8 0 (ByteArray.emptyWithCapacity input.toUTF8.size)).data.toList =
      bars.flatten.map byte := by
    rw [joinGo_data, List.drop_zero, input_eq input bars hp hc, filter_chars hc]
    simp [ByteArray.emptyWithCapacity]
    rfl
  unfold part2
  dsimp only
  generalize joinGo input.toUTF8 0 (ByteArray.emptyWithCapacity input.toUTF8.size) = bar at hdata
  have hsize : bar.size = bars.flatten.length := by
    have := congrArg List.length hdata
    rw [List.length_map] at this
    simpa using this
  rw [hsize]
  refine fewest_correct bar 0 _ ?_ ?_ ?_
  · obtain ⟨b, bs', rfl⟩ := List.exists_cons_of_ne_nil hs
    simp [hn b (by simp)]
  · intro c h
    obtain ⟨b, hb, hcb⟩ := List.mem_flatten.1 h
    exact hc b hb c hcb
  · intro i hi
    have h0 : bar.data.toList.drop 0 = bars.flatten.map byte := hdata
    have := get_of_drop h0 (k := i) (by rw [List.length_map]; exact hi)
    rw [this, List.getElem_map]

/-! ### Part 1: line by line -/

theorem lineEnd_eq (bs : ByteArray) (rest : List UInt8) :
    ∀ (bar : List Char), (∀ c ∈ bar, IsBar c) →
      ∀ i, bs.data.toList.drop i = bar.map byte ++ 10 :: rest → lineEnd bs i = i + bar.length := by
  intro bar
  induction bar with
  | nil =>
    intro _ i h
    obtain ⟨hi, hb, -⟩ := drop_eq_cons h
    rw [lineEnd, dite_eq_left hi, ite_eq_left (by simp [hb])]
    rfl
  | cons c bar ih =>
    intro hbar i h
    obtain ⟨hi, hb, hd⟩ := drop_eq_cons h
    have hc : bs[i] ≠ 10 := hb ▸ byte_ne_nl (hbar c (by simp))
    rw [lineEnd, dite_eq_left hi, ite_eq_right (by simpa using hc),
      ih (fun d hd => hbar d (by simp [hd])) (i + 1) hd]
    simp
    omega

theorem part1Go_eq (bs : ByteArray) : ∀ (rest : List (List Char)) (i acc : Nat),
    bs.data.toList.drop i = (chars rest).map byte →
    (∀ bar ∈ rest, bar ≠ []) → (∀ bar ∈ rest, ∀ c ∈ bar, IsBar c) →
    ∃ ns, List.Forall₂ Fewest rest ns ∧ part1Go bs i acc = acc + ns.sum := by
  intro rest
  induction rest with
  | nil =>
    intro i acc h _ _
    have hi : ¬ i < bs.size := by
      have := List.drop_eq_nil_iff.1 h
      simp at this
      omega
    refine ⟨[], List.Forall₂.nil, ?_⟩
    rw [part1Go, ite_eq_right hi]
    rfl
  | cons bar rest ih =>
    intro i acc h hn hc
    rw [chars_cons, List.map_append, List.map_cons] at h
    have hbar := hc bar (by simp)
    have hne := hn bar (by simp)
    have hi : i < bs.size := by
      have := congrArg List.length h
      simp at this
      omega
    have he := lineEnd_eq bs _ bar hbar i h
    have hd : bs.data.toList.drop (i + bar.length + 1) = (chars rest).map byte := by
      rw [show i + bar.length + 1 = i + (bar.length + 1) by omega, ← List.drop_drop, h,
        List.drop_append]
      simp
    have hseg : ∀ k (hk : k < bar.length), bs[i + k]! = byte bar[k] := by
      intro k hk
      rw [get_of_drop h (by simp; omega), List.getElem_append_left (by simpa using hk)]
      simp
    obtain ⟨ns, hns, heq⟩ := ih (i + bar.length + 1) (acc + fewest bs i bar.length) hd
      (fun b hb => hn b (by simp [hb])) (fun b hb => hc b (by simp [hb]))
    refine ⟨fewest bs i bar.length :: ns,
      List.Forall₂.cons (fewest_correct bs i bar hne hbar hseg) hns, ?_⟩
    rw [part1Go, ite_eq_left hi]
    dsimp only
    rw [he, show i + bar.length - i = bar.length by omega, heq, List.sum_cons]
    omega

/-- The unfolded form of `Spec.part1_correct`. -/
theorem part1_ok (input : String) (bars : List (List Char))
    (hp : input.toList = (bars.map (· ++ ['\n'])).flatten) (_hs : bars ≠ [])
    (hn : ∀ bar ∈ bars, bar ≠ []) (hc : ∀ bar ∈ bars, ∀ c ∈ bar, c ∈ colors ∨ c = '?') :
    ∃ ns, List.Forall₂ Fewest bars ns ∧ part1 input = ns.sum := by
  obtain ⟨ns, hns, heq⟩ := part1Go_eq input.toUTF8 bars 0 0
    (by rw [List.drop_zero]; exact input_eq input bars hp hc) hn hc
  exact ⟨ns, hns, by rw [part1, heq, Nat.zero_add]⟩

set_option hygiene false in
/-- Closes the goal of `Spec.part1_correct` / `Spec.part2_correct` from the unfolded theorem
`p` (`part1_ok` / `part2_ok`): this is all the glue between the two files, kept here so that
`Spec.lean` has nothing to show but statements. It unpacks `InputSpec` (`h`) and packs what
`p` proves into `PartNSpec`: the definitions are the same terms on both sides. -/
macro "from_proofs " p:term : tactic =>
  `(tactic| (
    obtain ⟨hp, hs, hn, hc⟩ := h
    exact ⟨$p input _ hp hs hn hc⟩))

end Aoc.Y2026.Day04.Proofs

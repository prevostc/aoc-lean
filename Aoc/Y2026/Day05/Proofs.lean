import Aoc.Y2026.Day05.Solution

/-! The proofs behind `Spec.lean`. Nothing to read here unless you are curious: the
statements worth reading are in that file; the two last theorems below are their unfolded
form.

Four steps:

* Digits. Pressing a button on the text of a number, as the spec does, gives the arithmetic
  of `step` (`press_eq`); below `10000` the machine integers of part 2 agree (`fast_toNat`).
* Searches. Both are the same search on lists without repeats (`searchL`): after `k` layers
  it holds the numbers at most `k` presses away (`searchL_within`), and run to the end it is
  closed under the buttons (`searchL_closed`).
* The two representations. `search` and `search4` follow `searchL`, their tables of seen
  numbers matching the list (`search_eq`, `search4_eq`).
* The input. Reading the labels of some buttons gives these buttons back (`parse_eq`). -/

namespace Aoc.Y2026.Day05.Proofs
open Aoc.Y2026.Day05

/-! ### The definitions of `Spec.lean`, again

`Spec.lean` imports this file, so they can't come from there. They are stated here on the
buttons of the solution; `from_proofs1` and `from_proofs2`, at the bottom, translate the
buttons of the spec into these: they would fail to build if the two disagreed. -/

def screen (v : Nat) : List Char := Nat.toDigits 10 v

def value (ds : List Char) : Nat := Nat.ofDigitChars 10 ds 0

def press (v : Nat) : Button → Nat
  | .append a => value (screen v ++ [Nat.digitChar a])
  | .mul k => v * k
  | .div k => v / k
  | .replace a b =>
    value ((screen v).map fun c => if c = Nat.digitChar a then Nat.digitChar b else c)
  | .oct => value (Nat.toDigits 8 v)
  | .bksp => value (screen v).dropLast

def label : Button → String
  | .append a => s!"[{a}]"
  | .mul k => s!"[*{k}]"
  | .div k => s!"[/{k}]"
  | .replace a b => s!"[{a}->{b}]"
  | .oct => "[oct]"
  | .bksp => "[bksp]"

/-- The promise on the input: `[a]` and `[a->b]` only use single digits. -/
def Valid : Button → Prop
  | .append a => a < 10
  | .replace a b => a < 10 ∧ b < 10
  | _ => True

/-! ### Digits -/

theorem digitChar_inj {x y : Nat} (hx : x < 10) (hy : y < 10) :
    Nat.digitChar x = Nat.digitChar y ↔ x = y := by
  constructor
  · intro h
    have := congrArg Char.toNat h
    rw [Nat.toNat_digitChar_of_lt_ten hx, Nat.toNat_digitChar_of_lt_ten hy] at this
    omega
  · rintro rfl; rfl

theorem value_snoc (ds : List Char) {d : Nat} (hd : d < 10) :
    value (ds ++ [Nat.digitChar d]) = value ds * 10 + d := by
  rw [value, Nat.ofDigitChars_append, Nat.ofDigitChars_cons_digitChar_of_lt_ten hd,
    Nat.ofDigitChars_nil, value, Nat.mul_comm]

theorem value_single {d : Nat} (hd : d < 10) : value [Nat.digitChar d] = d := by
  have := value_snoc [] hd
  simpa [value, Nat.ofDigitChars_nil] using this

theorem value_screen (v : Nat) : value (screen v) = v := Nat.ofDigitChars_ten_toDigits

theorem screen_small {v : Nat} (h : v < 10) : screen v = [Nat.digitChar v] :=
  Nat.toDigits_of_lt_base h

theorem screen_big {v : Nat} (h : ¬v < 10) :
    screen v = screen (v / 10) ++ [Nat.digitChar (v % 10)] := by
  rw [screen, Nat.toDigits_eq_ite (by omega), ite_eq_right h]; rfl

theorem replace_value {a b : Nat} (ha : a < 10) (hb : b < 10) (v : Nat) :
    value ((screen v).map fun c => if c = Nat.digitChar a then Nat.digitChar b else c)
      = replaceDigits a b v := by
  have swap : ∀ d, d < 10 → (if Nat.digitChar d = Nat.digitChar a then Nat.digitChar b
      else Nat.digitChar d) = Nat.digitChar (if d = a then b else d) := by
    intro d hd
    by_cases h : d = a
    · simp [h]
    · rw [ite_eq_right h, ite_eq_right (mt (digitChar_inj hd ha).mp h)]
  have bound : ∀ d, d < 10 → (if d = a then b else d) < 10 := by
    intro d hd; split <;> omega
  induction v using Nat.strongRecOn with
  | _ v ih =>
    rw [replaceDigits]
    by_cases h : v < 10
    · rw [ite_eq_left h, screen_small h, List.map_cons, List.map_nil, swap v h,
        value_single (bound v h)]
    · have hm : v % 10 < 10 := Nat.mod_lt _ (by omega)
      rw [ite_eq_right h, screen_big h, List.map_append, List.map_cons, List.map_nil, swap _ hm,
        value_snoc _ (bound _ hm), ih (v / 10) (by omega)]

theorem oct_value (v : Nat) : value (Nat.toDigits 8 v) = octDigits v := by
  induction v using Nat.strongRecOn with
  | _ v ih =>
    rw [octDigits, Nat.toDigits_eq_ite (by omega)]
    by_cases h : v < 8
    · rw [ite_eq_left h, ite_eq_left h, value_single (by omega)]
    · rw [ite_eq_right h, ite_eq_right h, value_snoc _ (by omega), ih (v / 8) (by omega)]

theorem bksp_value (v : Nat) : value (screen v).dropLast = v / 10 := by
  by_cases h : v < 10
  · rw [screen_small h, Nat.div_eq_of_lt h]; rfl
  · rw [screen_big h, List.dropLast_concat, value_screen]

theorem press_eq {b : Button} (hb : Valid b) (v : Nat) : press v b = step b v := by
  cases b with
  | append a => simp only [press, step]; rw [value_snoc _ hb, value_screen]
  | mul k => rfl
  | div k => rfl
  | replace a c => exact replace_value hb.1 hb.2 v
  | oct => exact oct_value v
  | bksp => exact bksp_value v

/-! ### Machine integers -/

theorem replaceDigits_small {a b v : Nat} (h : v < 10) :
    replaceDigits a b v = if v = a then b else v := by
  rw [replaceDigits, ite_eq_left h]

theorem replaceDigits_big {a b v : Nat} (h : ¬v < 10) :
    replaceDigits a b v = replaceDigits a b (v / 10) * 10 + (if v % 10 = a then b else v % 10) := by
  rw [replaceDigits, ite_eq_right h]

theorem replaceDigits_2 {a b v : Nat} (h : ¬v < 10) (h' : v < 100) :
    replaceDigits a b v
      = (if v / 10 = a then b else v / 10) * 10 + (if v % 10 = a then b else v % 10) := by
  rw [replaceDigits_big h, replaceDigits_small (by omega)]

theorem replaceDigits_3 {a b v : Nat} (h : ¬v < 100) (h' : v < 1000) :
    replaceDigits a b v
      = (if v / 100 = a then b else v / 100) * 100
        + (if v / 10 % 10 = a then b else v / 10 % 10) * 10
        + (if v % 10 = a then b else v % 10) := by
  rw [replaceDigits_big (by omega), replaceDigits_2 (by omega) (by omega),
    show v / 10 / 10 = v / 100 by omega]
  omega

theorem replaceDigits_4 {a b v : Nat} (h : ¬v < 1000) (h' : v < 10000) :
    replaceDigits a b v
      = (if v / 1000 = a then b else v / 1000) * 1000
        + (if v / 100 % 10 = a then b else v / 100 % 10) * 100
        + (if v / 10 % 10 = a then b else v / 10 % 10) * 10
        + (if v % 10 = a then b else v % 10) := by
  rw [replaceDigits_big (by omega), replaceDigits_3 (by omega) (by omega),
    show v / 10 / 100 = v / 1000 by omega, show v / 10 / 10 % 10 = v / 100 % 10 by omega]
  omega

theorem replaceDigits_lt {a b v : Nat} (hb : b < 10) (hv : v < 10000) :
    replaceDigits a b v < 10000 := by
  have s : ∀ d, d < 10 → (if d = a then b else d) < 10 := by intro d hd; split <;> omega
  by_cases h1 : v < 10
  · rw [replaceDigits_small h1]; have := s v h1; omega
  by_cases h2 : v < 100
  · rw [replaceDigits_2 h1 h2]
    have := s (v / 10) (by omega); have := s (v % 10) (by omega); omega
  by_cases h3 : v < 1000
  · rw [replaceDigits_3 h2 h3]
    have := s (v / 100) (by omega); have := s (v / 10 % 10) (by omega)
    have := s (v % 10) (by omega); omega
  rw [replaceDigits_4 h3 hv]
  have := s (v / 1000) (by omega); have := s (v / 100 % 10) (by omega)
  have := s (v / 10 % 10) (by omega); have := s (v % 10) (by omega); omega

theorem swap32_toNat (a b d : UInt32) :
    (swap32 a b d).toNat = if d.toNat = a.toNat then b.toNat else d.toNat := by
  by_cases h : d = a
  · simp [swap32, h]
  · rw [swap32, ite_eq_right (by simpa using h), ite_eq_right (mt UInt32.toNat_inj.mp h)]

theorem replace32_toNat {a b v : UInt32} (_ : a.toNat < 10) (hb : b.toNat < 10)
    (hv : v.toNat < 10000) :
    (replace32 a b v).toNat = replaceDigits a.toNat b.toNat v.toNat := by
  have s : ∀ d : UInt32, d.toNat < 10 → (swap32 a b d).toNat < 10 := by
    intro d hd; rw [swap32_toNat]; split <;> omega
  have lt : ∀ c : UInt32, (v < c) ↔ v.toNat < c.toNat := fun _ => UInt32.lt_iff_toNat_lt
  have e10 : (10 : UInt32).toNat = 10 := rfl
  have e100 : (100 : UInt32).toNat = 100 := rfl
  have e1000 : (1000 : UInt32).toNat = 1000 := rfl
  unfold replace32
  simp only [lt, e10, e100, e1000]
  by_cases h1 : v.toNat < 10
  · rw [ite_eq_left h1, replaceDigits_small h1, swap32_toNat]
  rw [ite_eq_right h1]
  by_cases h2 : v.toNat < 100
  · have p := s (v / 10) (by simp [UInt32.toNat_div]; omega)
    have q := s (v % 10) (by simp [UInt32.toNat_mod]; omega)
    rw [ite_eq_left h2, replaceDigits_2 h1 h2]
    simp only [swap32_toNat, UInt32.toNat_div, UInt32.toNat_mod, UInt32.toNat_add,
      UInt32.toNat_mul, e10] at p q ⊢
    omega
  rw [ite_eq_right h2]
  by_cases h3 : v.toNat < 1000
  · have p := s (v / 100) (by simp [UInt32.toNat_div]; omega)
    have q := s (v / 10 % 10) (by simp [UInt32.toNat_div, UInt32.toNat_mod]; omega)
    have r := s (v % 10) (by simp [UInt32.toNat_mod]; omega)
    rw [ite_eq_left h3, replaceDigits_3 h2 h3]
    simp only [swap32_toNat, UInt32.toNat_div, UInt32.toNat_mod, UInt32.toNat_add,
      UInt32.toNat_mul, e10, e100] at p q r ⊢
    omega
  have p := s (v / 1000) (by simp [UInt32.toNat_div]; omega)
  have q := s (v / 100 % 10) (by simp [UInt32.toNat_div, UInt32.toNat_mod]; omega)
  have r := s (v / 10 % 10) (by simp [UInt32.toNat_div, UInt32.toNat_mod]; omega)
  have t := s (v % 10) (by simp [UInt32.toNat_mod]; omega)
  rw [ite_eq_right h3, replaceDigits_4 h3 hv]
  simp only [swap32_toNat, UInt32.toNat_div, UInt32.toNat_mod, UInt32.toNat_add,
    UInt32.toNat_mul, e10, e100, e1000] at p q r t ⊢
  omega

theorem le_octDigits (v : Nat) : v ≤ octDigits v := by
  induction v using Nat.strongRecOn with
  | _ v ih =>
    rw [octDigits]
    split
    · omega
    · have := ih (v / 8) (by omega); omega

theorem octDigits_big {v : Nat} (h : ¬v < 8) : octDigits v = octDigits (v / 8) * 10 + v % 8 := by
  rw [octDigits, ite_eq_right h]

theorem octDigits_small {v : Nat} (h : v < 8) : octDigits v = v := by
  rw [octDigits, ite_eq_left h]

theorem octDigits_four {v : Nat} (h : v < 4096) :
    octDigits v = v / 512 * 1000 + v / 64 % 8 * 100 + v / 8 % 8 * 10 + v % 8 := by
  have two : ∀ w, w < 64 → octDigits w = w / 8 * 10 + w % 8 := by
    intro w hw
    by_cases h : w < 8
    · rw [octDigits_small h]; omega
    · rw [octDigits_big h, octDigits_small (by omega)]
  have three : ∀ w, w < 512 → octDigits w = w / 64 * 100 + w / 8 % 8 * 10 + w % 8 := by
    intro w hw
    by_cases h : w < 64
    · rw [two w h]; omega
    · rw [octDigits_big (by omega), two (w / 8) (by omega)]; omega
  by_cases h' : v < 512
  · rw [three v h']; omega
  · rw [octDigits_big (by omega), three (v / 8) (by omega)]; omega

theorem octDigits_ge {v : Nat} (h : 4096 ≤ v) : 10000 ≤ octDigits v := by
  have a : 512 ≤ v / 8 := by omega
  have b : 64 ≤ v / 8 / 8 := by omega
  have c : 8 ≤ v / 8 / 8 / 8 := by omega
  have d : 1 ≤ v / 8 / 8 / 8 / 8 := by omega
  have e := le_octDigits (v / 8 / 8 / 8 / 8)
  rw [octDigits_big (v := v) (by omega), octDigits_big (v := v / 8) (by omega),
    octDigits_big (v := v / 8 / 8) (by omega), octDigits_big (v := v / 8 / 8 / 8) (by omega)]
  omega

theorem oct32_toNat {v : UInt32} (h : v.toNat < 4096) : (oct32 v).toNat = octDigits v.toNat := by
  rw [octDigits_four h]
  simp only [oct32, UInt32.toNat_div, UInt32.toNat_mod, UInt32.toNat_add, UInt32.toNat_mul,
    show (512 : UInt32).toNat = 512 from rfl, show (64 : UInt32).toNat = 64 from rfl,
    show (8 : UInt32).toNat = 8 from rfl, show (1000 : UInt32).toNat = 1000 from rfl,
    show (100 : UInt32).toNat = 100 from rfl, show (10 : UInt32).toNat = 10 from rfl]
  omega

/-- The function of the loop `layer4` runs for a button. -/
def fast : Button → UInt32 → UInt32
  | .append a => fun v => if v < 1000 then v * 10 + a.toUInt32 else v
  | .mul k => fun v => let w := v * (min k 10000).toUInt32; if w < 10000 then w else v
  | .div k => fun v => v / (min k 10000).toUInt32
  | .replace a b => fun v => replace32 a.toUInt32 b.toUInt32 v
  | .oct => fun v => if v < 4096 then oct32 v else v
  | .bksp => fun v => v / 10

/-- A press on a four-digit screen. -/
def limited (b : Button) (v : Nat) : Nat := if step b v < 10000 then step b v else v

theorem limited_lt {b : Button} {v : Nat} (hv : v < 10000) : limited b v < 10000 := by
  unfold limited; split <;> assumption

theorem toNat_toUInt32 {n : Nat} (h : n < 4294967296) : n.toUInt32.toNat = n := by
  simp [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt h]

theorem limited_of_lt {b : Button} {v w : Nat} (e : step b v = w) (h : w < 10000) :
    limited b v = w := by
  rw [limited, e, ite_eq_left h]

theorem limited_of_ge {b : Button} {v w : Nat} (e : step b v = w) (h : ¬w < 10000) :
    limited b v = v := by
  rw [limited, e, ite_eq_right h]

theorem fast_toNat {b : Button} (hb : Valid b) {v : UInt32} (hv : v.toNat < 10000) :
    (fast b v).toNat = limited b v.toNat := by
  have e10 : (10 : UInt32).toNat = 10 := rfl
  have e1000 : (1000 : UInt32).toNat = 1000 := rfl
  have e4096 : (4096 : UInt32).toNat = 4096 := rfl
  have e10000 : (10000 : UInt32).toNat = 10000 := rfl
  cases b with
  | append a =>
    have ha : a < 10 := hb
    have es : step (.append a) v.toNat = v.toNat * 10 + a := rfl
    dsimp only [fast]
    simp only [UInt32.lt_iff_toNat_lt, e1000]
    by_cases h : v.toNat < 1000
    · rw [ite_eq_left h, limited_of_lt es (by omega)]
      simp only [UInt32.toNat_add, UInt32.toNat_mul, e10, toNat_toUInt32 (n := a) (by omega)]
      omega
    · rw [ite_eq_right h, limited_of_ge es (by omega)]
  | mul k =>
    have es : step (.mul k) v.toNat = v.toNat * k := rfl
    have hk : (min k 10000).toUInt32.toNat = min k 10000 := toNat_toUInt32 (by omega)
    have bound : v.toNat * min k 10000 ≤ 9999 * 10000 :=
      Nat.mul_le_mul (by omega) (Nat.min_le_right _ _)
    have hw : (v * (min k 10000).toUInt32).toNat = v.toNat * min k 10000 := by
      rw [UInt32.toNat_mul, hk, Nat.mod_eq_of_lt (by omega)]
    have capped : v.toNat * min k 10000 = v.toNat * k ∨
        (10000 ≤ v.toNat * min k 10000 ∧ 10000 ≤ v.toNat * k) := by
      by_cases h : k ≤ 10000
      · exact Or.inl (by rw [Nat.min_eq_left h])
      · by_cases h0 : v.toNat = 0
        · exact Or.inl (by simp [h0])
        · rw [Nat.min_eq_right (by omega)]
          have h1 : 10000 ≤ v.toNat * 10000 := Nat.le_mul_of_pos_left _ (by omega)
          have h2 : v.toNat * 10000 ≤ v.toNat * k := Nat.mul_le_mul_left _ (by omega)
          exact Or.inr ⟨h1, by omega⟩
    dsimp only [fast]
    simp only [UInt32.lt_iff_toNat_lt, e10000, hw]
    by_cases h : v.toNat * k < 10000
    · rw [ite_eq_left (show v.toNat * min k 10000 < 10000 by omega), limited_of_lt es h, hw]
      omega
    · rw [ite_eq_right (show ¬v.toNat * min k 10000 < 10000 by omega), limited_of_ge es h]
  | div k =>
    have es : step (.div k) v.toNat = v.toNat / k := rfl
    have hk : (min k 10000).toUInt32.toNat = min k 10000 := toNat_toUInt32 (by omega)
    have hd : v.toNat / k < 10000 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hv
    dsimp only [fast]
    rw [limited_of_lt es hd, UInt32.toNat_div, hk]
    by_cases h : k ≤ 10000
    · rw [Nat.min_eq_left h]
    · rw [Nat.min_eq_right (by omega), Nat.div_eq_of_lt hv, Nat.div_eq_of_lt (by omega)]
  | replace a c =>
    have es : step (.replace a c) v.toNat = replaceDigits a c v.toNat := rfl
    have ha : a < 10 := hb.1
    have hc : c < 10 := hb.2
    have ea := toNat_toUInt32 (n := a) (by omega)
    have ec := toNat_toUInt32 (n := c) (by omega)
    dsimp only [fast]
    rw [limited_of_lt es (replaceDigits_lt hc hv), replace32_toNat (by omega) (by omega) hv, ea, ec]
  | oct =>
    have es : step .oct v.toNat = octDigits v.toNat := rfl
    dsimp only [fast]
    simp only [UInt32.lt_iff_toNat_lt, e4096]
    by_cases h : v.toNat < 4096
    · have lt : octDigits v.toNat < 10000 := by rw [octDigits_four h]; omega
      rw [ite_eq_left h, limited_of_lt es lt, oct32_toNat h]
    · have ge := octDigits_ge (v := v.toNat) (by omega)
      rw [ite_eq_right h, limited_of_ge es (by omega)]
  | bksp =>
    have es : step .bksp v.toNat = v.toNat / 10 := rfl
    dsimp only [fast]
    rw [limited_of_lt es (by omega), UInt32.toNat_div, e10]

/-! ### The search, on lists without repeats -/

section Search

variable {α β : Type} [DecidableEq α]

def addNew (l : List α) (w : α) : List α := if w ∈ l then l else l ++ [w]

theorem mem_addNew {l : List α} {w x : α} : x ∈ addNew l w ↔ x ∈ l ∨ x = w := by
  unfold addNew
  split
  · constructor
    · exact Or.inl
    · rintro (h | rfl) <;> assumption
  · simp

theorem nodup_addNew {l : List α} (h : l.Nodup) (w : α) : (addNew l w).Nodup := by
  unfold addNew
  split
  · exact h
  · rename_i hw
    rw [List.nodup_append]
    refine ⟨h, by simp, ?_⟩
    intro a ha b hb e
    simp at hb
    subst e hb
    exact hw ha

theorem prefix_addNew (l : List α) (w : α) : l <+: addNew l w := by
  unfold addNew
  split
  · exact List.prefix_refl _
  · exact List.prefix_append _ _

theorem foldl_addNew (ws : List α) : ∀ l : List α, l.Nodup →
    (ws.foldl addNew l).Nodup ∧ l <+: ws.foldl addNew l ∧
      ∀ x, x ∈ ws.foldl addNew l ↔ x ∈ l ∨ x ∈ ws := by
  induction ws with
  | nil => intro l h; simp [h]
  | cons w ws ih =>
    intro l h
    obtain ⟨n, p, m⟩ := ih (addNew l w) (nodup_addNew h w)
    refine ⟨n, (prefix_addNew l w).trans p, fun x => ?_⟩
    rw [List.foldl_cons, m, mem_addNew, List.mem_cons, or_assoc]

/-- The entries `lo..hi` of a list. -/
def slice (l : List α) (lo hi : Nat) : List α := (l.take hi).drop lo

omit [DecidableEq α] in
theorem slice_prefix {l l' : List α} (p : l <+: l') {lo hi : Nat} (h : hi ≤ l.length) :
    slice l' lo hi = slice l lo hi := by
  obtain ⟨t, rfl⟩ := p
  rw [slice, slice, List.take_append_of_le_length h]

def sweepL (f : α → α) (lo hi : Nat) (l : List α) : List α := ((slice l lo hi).map f).foldl addNew l

def layerL (f : β → α → α) (lo hi : Nat) : List β → List α → List α
  | [], l => l
  | b :: bs, l => layerL f lo hi bs (sweepL (f b) lo hi l)

def searchL (f : β → α → α) (bs : List β) : Nat → Nat → List α → List α
  | 0, _, l => l
  | n + 1, lo, l =>
    if lo < l.length then searchL f bs n l.length (layerL f lo l.length bs l) else l

theorem layerL_spec (f : β → α → α) (lo hi : Nat) (bs : List β) : ∀ l : List α, l.Nodup →
    hi ≤ l.length →
    (layerL f lo hi bs l).Nodup ∧ l <+: layerL f lo hi bs l ∧
      ∀ x, x ∈ layerL f lo hi bs l ↔ x ∈ l ∨ ∃ b ∈ bs, ∃ v ∈ slice l lo hi, f b v = x := by
  induction bs with
  | nil => intro l h _; simp [layerL, h]
  | cons b bs ih =>
    intro l h hh
    obtain ⟨n, p, m⟩ := foldl_addNew ((slice l lo hi).map (f b)) l h
    obtain ⟨n', p', m'⟩ := ih (sweepL (f b) lo hi l) n (Nat.le_trans hh p.length_le)
    refine ⟨n', p.trans p', fun x => ?_⟩
    rw [layerL, m', sweepL, m, slice_prefix p hh, List.mem_map]
    simp only [List.mem_cons, exists_eq_or_imp, or_assoc]

/-- Every button pressed on a number of `u` gives a number of `l`. -/
def Closed (f : β → α → α) (bs : List β) (l u : List α) : Prop := ∀ v ∈ u, ∀ b ∈ bs, f b v ∈ l

/-- The numbers at most `k` presses away from `z`. -/
def Within (f : β → α → α) (bs : List β) (z : α) : Nat → α → Prop
  | 0, x => x = z
  | k + 1, x => Within f bs z k x ∨ ∃ b ∈ bs, ∃ v, Within f bs z k v ∧ f b v = x

omit [DecidableEq α] in
theorem mem_slice_length (l : List α) (lo : Nat) : slice l lo l.length = l.drop lo := by
  rw [slice, List.take_length]

/-- One more layer, on a list closed up to `lo`. -/
theorem layer_step (f : β → α → α) (bs : List β) (l : List α) (lo : Nat) (h : l.Nodup)
    (c : Closed f bs l (l.take lo)) :
    let l' := layerL f lo l.length bs l
    l'.Nodup ∧ l <+: l' ∧ Closed f bs l' (l'.take l.length) ∧
      ∀ x, x ∈ l' ↔ x ∈ l ∨ ∃ b ∈ bs, ∃ v ∈ l, f b v = x := by
  intro l'
  obtain ⟨n, p, m⟩ := layerL_spec f lo l.length bs l h (Nat.le_refl _)
  have all : ∀ x, x ∈ l' ↔ x ∈ l ∨ ∃ b ∈ bs, ∃ v ∈ l, f b v = x := by
    intro x
    rw [m, mem_slice_length]
    constructor
    · rintro (hx | ⟨b, hb, v, hv, e⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨b, hb, v, List.mem_of_mem_drop hv, e⟩
    · rintro (hx | ⟨b, hb, v, hv, e⟩)
      · exact Or.inl hx
      · rw [← List.take_append_drop lo l, List.mem_append] at hv
        rcases hv with hv | hv
        · exact Or.inl (e ▸ c v hv b hb)
        · exact Or.inr ⟨b, hb, v, hv, e⟩
  refine ⟨n, p, ?_, all⟩
  have e : l'.take l.length = l := (List.prefix_iff_eq_take.mp p).symm
  intro v hv b hb
  rw [e] at hv
  exact (all _).mpr (Or.inr ⟨b, hb, v, hv, rfl⟩)

omit [DecidableEq α] in
theorem within_closed (f : β → α → α) (bs : List β) (z : α) (l : List α) (k : Nat)
    (m : ∀ x, x ∈ l ↔ Within f bs z k x) (c : Closed f bs l l) :
    ∀ n x, Within f bs z (k + n) x ↔ x ∈ l := by
  intro n
  induction n with
  | zero => intro x; exact (m x).symm
  | succ n ih =>
    intro x
    rw [show k + (n + 1) = (k + n) + 1 by omega, Within]
    constructor
    · rintro (hx | ⟨b, hb, v, hv, e⟩)
      · exact (ih x).mp hx
      · exact e ▸ c v ((ih v).mp hv) b hb
    · exact fun hx => Or.inl ((ih x).mpr hx)

theorem searchL_within (f : β → α → α) (bs : List β) (z : α) (n : Nat) :
    ∀ (k lo : Nat) (l : List α), l.Nodup → (∀ x, x ∈ l ↔ Within f bs z k x) →
      Closed f bs l (l.take lo) →
      (searchL f bs n lo l).Nodup ∧ ∀ x, x ∈ searchL f bs n lo l ↔ Within f bs z (k + n) x := by
  induction n with
  | zero => intro k lo l h m _; exact ⟨h, m⟩
  | succ n ih =>
    intro k lo l h m c
    rw [searchL]
    split
    · obtain ⟨h', _, c', m'⟩ := layer_step f bs l lo h c
      have next : ∀ x, x ∈ layerL f lo l.length bs l ↔ Within f bs z (k + 1) x := by
        intro x
        rw [m', Within, m]
        simp only [m]
      rw [show k + (n + 1) = (k + 1) + n by omega]
      exact ih (k + 1) l.length _ h' next c'
    · rename_i done
      rw [List.take_of_length_le (by omega)] at c
      exact ⟨h, fun x => (within_closed f bs z l k m c (n + 1) x).symm⟩

/-- Run long enough, the search ends on a list closed under the buttons; `S` is anything true
of the numbers of the list that the buttons preserve, and bounds its length. -/
theorem searchL_closed (f : β → α → α) (bs : List β) (S : α → Prop) (N : Nat)
    (keep : ∀ v, S v → ∀ b ∈ bs, S (f b v))
    (bound : ∀ l : List α, l.Nodup → (∀ x ∈ l, S x) → l.length ≤ N) (n : Nat) :
    ∀ (lo : Nat) (l : List α), l.Nodup → (∀ x ∈ l, S x) → Closed f bs l (l.take lo) →
      lo ≤ l.length → N < lo + n →
      let r := searchL f bs n lo l
      r.Nodup ∧ (∀ x ∈ r, S x) ∧ l <+: r ∧ Closed f bs r r := by
  induction n with
  | zero =>
    intro lo l h s _ hlo hn
    have := bound l h s
    omega
  | succ n ih =>
    intro lo l h s c hlo hn
    simp only [searchL]
    split
    · obtain ⟨h', p, c', m'⟩ := layer_step f bs l lo h c
      have s' : ∀ x ∈ layerL f lo l.length bs l, S x := by
        intro x hx
        rcases (m' x).mp hx with hx | ⟨b, hb, v, hv, e⟩
        · exact s x hx
        · exact e ▸ keep v (s v hv) b hb
      obtain ⟨a, b, d, e⟩ := ih l.length _ h' s' c' p.length_le (by omega)
      exact ⟨a, b, p.trans d, e⟩
    · rename_i done
      rw [List.take_of_length_le (by omega)] at c
      exact ⟨h, s, List.prefix_refl _, c⟩

omit [DecidableEq α] in
theorem within_iff (f : β → α → α) (bs : List β) (z : α) (k : Nat) :
    ∀ x, Within f bs z k x ↔
      ∃ presses : List β, presses ⊆ bs ∧ presses.length ≤ k ∧
        presses.foldl (fun v b => f b v) z = x := by
  induction k with
  | zero =>
    intro x
    constructor
    · intro h; exact ⟨[], List.nil_subset _, Nat.le_refl _, h.symm⟩
    · rintro ⟨p, _, hl, e⟩
      rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)] at e
      exact e.symm
  | succ k ih =>
    intro x
    rw [Within]
    constructor
    · rintro (h | ⟨b, hb, v, hv, e⟩)
      · obtain ⟨p, s, hl, e⟩ := (ih x).mp h
        exact ⟨p, s, by omega, e⟩
      · obtain ⟨p, s, hl, e'⟩ := (ih v).mp hv
        refine ⟨p ++ [b], ?_, by simp; omega, by simp [e', e]⟩
        intro y hy
        rcases List.mem_append.mp hy with hy | hy
        · exact s hy
        · simp at hy; exact hy ▸ hb
    · rintro ⟨p, s, hl, e⟩
      by_cases h : p.length ≤ k
      · exact Or.inl ((ih x).mpr ⟨p, s, h, e⟩)
      · have ne : p ≠ [] := by intro hp; simp [hp] at h
        have split := List.dropLast_concat_getLast ne
        refine Or.inr ⟨p.getLast ne, s (List.getLast_mem ne),
          p.dropLast.foldl (fun v b => f b v) z, (ih _).mpr ⟨p.dropLast, ?_, ?_, rfl⟩, ?_⟩
        · exact fun y hy => s ((List.dropLast_sublist p).subset hy)
        · simp; omega
        · rw [← e]
          conv => rhs; rw [← split]
          simp

end Search

/-! ### The table of part 1 -/

structure Inv (s : Found) : Prop where
  size : s.seen.data.size = 10000
  small : ∀ w (h : w < s.seen.data.size), s.seen.data[w] ≠ 0 ↔ w ∈ s.list.toList
  large : ∀ w, 10000 ≤ w → (w ∈ s.big ↔ w ∈ s.list.toList)

theorem add_spec {s : Found} (i : Inv s) (w : Nat) :
    Inv (s.add w) ∧ (s.add w).list.toList = addNew s.list.toList w := by
  obtain ⟨seen, big, list⟩ := s
  obtain ⟨size, small, large⟩ := i
  simp only at size small large
  unfold Found.add
  dsimp only
  split
  · rename_i h
    have h' : w < seen.data.size := h
    have get : seen[w] = seen.data[w] := rfl
    split
    · rename_i z
      have fresh : w ∉ list.toList := by
        intro m
        exact (small w h').mpr m (by simpa [get] using z)
      have e : (list.push w).toList = addNew list.toList w := by
        rw [addNew, ite_eq_right fresh, Array.toList_push]
      refine ⟨⟨?_, ?_, ?_⟩, e⟩
      · show (seen.data.set w 1 h').size = 10000
        rw [Array.size_set]; exact size
      · intro x hx
        show (seen.data.set w 1 h')[x]'(by exact hx) ≠ 0 ↔ x ∈ (list.push w).toList
        have hx' : x < seen.data.size := by
          have : x < (seen.data.set w 1 h').size := hx
          simpa using this
        have get' : (seen.data.set w 1 h')[x]'(by simpa using hx')
            = if w = x then 1 else seen.data[x] := Array.getElem_set ..
        show (seen.data.set w 1 h')[x]'(by simpa using hx') ≠ 0 ↔ x ∈ (list.push w).toList
        rw [e, mem_addNew, get']
        split
        · rename_i q; subst q; simp
        · rename_i q
          rw [small x hx']
          constructor
          · exact Or.inl
          · rintro (m | m)
            · exact m
            · exact absurd m.symm q
      · intro x hx
        show x ∈ big ↔ x ∈ (list.push w).toList
        rw [e, mem_addNew, large x hx]
        constructor
        · exact Or.inl
        · rintro (m | m)
          · exact m
          · omega
    · rename_i z
      have old : w ∈ list.toList := (small w h').mp (by simpa [get] using z)
      exact ⟨⟨size, small, large⟩, by rw [addNew, ite_eq_left old]⟩
  · rename_i h
    have h' : 10000 ≤ w := by
      have : ¬w < seen.data.size := h
      omega
    split
    · rename_i z
      have old : w ∈ list.toList := (large w h').mp (Std.HashSet.mem_iff_contains.mpr z)
      exact ⟨⟨size, small, large⟩, by rw [addNew, ite_eq_left old]⟩
    · rename_i z
      have fresh : w ∉ list.toList :=
        fun m => z (Std.HashSet.mem_iff_contains.mp ((large w h').mpr m))
      have e : (list.push w).toList = addNew list.toList w := by
        rw [addNew, ite_eq_right fresh, Array.toList_push]
      refine ⟨⟨size, ?_, ?_⟩, e⟩
      · intro x hx
        show seen.data[x] ≠ 0 ↔ x ∈ (list.push w).toList
        have : x < seen.data.size := hx
        rw [e, mem_addNew, small x hx]
        constructor
        · exact Or.inl
        · rintro (m | m)
          · exact m
          · omega
      · intro x hx
        show x ∈ big.insert w ↔ x ∈ (list.push w).toList
        rw [e, mem_addNew, Std.HashSet.mem_insert, large x hx, beq_iff_eq]
        constructor
        · rintro (m | m)
          · exact Or.inr m.symm
          · exact Or.inl m
        · rintro (m | m)
          · exact Or.inr m
          · exact Or.inl m.symm

theorem slice_cons {α : Type} (l : List α) {i hi : Nat} (h : i < hi) (hh : hi ≤ l.length) :
    slice l i hi = l[i]'(by omega) :: slice l (i + 1) hi := by
  have : i < (l.take hi).length := by simp; omega
  rw [slice, List.drop_eq_getElem_cons this, List.getElem_take]
  rfl

theorem slice_empty {α : Type} (l : List α) {i hi : Nat} (h : hi ≤ i) : slice l i hi = [] := by
  rw [slice, List.drop_eq_nil_of_le]
  simp; omega

theorem sweep_spec (f : Nat → Nat) (hi i : Nat) (s : Found) (inv : Inv s)
    (h : hi ≤ s.list.toList.length) :
    Inv (sweep f hi i s) ∧ (sweep f hi i s).list.toList = sweepL f i hi s.list.toList := by
  induction hn : hi - i generalizing i s with
  | zero =>
    rw [sweep, ite_eq_right (by omega), sweepL, slice_empty _ (by omega)]
    exact ⟨inv, rfl⟩
  | succ n ih =>
    have lt : i < hi := by omega
    have li : i < s.list.size := by simp at h; omega
    rw [sweep, ite_eq_left lt]
    dsimp only
    have get : s.list[i]! = s.list.toList[i]'(by simpa using li) := by
      rw [getElem!_pos s.list i li, Array.getElem_toList]
    obtain ⟨inv', e⟩ := add_spec inv (f s.list[i]!)
    have p : s.list.toList <+: (s.add (f s.list[i]!)).list.toList := e ▸ prefix_addNew _ _
    obtain ⟨a, b⟩ := ih (i + 1) _ inv' (Nat.le_trans h p.length_le) (by omega)
    refine ⟨a, ?_⟩
    rw [b, sweepL, sweepL, slice_prefix p h, slice_cons _ lt h, e, get, List.map_cons,
      List.foldl_cons]

theorem layer_spec (lo hi : Nat) (bs : List Button) : ∀ s : Found, Inv s →
    s.list.toList.Nodup → hi ≤ s.list.toList.length →
    Inv (layer lo hi bs s) ∧ (layer lo hi bs s).list.toList = layerL step lo hi bs s.list.toList := by
  induction bs with
  | nil => intro s i _ _; exact ⟨i, rfl⟩
  | cons b bs ih =>
    intro s i n h
    obtain ⟨i', e⟩ := sweep_spec (step b) hi lo s i h
    obtain ⟨n', p, _⟩ := foldl_addNew ((slice s.list.toList lo hi).map (step b)) _ n
    obtain ⟨a, c⟩ := ih _ i' (e ▸ n') (e ▸ Nat.le_trans h p.length_le)
    exact ⟨a, by rw [layer, c, e, layerL]⟩

theorem search_eq (bs : List Button) (n : Nat) : ∀ (lo : Nat) (s : Found), Inv s →
    s.list.toList.Nodup → (search bs n lo s).list.toList = searchL step bs n lo s.list.toList := by
  induction n with
  | zero => intro lo s _ _; rfl
  | succ n ih =>
    intro lo s i h
    have len : s.list.toList.length = s.list.size := Array.length_toList
    rw [search, searchL, len]
    split
    · obtain ⟨i', e⟩ := layer_spec lo s.list.size bs s i h (by omega)
      have n' := (layerL_spec step lo s.list.size bs _ h (by omega)).1
      rw [ih _ _ i' (e ▸ n'), e]
    · rfl

theorem unseen_data : unseen.data = Array.replicate 10000 0 := rfl

theorem start_spec : Inv Found.start ∧ Found.start.list.toList = [0] := by
  have empty : Inv ⟨unseen, ∅, Array.mkEmpty 1024⟩ := by
    refine ⟨?_, ?_, ?_⟩
    · show unseen.data.size = 10000
      rw [unseen_data, Array.size_replicate]
    · intro w h
      show unseen.data[w]'h ≠ 0 ↔ w ∈ (Array.mkEmpty 1024 : Array Nat).toList
      simp [unseen_data]
    · intro w _
      show w ∈ (∅ : Std.HashSet Nat) ↔ w ∈ (Array.mkEmpty 1024 : Array Nat).toList
      simp
  obtain ⟨a, b⟩ := add_spec empty 0
  exact ⟨a, by rw [Found.start, b]; simp [addNew]⟩

/-! ### The table of part 2 -/

structure Inv4 (seen : ByteArray) (list : Array UInt32) : Prop where
  size : seen.data.size = 10000
  mem : ∀ v : UInt32, (h : v.toNat < seen.data.size) → (seen.data[v.toNat] ≠ 0 ↔ v ∈ list.toList)
  range : ∀ v ∈ list.toList, v.toNat < 10000
  nodup : list.toList.Nodup

theorem length_le_of_nodup (l : List UInt32) (n : l.Nodup) (r : ∀ x ∈ l, x.toNat < 10000) :
    l.length ≤ 10000 := by
  have nd : (l.map UInt32.toNat).Nodup :=
    List.Pairwise.map _ (fun _ _ h => mt UInt32.toNat_inj.mp h) n
  have sub : l.map UInt32.toNat ⊆ List.range 10000 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (r y hy)
  simpa using nd.length_le_of_subset sub

theorem usize_toNat {n : Nat} (h : n ≤ 20000) : n.toUSize.toNat = n := by
  have : 4294967296 ≤ 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> decide
  simp [Nat.toUSize, USize.toNat_ofNat', Nat.mod_eq_of_lt (show n < 2 ^ System.Platform.numBits by omega)]

theorem add4_spec {seen : ByteArray} {list : Array UInt32} (i : Inv4 seen list) {w : UInt32}
    (hw : w.toNat < 10000) (k : ByteArray → Array UInt32 → Found4) :
    ∃ seen' list', add4 seen list w k = k seen' list' ∧ Inv4 seen' list' ∧
      list'.toList = addNew list.toList w := by
  obtain ⟨size, mem, range, nodup⟩ := i
  have wu : w.toUSize.toNat = w.toNat := UInt32.toNat_toUSize w
  have su : seen.usize.toNat = 10000 := by
    show seen.data.size.toUSize.toNat = 10000
    rw [size, usize_toNat (by omega)]
  have inside : w.toUSize < seen.usize := USize.lt_iff_toNat_lt.mpr (by omega)
  have hd : w.toNat < seen.data.size := by omega
  unfold add4
  rw [dite_eq_left inside]
  dsimp only
  have get : ∀ p, seen.uget w.toUSize p = seen.data[w.toNat] := by
    intro p
    show seen.data[w.toUSize.toNat]'p = seen.data[w.toNat]
    simp only [wu]
    rfl
  rw [get]
  split
  · rename_i z
    have fresh : w ∉ list.toList := fun m => (mem w hd).mpr m (beq_iff_eq.mp z)
    have e : (list.push w).toList = addNew list.toList w := by
      rw [addNew, ite_eq_right fresh, Array.toList_push]
    refine ⟨_, _, rfl, ⟨?_, ?_, ?_, ?_⟩, e⟩
    · show (seen.data.uset w.toUSize 1 (by omega)).size = 10000
      simp [Array.uset, size]
    · intro v hv
      have hv' : v.toNat < seen.data.size := by
        have : v.toNat < (seen.data.uset w.toUSize 1 (by omega)).size := hv
        simpa [Array.uset] using this
      have : (seen.data.uset w.toUSize 1 (by omega))[v.toNat]'(by simpa [Array.uset] using hv')
          = if w.toNat = v.toNat then 1 else seen.data[v.toNat] := by
        simp [Array.uset, Array.getElem_set, wu]
      show (seen.data.uset w.toUSize 1 (by omega))[v.toNat]'(by simpa [Array.uset] using hv') ≠ 0 ↔
        v ∈ (list.push w).toList
      rw [this, e, mem_addNew]
      split
      · rename_i q
        have : v = w := (UInt32.toNat_inj.mp q).symm
        simp [this]
      · rename_i q
        rw [mem v hv']
        constructor
        · exact Or.inl
        · rintro (m | m)
          · exact m
          · exact absurd (congrArg UInt32.toNat m).symm q
    · intro v hv
      rw [e, mem_addNew] at hv
      rcases hv with m | rfl
      · exact range v m
      · exact hw
    · rw [e]; exact nodup_addNew nodup w
  · rename_i z
    have old : w ∈ list.toList := (mem w hd).mp (fun e => z (beq_iff_eq.mpr e))
    exact ⟨_, _, rfl, ⟨size, mem, range, nodup⟩, by rw [addNew, ite_eq_left old]⟩

theorem sweep4_spec (f : UInt32 → UInt32) (keep : ∀ v : UInt32, v.toNat < 10000 → (f v).toNat < 10000)
    (n : Nat) : ∀ (i : USize) (seen : ByteArray) (list : Array UInt32), Inv4 seen list →
      i.toNat + n ≤ list.toList.length →
      Inv4 (sweep4 f n i seen list).seen (sweep4 f n i seen list).list ∧
        (sweep4 f n i seen list).list.toList = sweepL f i.toNat (i.toNat + n) list.toList := by
  induction n with
  | zero =>
    intro i seen list inv _
    rw [sweepL, slice_empty _ (by omega)]
    exact ⟨inv, rfl⟩
  | succ n ih =>
    intro i seen list inv h
    have le := length_le_of_nodup _ inv.nodup inv.range
    have len : list.toList.length = list.size := Array.length_toList
    have lu : list.usize.toNat = list.size := by
      show list.size.toUSize.toNat = list.size
      exact usize_toNat (by omega)
    have inside : i < list.usize := USize.lt_iff_toNat_lt.mpr (by omega)
    have li : i.toNat < list.size := by omega
    rw [sweep4, dite_eq_left inside]
    dsimp only
    have get : ∀ p, list.uget i p = list.toList[i.toNat]'(by omega) := by
      intro p
      rw [Array.getElem_toList]; rfl
    rw [get]
    have hv : (list.toList[i.toNat]'(by omega)).toNat < 10000 :=
      inv.range _ (List.getElem_mem _)
    obtain ⟨seen', list', e, inv', el⟩ := add4_spec inv (keep _ hv) (sweep4 f n (i + 1))
    rw [e]
    have i1 : (i + 1).toNat = i.toNat + 1 := by
      have big : 4294967296 ≤ 2 ^ System.Platform.numBits := by
        rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> decide
      rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt (by omega)]
    have p : list.toList <+: list'.toList := el ▸ prefix_addNew _ _
    have := p.length_le
    obtain ⟨a, b⟩ := ih (i + 1) seen' list' inv' (by omega)
    refine ⟨a, ?_⟩
    rw [b, i1, show i.toNat + 1 + n = i.toNat + (n + 1) by omega, sweepL, sweepL,
      slice_prefix p h, slice_cons list.toList (i := i.toNat) (by omega) h, el, List.map_cons,
      List.foldl_cons]

theorem fast_keep {b : Button} (hb : Valid b) (v : UInt32) (hv : v.toNat < 10000) :
    (fast b v).toNat < 10000 := by
  rw [fast_toNat hb hv]; exact limited_lt hv

theorem layer4_cons (n : Nat) (lo : USize) (b : Button) (bs : List Button) (s : Found4) :
    layer4 n lo (b :: bs) s = layer4 n lo bs (sweep4 (fast b) n lo s.seen s.list) := by
  cases b <;> rfl

theorem layer4_spec (n : Nat) (lo : USize) (bs : List Button) (valid : ∀ b ∈ bs, Valid b) :
    ∀ s : Found4, Inv4 s.seen s.list → lo.toNat + n ≤ s.list.toList.length →
      Inv4 (layer4 n lo bs s).seen (layer4 n lo bs s).list ∧
        (layer4 n lo bs s).list.toList = layerL fast lo.toNat (lo.toNat + n) bs s.list.toList := by
  induction bs with
  | nil => intro s i _; exact ⟨i, rfl⟩
  | cons b bs ih =>
    intro s i h
    obtain ⟨i', e⟩ := sweep4_spec (fast b) (fast_keep (valid b (by simp))) n lo s.seen s.list i h
    have p := (foldl_addNew ((slice s.list.toList lo.toNat (lo.toNat + n)).map (fast b)) _
      i.nodup).2.1
    have := p.length_le
    rw [layer4_cons, layerL]
    obtain ⟨a, c⟩ := ih (fun x hx => valid x (by simp [hx])) _ i' (by rw [e, sweepL]; omega)
    exact ⟨a, by rw [c, e]⟩

theorem search4_eq (bs : List Button) (valid : ∀ b ∈ bs, Valid b) (n : Nat) :
    ∀ (lo : Nat) (s : Found4), Inv4 s.seen s.list →
      (search4 bs n lo s).list.toList = searchL fast bs n lo s.list.toList := by
  induction n with
  | zero => intro lo s _; rfl
  | succ n ih =>
    intro lo s i
    have len : s.list.toList.length = s.list.size := Array.length_toList
    have le := length_le_of_nodup _ i.nodup i.range
    rw [search4, searchL, len]
    split
    · rename_i h
      have lu : lo.toUSize.toNat = lo := usize_toNat (by omega)
      obtain ⟨i', e⟩ := layer4_spec (s.list.size - lo) lo.toUSize bs valid s i (by omega)
      rw [lu, show lo + (s.list.size - lo) = s.list.size by omega] at e
      rw [ih _ _ i', e]
    · rfl

theorem data_set! (bs : ByteArray) (i : Nat) (v : UInt8) :
    (bs.set! i v).data = bs.data.setIfInBounds i v := by
  cases bs; simp [ByteArray.set!]

theorem one_hot (n : Nat) (d : Array UInt8) (e : d = (Array.replicate n 0).setIfInBounds 0 1) :
    d.size = n ∧ ∀ i (h : i < d.size), d[i] ≠ 0 ↔ i = 0 := by
  subst e
  refine ⟨by rw [Array.size_setIfInBounds, Array.size_replicate], fun i h => ?_⟩
  have h' : i < (Array.replicate n (0 : UInt8)).size := by simpa using h
  rw [Array.getElem_setIfInBounds h']
  split
  · rename_i q; subst q; simp
  · rename_i q
    rw [Array.getElem_replicate]
    simp [Ne.symm q]

theorem start4_spec :
    Inv4 Found4.start.seen Found4.start.list ∧ Found4.start.list.toList = [0] := by
  have table : Found4.start.seen.data = (Array.replicate 10000 0).setIfInBounds 0 1 := by
    simp only [Found4.start]
    rw [data_set!, unseen_data]
  have list : Found4.start.list.toList = [0] := by simp [Found4.start]
  obtain ⟨size, get⟩ := one_hot 10000 _ table
  refine ⟨⟨size, fun v h => ?_, ?_, ?_⟩, list⟩
  · rw [get, list, List.mem_singleton, ← UInt32.toNat_inj]
    rfl
  · rw [list]; intro v hv; rw [List.mem_singleton] at hv; subst hv; decide
  · rw [list]; simp

/-! ### Reading the input -/

def byte (c : Char) : UInt8 := c.toNat.toUInt8

theorem data_utf8Encode (l : List Char) :
    l.utf8Encode.data.toList = l.flatMap String.utf8EncodeChar := by
  induction l with
  | nil => simp [List.utf8Encode_nil]
  | cons c l ih => rw [List.utf8Encode_cons, List.utf8Encode_singleton]; simp [ih]

theorem input_bytes (input : String) :
    input.toUTF8.data.toList = input.toList.flatMap String.utf8EncodeChar := by
  rw [← data_utf8Encode, ← String.toByteArray_ofList, String.ofList_toList]; rfl

theorem bytes_ascii (l : List Char) (h : ∀ c ∈ l, c.toNat < 128) :
    l.flatMap String.utf8EncodeChar = l.map byte := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    have hc : c.toNat < 128 := h c (by simp)
    have one : String.utf8EncodeChar c = [byte c] := by
      have size : c.utf8Size = 1 := Char.utf8Size_eq_one_iff.mpr
        (UInt32.le_iff_toNat_le.mpr (show c.toNat ≤ 127 by omega))
      have e : c.val.toUInt8 = byte c := (UInt8.ofNat_uInt32ToNat c.val).symm
      rw [String.utf8EncodeChar_eq_singleton size, e]
    rw [List.flatMap_cons, ih (fun x hx => h x (by simp [hx])), one]
    rfl

theorem get_of_drop {bs : ByteArray} {i : Nat} {l : List UInt8} (h : bs.data.toList.drop i = l)
    {k : Nat} (hk : k < l.length) : bs[i + k]? = some l[k] ∧ bs[i + k]! = l[k] := by
  subst h
  have hk' : i + k < bs.size := by
    have : bs.data.size = bs.size := rfl
    simp at hk; omega
  have e : bs[i + k]'hk' = (bs.data.toList.drop i)[k] := by
    rw [List.getElem_drop]
    simp [ByteArray.getElem_eq_getElem_data]
  exact ⟨by rw [getElem?_pos bs (i + k) hk', e], by rw [getElem!_pos bs (i + k) hk', e]⟩

theorem drop_add {bs : ByteArray} {i : Nat} {p l : List UInt8}
    (h : bs.data.toList.drop i = p ++ l) : bs.data.toList.drop (i + p.length) = l := by
  rw [← List.drop_drop, h, List.drop_left]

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

theorem readNat_spec (bs : ByteArray) (ds : List Char) (digits : ∀ d ∈ ds, d.isDigit)
    (rest : List UInt8) : ∀ i acc, bs.data.toList.drop i = ds.map byte ++ 93 :: rest →
      readNat bs i acc = (Nat.ofDigitChars 10 ds acc, i + ds.length) := by
  induction ds with
  | nil =>
    intro i acc h
    have g := get_of_drop h (k := 0) (by simp)
    simp at g
    obtain ⟨hi, e⟩ := getElem?_eq_some_iff.mp g.1
    rw [readNat, dite_eq_left hi, e, ite_eq_right (by decide)]
    rfl
  | cons d ds ih =>
    intro i acc h
    have g := get_of_drop h (k := 0) (by simp)
    simp at g
    obtain ⟨hi, e⟩ := getElem?_eq_some_iff.mp g.1
    obtain ⟨lt, val, _⟩ := digit_byte (digits d (by simp))
    have next : bs.data.toList.drop (i + 1) = ds.map byte ++ 93 :: rest :=
      drop_add (p := [byte d]) (by simpa using h)
    rw [readNat, dite_eq_left hi, e, ite_eq_left lt, ih (fun x hx => digits x (by simp [hx])) _ _ next,
      val, Nat.ofDigitChars_cons, Nat.mul_comm 10, List.length_cons]
    simp only [show '0'.toNat = 48 from rfl, Prod.mk.injEq, true_and]
    omega

theorem toList_toString (n : Nat) : (toString n).toList = Nat.toDigits 10 n := by
  rw [Nat.toString_eq_repr, Nat.toList_repr]

theorem digits_isDigit (n : Nat) : ∀ d ∈ Nat.toDigits 10 n, d.isDigit :=
  fun _ h => Nat.isDigit_of_mem_toDigits (by omega) (by omega) h

theorem label_append (a : Nat) : (label (.append a)).toList = '[' :: Nat.toDigits 10 a ++ [']'] := by
  simp [label, toString, Nat.toList_repr]

theorem label_mul (k : Nat) :
    (label (.mul k)).toList = '[' :: '*' :: Nat.toDigits 10 k ++ [']'] := by
  simp [label, toString, Nat.toList_repr]

theorem label_div (k : Nat) :
    (label (.div k)).toList = '[' :: '/' :: Nat.toDigits 10 k ++ [']'] := by
  simp [label, toString, Nat.toList_repr]

theorem label_replace (a b : Nat) :
    (label (.replace a b)).toList
      = '[' :: Nat.toDigits 10 a ++ '-' :: '>' :: Nat.toDigits 10 b ++ [']'] := by
  simp [label, toString, Nat.toList_repr]

theorem label_ascii (b : Button) : ∀ c ∈ (label b).toList, c.toNat < 128 := by
  have d : ∀ n, ∀ c ∈ Nat.toDigits 10 n, c.toNat < 128 :=
    fun n c h => (digit_byte (digits_isDigit n c h)).2.2
  intro c hc
  cases b with
  | append a =>
    rw [label_append] at hc
    simp at hc
    rcases hc with rfl | h | rfl
    · decide
    · exact d _ _ h
    · decide
  | mul k =>
    rw [label_mul] at hc
    simp at hc
    rcases hc with rfl | rfl | h | rfl
    · decide
    · decide
    · exact d _ _ h
    · decide
  | div k =>
    rw [label_div] at hc
    simp at hc
    rcases hc with rfl | rfl | h | rfl
    · decide
    · decide
    · exact d _ _ h
    · decide
  | replace a b =>
    rw [label_replace] at hc
    simp at hc
    rcases hc with rfl | h | rfl | rfl | h | rfl
    · decide
    · exact d _ _ h
    · decide
    · decide
    · exact d _ _ h
    · decide
  | oct => revert c; simp [label]
  | bksp => revert c; simp [label]

/-- The bytes of a label. -/
def code (b : Button) : List UInt8 := (label b).toList.map byte

theorem digit_code {a : Nat} (h : a < 10) :
    byte (Nat.digitChar a) - 48 < 10 ∧ (byte (Nat.digitChar a) - 48).toNat = a ∧
      byte (Nat.digitChar a) ≠ 42 ∧ byte (Nat.digitChar a) ≠ 47 ∧
      byte (Nat.digitChar a) ≠ 111 ∧ byte (Nat.digitChar a) ≠ 98 := by
  have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 := by
    omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem readButton_spec (bs : ByteArray) (b : Button) (valid : Valid b) (i : Nat)
    (rest : List UInt8) (h : bs.data.toList.drop i = code b ++ rest) :
    readButton bs i = (b, i + (code b).length) ∧ bs[i]? = some 91 := by
  have at_ : ∀ k (hk : k < (code b).length), bs[i + k]? = some (code b)[k] ∧
      bs[i + k]! = (code b)[k] := by
    intro k hk
    have g := get_of_drop h (k := k) (by simp; omega)
    rwa [List.getElem_append_left hk] at g
  cases b with
  | append a =>
    have ha : a < 10 := valid
    have c : code (.append a) = [91, byte (Nat.digitChar a), 93] := by
      rw [code, label_append, Nat.toDigits_of_lt_base ha]; rfl
    obtain ⟨_, val, n1, n2, n3, n4⟩ := digit_code ha
    have g0 := (at_ 0 (by simp [c])).1
    have g1 := (at_ 1 (by simp [c])).2
    have g2 := (at_ 2 (by simp [c])).2
    simp only [c, List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero] at g0 g1 g2
    refine ⟨?_, g0⟩
    simp only [readButton, digitAt, g1, g2, beq_iff_eq, n1, n2, n3, n4, ite_false, val, c]
    simp
  | replace a d =>
    have ha : a < 10 := valid.1
    have hd : d < 10 := valid.2
    have c : code (.replace a d)
        = [91, byte (Nat.digitChar a), 45, 62, byte (Nat.digitChar d), 93] := by
      rw [code, label_replace, Nat.toDigits_of_lt_base ha, Nat.toDigits_of_lt_base hd]; rfl
    obtain ⟨_, val, n1, n2, n3, n4⟩ := digit_code ha
    obtain ⟨_, vd, _⟩ := digit_code hd
    have g0 := (at_ 0 (by simp [c])).1
    have g1 := (at_ 1 (by simp [c])).2
    have g2 := (at_ 2 (by simp [c])).2
    have g4 := (at_ 4 (by simp [c])).2
    simp only [c, List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero] at g0 g1 g2 g4
    refine ⟨?_, g0⟩
    simp only [readButton, digitAt, g1, g2, g4, beq_iff_eq, n1, n2, n3, n4, ite_false, ite_true,
      val, vd, c]
    simp
  | mul k =>
    have c : code (.mul k) = 91 :: 42 :: ((Nat.toDigits 10 k).map byte ++ [93]) := by
      rw [code, label_mul]; simp [byte]
    have g0 := (at_ 0 (by simp [c])).1
    have g1 := (at_ 1 (by simp [c])).2
    simp only [c, List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero] at g0 g1
    refine ⟨?_, g0⟩
    have d : bs.data.toList.drop (i + 2) = (Nat.toDigits 10 k).map byte ++ 93 :: rest :=
      drop_add (p := [91, 42]) (by simpa [c] using h)
    have r := readNat_spec bs _ (digits_isDigit k) rest _ 0 d
    rw [Nat.ofDigitChars_ten_toDigits] at r
    simp only [readButton, g1, beq_self_eq_true, ite_true, r, c]
    simp; omega
  | div k =>
    have c : code (.div k) = 91 :: 47 :: ((Nat.toDigits 10 k).map byte ++ [93]) := by
      rw [code, label_div]; simp [byte]
    have g0 := (at_ 0 (by simp [c])).1
    have g1 := (at_ 1 (by simp [c])).2
    simp only [c, List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero] at g0 g1
    refine ⟨?_, g0⟩
    have d : bs.data.toList.drop (i + 2) = (Nat.toDigits 10 k).map byte ++ 93 :: rest :=
      drop_add (p := [91, 47]) (by simpa [c] using h)
    have r := readNat_spec bs _ (digits_isDigit k) rest _ 0 d
    rw [Nat.ofDigitChars_ten_toDigits] at r
    simp only [readButton, g1, show ((47 : UInt8) == 42) = false from rfl, Bool.false_eq_true,
      ite_false, beq_self_eq_true, ite_true, r, c]
    simp; omega
  | oct =>
    have c : code .oct = [91, 111, 99, 116, 93] := by decide
    have g0 := (at_ 0 (by simp [c])).1
    have g1 := (at_ 1 (by simp [c])).2
    simp only [c, List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero] at g0 g1
    refine ⟨?_, g0⟩
    simp only [readButton, g1, c]
    rfl
  | bksp =>
    have c : code .bksp = [91, 98, 107, 115, 112, 93] := by decide
    have g0 := (at_ 0 (by simp [c])).1
    have g1 := (at_ 1 (by simp [c])).2
    simp only [c, List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero] at g0 g1
    refine ⟨?_, g0⟩
    simp only [readButton, g1, c]
    rfl

/-- The bytes of the labels, separated by spaces. -/
def codes : List Button → List UInt8
  | [] => []
  | b :: bs => code b ++ (if bs = [] then [] else 32 :: codes bs)

theorem readButtons_spec (bs : ByteArray) (l : List Button) (valid : ∀ b ∈ l, Valid b) :
    ∀ (fuel i : Nat) (out : List Button), l.length ≤ fuel →
      (∃ t, (t = [] ∨ t = [10]) ∧ bs.data.toList.drop i = codes l ++ t) →
      readButtons bs fuel i out = out.reverse ++ l := by
  induction l with
  | nil =>
    intro fuel i out _ ⟨t, ht, h⟩
    cases fuel with
    | zero => simp [readButtons]
    | succ fuel =>
      have no : bs[i]? ≠ some 91 := by
        rcases ht with rfl | rfl
        · have : bs.data.size ≤ i := by simpa [codes] using h
          rw [getElem?_neg bs i (by show ¬i < bs.data.size; omega)]
          simp
        · have g := (get_of_drop h (k := 0) (by simp [codes])).1
          simp [codes] at g
          rw [g]; decide
      rw [readButtons, ite_eq_right no, List.append_nil]
  | cons b l ih =>
    intro fuel i out hf ⟨t, ht, h⟩
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      rw [codes, List.append_assoc] at h
      obtain ⟨r, g⟩ := readButton_spec bs b (valid b (by simp)) i _ h
      rw [readButtons, ite_eq_left g, r]
      dsimp only
      have after := drop_add h
      have next : ∃ t, (t = [] ∨ t = [10]) ∧
          bs.data.toList.drop (i + (code b).length + 1) = codes l ++ t := by
        rw [← List.drop_drop, after]
        by_cases e : l = []
        · refine ⟨[], Or.inl rfl, ?_⟩
          rcases ht with rfl | rfl <;> simp [e, codes]
        · exact ⟨t, ht, by simp [e]⟩
      rw [ih (fun x hx => valid x (by simp [hx])) _ _ _ (by simpa using hf) next]
      simp

theorem toList_join (l : List Button) :
    (" ".intercalate (l.map label)).toList.map byte = codes l ∧
      ∀ c ∈ (" ".intercalate (l.map label)).toList, c.toNat < 128 := by
  induction l with
  | nil => simp [codes]
  | cons b l ih =>
    cases l with
    | nil =>
      simp only [List.map_cons, List.map_nil, String.intercalate_singleton]
      exact ⟨by simp [codes, code], label_ascii b⟩
    | cons b' l =>
      rw [List.map_cons, List.map_cons, String.intercalate_cons_cons]
      rw [List.map_cons] at ih
      constructor
      · rw [String.toList_append, String.toList_append, List.map_append, List.map_append, ih.1]
        show _ = code b ++ (if b' :: l = [] then [] else 32 :: codes (b' :: l))
        rw [ite_eq_right (List.cons_ne_nil _ _), List.append_assoc]
        rfl
      · intro c hc
        rw [String.toList_append, String.toList_append, List.mem_append, List.mem_append] at hc
        rcases hc with (hc | hc) | hc
        · exact label_ascii b c hc
        · simp at hc; subst hc; decide
        · exact ih.2 c hc

theorem length_le_codes (l : List Button) (valid : ∀ b ∈ l, Valid b) :
    l.length ≤ (codes l).length := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have : 0 < (code b).length := by
      have : (label b).toList ≠ [] := by
        cases b <;> simp [label_append, label_mul, label_div, label_replace] <;> simp [label]
      simpa [code, List.length_pos_iff] using this
    have := ih (fun x hx => valid x (by simp [hx]))
    rw [codes]
    split
    · rename_i e; simp [e]; omega
    · simp; omega

theorem parse_eq (input : String) (l : List Button) (valid : ∀ b ∈ l, Valid b)
    (h : input = " ".intercalate (l.map label) ∨ input = " ".intercalate (l.map label) ++ "\n") :
    parse input = l := by
  obtain ⟨j, asc⟩ := toList_join l
  have bytes : ∃ t, (t = [] ∨ t = [10]) ∧ input.toUTF8.data.toList = codes l ++ t := by
    rcases h with h | h
    · refine ⟨[], Or.inl rfl, ?_⟩
      rw [input_bytes, h, bytes_ascii _ asc, j, List.append_nil]
    · refine ⟨[10], Or.inr rfl, ?_⟩
      have asc' : ∀ c ∈ input.toList, c.toNat < 128 := by
        intro c hc
        rw [h, String.toList_append, List.mem_append] at hc
        rcases hc with hc | hc
        · exact asc c hc
        · simp at hc; subst hc; decide
      rw [input_bytes, bytes_ascii _ asc', h, String.toList_append, List.map_append, j]
      rfl
  obtain ⟨t, ht, e⟩ := bytes
  have fuel : l.length ≤ input.toUTF8.size := by
    have : input.toUTF8.size = input.toUTF8.data.toList.length := by
      rw [Array.length_toList]; rfl
    have := length_le_codes l valid
    rw [e, List.length_append] at *
    omega
  rw [parse]
  rw [readButtons_spec input.toUTF8 l valid _ 0 [] fuel ⟨t, ht, by rw [List.drop_zero, e]⟩]
  rfl

/-! ### The theorems -/

theorem foldl_add_nat (l : List Nat) : l.foldl (· + ·) 0 = l.sum :=
  (List.sum_eq_foldl_nat).symm

/-- The unfolded form of `Spec.part1_correct`: the fields of `Part1Spec`. The buttons of the
spec are any type `B` that `to` translates, keeping labels and presses. -/
theorem part1_ok {B : Type} (lbl : B → String) (prs : Nat → B → Nat) (to : B → Button)
    (hl : ∀ b, lbl b = label (to b)) (hv : ∀ b, Valid (to b))
    (hp : ∀ v b, prs v b = press v (to b)) (input : String) (buttons : List B)
    (h : input = " ".intercalate (buttons.map lbl) ∨
      input = " ".intercalate (buttons.map lbl) ++ "\n") :
    ∃ reached : List Nat,
      (∀ v, v ∈ reached ↔
        ∃ presses : List B, presses ⊆ buttons ∧ presses.length ≤ 3 ∧ presses.foldl prs 0 = v) ∧
      reached.Nodup ∧ part1 input = reached.sum := by
  have valid : ∀ b ∈ buttons.map to, Valid b := by
    intro b hb
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hb
    exact hv x
  have labels : buttons.map lbl = (buttons.map to).map label := by
    rw [List.map_map]; exact List.map_congr_left (fun b _ => hl b)
  have parsed : parse input = buttons.map to := parse_eq input _ valid (labels ▸ h)
  obtain ⟨inv, first⟩ := start_spec
  have run := search_eq (buttons.map to) 3 0 _ inv (by rw [first]; simp)
  rw [first] at run
  obtain ⟨nodup, mem⟩ := searchL_within step (buttons.map to) 0 3 0 0 [0] (by simp)
    (fun x => by simp [Within]) (fun v hv => by simp at hv)
  refine ⟨searchL step (buttons.map to) 3 0 [0], fun v => ?_, nodup, ?_⟩
  · have same : ∀ presses : List B, ∀ z,
        (presses.map to).foldl (fun v b => step b v) z = presses.foldl prs z := by
      intro presses
      induction presses with
      | nil => intro z; rfl
      | cons b presses ih =>
        intro z
        have one : step (to b) z = prs z b := by rw [hp, press_eq (hv b)]
        rw [List.map_cons, List.foldl_cons, List.foldl_cons, one, ih]
    rw [mem, within_iff]
    constructor
    · rintro ⟨p, s, len, e⟩
      obtain ⟨q, sq, rfl⟩ : ∃ q : List B, q ⊆ buttons ∧ q.map to = p := by
        clear len e
        induction p with
        | nil => exact ⟨[], List.nil_subset _, rfl⟩
        | cons x p ih =>
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (s (List.mem_cons_self ..))
          obtain ⟨q, sq, e⟩ := ih (fun z hz => s (List.mem_cons_of_mem _ hz))
          exact ⟨y :: q, List.cons_subset.mpr ⟨hy, sq⟩, by rw [List.map_cons, e]⟩
      exact ⟨q, sq, by simpa using len, by rw [← same]; exact e⟩
    · rintro ⟨p, s, len, e⟩
      refine ⟨p.map to, ?_, by simpa using len, by rw [same]; exact e⟩
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact List.mem_map_of_mem (s hy)
  · rw [part1, parsed, ← Array.foldl_toList, run, foldl_add_nat]

/-- The unfolded form of `Spec.part2_correct`. `R` is the spec's `Reachable`, given by its two
rules and the induction principle that goes with them. -/
theorem part2_ok {B : Type} (lbl : B → String) (prs : Nat → B → Nat) (to : B → Button)
    (hl : ∀ b, lbl b = label (to b)) (hv : ∀ b, Valid (to b))
    (hp : ∀ v b, prs v b = press v (to b)) (input : String) (buttons : List B)
    (h : input = " ".intercalate (buttons.map lbl) ∨
      input = " ".intercalate (buttons.map lbl) ++ "\n")
    (R : Nat → Prop) (start : R 0)
    (next : ∀ v b, R v → b ∈ buttons → prs v b ≤ 9999 → R (prs v b))
    (least : ∀ P : Nat → Prop, P 0 → (∀ v b, P v → b ∈ buttons → prs v b ≤ 9999 → P (prs v b)) →
      ∀ v, R v → P v) :
    ∃ reached : List Nat,
      (∀ v, v ∈ reached ↔ R v) ∧ reached.Nodup ∧ part2 input = reached.sum := by
  have valid : ∀ b ∈ buttons.map to, Valid b := by
    intro b hb
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hb
    exact hv x
  have labels : buttons.map lbl = (buttons.map to).map label := by
    rw [List.map_map]; exact List.map_congr_left (fun b _ => hl b)
  have parsed : parse input = buttons.map to := parse_eq input _ valid (labels ▸ h)
  have same : ∀ v b, step (to b) v = prs v b := fun v b => by rw [hp, press_eq (hv b)]
  obtain ⟨inv, first⟩ := start4_spec
  have run := search4_eq (buttons.map to) valid 10001 0 _ inv
  rw [first] at run
  have keep : ∀ v : UInt32, (v.toNat < 10000 ∧ R v.toNat) → ∀ b ∈ buttons.map to,
      (fast b v).toNat < 10000 ∧ R (fast b v).toNat := by
    intro v ⟨lt, r⟩ b hb
    refine ⟨fast_keep (valid b hb) v lt, ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
    rw [fast_toNat (hv x) lt, limited]
    split
    · rename_i small
      rw [same] at small ⊢
      exact next _ _ r hx (by omega)
    · exact r
  obtain ⟨nodup, sound, pre, closed⟩ := searchL_closed fast (buttons.map to)
    (fun v => v.toNat < 10000 ∧ R v.toNat) 10000 keep
    (fun l n s => length_le_of_nodup l n (fun x hx => (s x hx).1)) 10001 0 [0] (by simp)
    (fun x hx => by simp at hx; subst hx; exact ⟨by decide, start⟩)
    (fun v hv => by simp at hv) (by simp) (by omega)
  refine ⟨(searchL fast (buttons.map to) 10001 0 [0]).map UInt32.toNat, fun v => ?_,
    List.Pairwise.map _ (fun _ _ h => mt UInt32.toNat_inj.mp h) nodup, ?_⟩
  · constructor
    · intro hm
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
      exact (sound x hx).2
    · intro r
      refine least (fun v => v ∈ (searchL fast (buttons.map to) 10001 0 [0]).map UInt32.toNat)
        ?_ ?_ v r
      · exact List.mem_map.mpr ⟨0, pre.subset (by simp), rfl⟩
      · intro w b hw hb small
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
        refine List.mem_map.mpr ⟨fast (to b) x, closed x hx _ (List.mem_map_of_mem hb), ?_⟩
        rw [fast_toNat (hv b) (sound x hx).1, limited, same, ite_eq_left (by omega)]
  · rw [part2, parsed, ← Array.foldl_toList, run, ← foldl_add_nat, List.foldl_map]

set_option hygiene false in
/-- Closes the goal of `Spec.part1_correct` from `part1_ok`: with `from_proofs2`, all the glue
between the two files, kept here so that `Spec.lean` has nothing to show but statements.
`translate%` turns a button of the spec into the same button of the solution. -/
macro "from_proofs1" : tactic =>
  `(tactic| (
    obtain ⟨hp⟩ := h
    obtain ⟨reached, mem, nodup, result⟩ := Aoc.Y2026.Day05.Proofs.part1_ok Button.label press
      (fun
        | Button.append a => Aoc.Y2026.Day05.Button.append a.val
        | Button.mul k => Aoc.Y2026.Day05.Button.mul k
        | Button.div k => Aoc.Y2026.Day05.Button.div k
        | Button.replace a b => Aoc.Y2026.Day05.Button.replace a.val b.val
        | Button.oct => Aoc.Y2026.Day05.Button.oct
        | Button.bksp => Aoc.Y2026.Day05.Button.bksp)
      (fun b => by cases b <;> rfl)
      (fun b => by cases b <;> simp [Aoc.Y2026.Day05.Proofs.Valid])
      (fun v b => by cases b <;> rfl) input buttons hp
    exact ⟨reached, ⟨mem, nodup, result⟩⟩))

set_option hygiene false in
/-- Closes the goal of `Spec.part2_correct` from `part2_ok`. -/
macro "from_proofs2" : tactic =>
  `(tactic| (
    obtain ⟨hp⟩ := h
    obtain ⟨reached, mem, nodup, result⟩ := Aoc.Y2026.Day05.Proofs.part2_ok Button.label press
      (fun
        | Button.append a => Aoc.Y2026.Day05.Button.append a.val
        | Button.mul k => Aoc.Y2026.Day05.Button.mul k
        | Button.div k => Aoc.Y2026.Day05.Button.div k
        | Button.replace a b => Aoc.Y2026.Day05.Button.replace a.val b.val
        | Button.oct => Aoc.Y2026.Day05.Button.oct
        | Button.bksp => Aoc.Y2026.Day05.Button.bksp)
      (fun b => by cases b <;> rfl)
      (fun b => by cases b <;> simp [Aoc.Y2026.Day05.Proofs.Valid])
      (fun v b => by cases b <;> rfl) input buttons hp
      (Reachable buttons) Reachable.start (fun _ _ r m s => Reachable.step r m s)
      (fun P zero more v r => by
        induction r with
        | start => exact zero
        | step _ m s ih => exact more _ _ ih m s)
    exact ⟨reached, ⟨mem, nodup, result⟩⟩))

end Aoc.Y2026.Day05.Proofs

import Aoc.Y2026.Day02.Solution

/-! The proofs behind `Spec.lean`. Nothing to read here unless you are curious: the
statements worth reading are in that file; the two last theorems below are their unfolded
form.

Both parts go through a simpler model of the robot, by colour (`dist`, `travel`,
`TrickByColour`): the waypoint it stands on only matters through its colour.

Part 1: the loop folds over the bytes, which are the program's letters. It keeps the distance
so far, `dst`, and the colour it stands on, which is always `dst % 6`; each step adds `dist`.

Part 2: count steps *back* in the cycle (from colour `a`, colour `d` is `back a d` steps back,
and moving to it costs `6 - back a d`), so that a program travels `6 · letters - backs`.
Going back from `a` to `c` and then to `d` is at least going back from `a` to `d`, so the
backs of any rearrangement add up to at least the furthest back from the start: no
rearrangement travels more than `6 · letters - furthest back`. The Elves' trick reaches it: it
always takes the colour least far back, so the backs seen from the start only grow, and the
total is exactly that. It is also the formula of the loop. -/

namespace Aoc.Y2026.Day02.Proofs
open Aoc.Y2026.Day02

/-! ### The definitions of `Spec.lean`, again

`Spec.lean` imports this file, so they can't come from there. `from_proofs`, at the bottom,
turns the theorems about these into theorems about those of `Spec.lean`: it would fail to
build if the two disagreed. -/

/-- The colours of the waypoints, which repeat forever: `roygbvroygbv…`. -/
def colors : List Char := ['r', 'o', 'y', 'g', 'b', 'v']

/-- The colour of waypoint `k`. The robot starts at waypoint `0`, which is red. -/
def waypoint (k : Nat) : Char := colors[k % 6]!

/-- The very next waypoint of colour `c` after waypoint `cur`: the first of colour `c` among the
six waypoints that follow it (the colours repeat every six waypoints, so one of them is). -/
def move (cur : Nat) (c : Char) : Nat :=
  ((List.range' (cur + 1) 6).find? (waypoint · == c)).getD 0

/-- The distance the robot travels following `prog` from waypoint `cur`: each instruction takes
it to the very next waypoint of that colour. -/
def distance (cur : Nat) : List Char → Nat
  | [] => 0
  | c :: rest =>
    let nxt := move cur c
    (nxt - cur) + distance nxt rest

/-! ### The model by colour -/

/-- Standing on a waypoint of colour `a`, how far ahead the next waypoint of colour `c` is:
the gap between them in `colors` if `c` comes later, else around the end and back. -/
def dist (a c : Char) : Nat :=
  let i := colors.idxOf a
  let j := colors.idxOf c
  if i < j then j - i else j + 6 - i

/-- How far the robot travels following `prog`, starting on a waypoint of colour `a`. -/
def travel (a : Char) : List Char → Nat
  | [] => 0
  | c :: rest => dist a c + travel c rest

/-- `prog`, starting on colour `a`, follows the Elves' trick: each instruction moves the robot at
least as far as any of the instructions still to come would have. -/
def TrickByColour (a : Char) : List Char → Prop
  | [] => True
  | c :: rest => (∀ d ∈ rest, dist a d ≤ dist a c) ∧ TrickByColour c rest

/-! ### Colours -/

/-- The byte of an ASCII char. -/
def byte (c : Char) : UInt8 := c.toNat.toUInt8
def idx (c : Char) : Nat := colorIdx (byte c)

theorem mem_colors {c : Char} :
    c ∈ colors ↔ c = 'r' ∨ c = 'o' ∨ c = 'y' ∨ c = 'g' ∨ c = 'b' ∨ c = 'v' := by
  simp [colors]

theorem idx_lt {c : Char} (h : c ∈ colors) : idx c < 6 := by
  rcases mem_colors.1 h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem encode_color {c : Char} (h : c ∈ colors) : String.utf8EncodeChar c = [byte c] := by
  rcases mem_colors.1 h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem data_utf8Encode (l : List Char) : l.utf8Encode.data.toList = l.flatMap String.utf8EncodeChar := by
  induction l with
  | nil => simp [List.utf8Encode_nil]
  | cons c l ih => rw [List.utf8Encode_cons, List.utf8Encode_singleton]; simp [ih]

/-- `dist` is the formula of the loop. -/
theorem dist_eq {a c : Char} (ha : a ∈ colors) (hc : c ∈ colors) : dist a c = cost (idx a) (idx c) := by
  rcases mem_colors.1 ha with rfl|rfl|rfl|rfl|rfl|rfl <;>
  rcases mem_colors.1 hc with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

/-! ### The loop of part 1 is `travel` -/

/-- One step of the loop of part 1, on the byte list. -/
def f1 (d : Nat) (b : UInt8) : Nat := if colorIdx b < 6 then d + cost (d % 6) (colorIdx b) else d

theorem part1Go_eq (bytes : ByteArray) (i d p : Nat) (hp : p = d % 6) :
    part1Go bytes i d p = (bytes.data.toList.drop i).foldl f1 d := by
  induction i, d, p using part1Go.induct (bytes := bytes) with
  | case1 i d p h c hc ih =>
    have hc' : colorIdx bytes[i] < 6 := hc
    rw [part1Go, dite_eq_left h, Aoc.IntAscii.drop_cons bytes i h, List.foldl_cons]
    simp only [f1, hc', ↓reduceIte]
    subst hp
    exact ih (by simp only [c]; unfold cost; omega)
  | case2 i d p h c hc ih =>
    have hc' : ¬ colorIdx bytes[i] < 6 := hc
    rw [part1Go, dite_eq_left h, Aoc.IntAscii.drop_cons bytes i h, List.foldl_cons]
    simp only [f1, hc', ↓reduceIte]
    exact ih hp
  | case3 i d p h =>
    rw [part1Go, dite_eq_right h, List.drop_of_length_le (by simpa using Nat.le_of_not_lt h)]
    rfl

/-- From any distance `d` standing on colour `a` (`d % 6 = idx a`), the loop adds `travel`. -/
theorem foldl_f1 : ∀ (cs : List Char) (d : Nat) (a : Char), a ∈ colors → d % 6 = idx a →
    (∀ c ∈ cs, c ∈ colors) → (cs.flatMap String.utf8EncodeChar).foldl f1 d = d + travel a cs
  | [], d, _, _, _, _ => rfl
  | c :: cs, d, a, ha, hd, h => by
    have hc := h c (by simp)
    rw [List.flatMap_cons, encode_color hc, List.foldl_append]
    have hlt : colorIdx (byte c) < 6 := idx_lt hc
    simp only [List.foldl_cons, List.foldl_nil, f1, hlt, ↓reduceIte]
    have ih := foldl_f1 cs (d + cost (d % 6) (idx c)) c hc
      (by have := idx_lt hc; unfold cost; omega) fun d hd => h d (by simp [hd])
    show _ = d + (dist a c + travel c cs)
    rw [dist_eq ha hc, ← hd]
    exact ih.trans (by omega)

/-- The bytes of the input are the UTF-8 encodings of its chars. -/
theorem input_bytes (input : String) :
    input.toUTF8.data.toList = input.toList.flatMap String.utf8EncodeChar := by
  rw [← data_utf8Encode, ← String.toByteArray_ofList, String.ofList_toList]; rfl

theorem part1_eq (input : String) (prog : List Char)
    (hp : input.toList = prog ∨ input.toList = prog ++ ['\n']) (hl : ∀ c ∈ prog, c ∈ colors) :
    part1 input = travel 'r' prog := by
  unfold part1
  rw [part1Go_eq _ 0 0 0 rfl, List.drop_zero, input_bytes]
  have key := foldl_f1 prog 0 'r' (by decide) (by decide) hl
  rw [Nat.zero_add] at key
  rcases hp with hp | hp <;> rw [hp]
  · exact key
  · rw [List.flatMap_append, List.foldl_append, key]; rfl

/-! ### Every rearrangement that follows the trick travels `6 · letters - furthest back` -/

/-- How many steps back, in the cycle, colour `d` is from colour `a`. -/
def back (a d : Char) : Nat := (idx a + 6 - idx d) % 6

theorem dist_back {a c : Char} (ha : a ∈ colors) (hc : c ∈ colors) : dist a c = 6 - back a c := by
  rw [dist_eq ha hc]; have := idx_lt ha; have := idx_lt hc; unfold cost back; omega

/-- The largest `f d` for `d` in the list (0 if empty). -/
def maxOf (f : Char → Nat) : List Char → Nat
  | [] => 0
  | d :: ds => max (f d) (maxOf f ds)

theorem maxOf_le (f : Char → Nat) (k : Nat) : ∀ (L : List Char), (∀ d ∈ L, f d ≤ k) → maxOf f L ≤ k
  | [], _ => Nat.zero_le _
  | d :: ds, h => by
    have := h d (by simp); have := maxOf_le f k ds fun e he => h e (by simp [he])
    simp only [maxOf]; omega

theorem maxOf_shift (f g : Char → Nat) (β : Nat) : ∀ (L : List Char),
    (∀ d ∈ L, β ≤ f d) → (∀ d ∈ L, g d = f d - β) → maxOf g L = max β (maxOf f L) - β
  | [], _, _ => by simp [maxOf]
  | d :: ds, h1, h2 => by
    have a := h1 d (by simp); have b := h2 d (by simp)
    have ih := maxOf_shift f g β ds (fun e he => h1 e (by simp [he])) (fun e he => h2 e (by simp [he]))
    simp only [maxOf]; omega

theorem maxOf_perm (f : Char → Nat) {L₁ L₂ : List Char} (hp : L₁.Perm L₂) : maxOf f L₁ = maxOf f L₂ := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [maxOf, ih]
  | swap x y l => simp only [maxOf]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Every rearrangement that follows the trick travels 6 per letter, minus how far back the
furthest letter is. -/
theorem trick_eq : ∀ (L : List Char) (a : Char), a ∈ colors → TrickByColour a L →
    (∀ d ∈ L, d ∈ colors) → travel a L = 6 * L.length - maxOf (back a) L
  | [], a, _, _, _ => by simp [travel, maxOf]
  | c :: cs, a, ha, ⟨hbest, ht⟩, hl => by
    have hc := hl c (by simp)
    have hcs : ∀ d ∈ cs, d ∈ colors := fun d hd => hl d (by simp [hd])
    have hb : ∀ d, back a d < 6 := fun d => by unfold back; omega
    -- the trick: `c` is the colour least far back
    have hmin : ∀ d ∈ cs, back a c ≤ back a d := fun d hd => by
      have := hbest d hd; rw [dist_back ha hc, dist_back ha (hcs d hd)] at this
      have := hb d; have := hb c; omega
    have hshift : ∀ d ∈ cs, back c d = back a d - back a c := fun d hd => by
      have h1 := hmin d hd; have := idx_lt ha; have := idx_lt hc; have := idx_lt (hcs d hd)
      unfold back at h1 ⊢; omega
    show dist a c + travel c cs = _
    rw [trick_eq cs c hc ht hcs, maxOf_shift (back a) _ (back a c) cs hmin hshift, dist_back ha hc]
    have := maxOf_le (back a) 5 cs fun d _ => by have := hb d; omega
    have : maxOf (back a) cs ≤ 6 * cs.length := by
      cases cs with
      | nil => simp [maxOf]
      | cons _ _ => simp only [List.length_cons]; omega
    have := hb c
    simp only [List.length_cons, maxOf]; omega

/-- Some colour is least far back. -/
theorem exists_min (f : Char → Nat) : ∀ (L : List Char), L ≠ [] → ∃ c ∈ L, ∀ d ∈ L, f c ≤ f d
  | [], h => absurd rfl h
  | [c], _ => ⟨c, by simp⟩
  | c :: e :: es, _ => by
    obtain ⟨m, hm, hmin⟩ := exists_min f (e :: es) (by simp)
    by_cases hcm : f c ≤ f m
    · exact ⟨c, by simp, fun d hd => by
        rcases List.mem_cons.1 hd with rfl | hd
        · exact Nat.le_refl _
        · exact Nat.le_trans hcm (hmin d hd)⟩
    · exact ⟨m, List.mem_cons_of_mem _ hm, fun d hd => by
        rcases List.mem_cons.1 hd with rfl | hd
        · omega
        · exact hmin d hd⟩

/-- The trick can always be followed: take the colour least far back, and go on. -/
theorem exists_trick : ∀ (n : Nat) (L : List Char) (a : Char), a ∈ colors → L.length = n →
    (∀ d ∈ L, d ∈ colors) → ∃ L', L'.Perm L ∧ TrickByColour a L'
  | 0, L, a, _, hn, _ => ⟨[], by rw [List.eq_nil_of_length_eq_zero hn], trivial⟩
  | n + 1, L, a, ha, hn, hl => by
    obtain ⟨c, hc, hmin⟩ := exists_min (back a) L (by rintro rfl; simp at hn)
    obtain ⟨L', hperm, ht⟩ := exists_trick n (L.erase c) c (hl c hc)
      (by rw [List.length_erase_of_mem hc]; omega) (fun d hd => hl d (List.mem_of_mem_erase hd))
    refine ⟨c :: L', (hperm.cons c).trans (List.perm_cons_erase hc).symm, fun d hd => ?_, ht⟩
    have hdL := List.mem_of_mem_erase (hperm.mem_iff.1 hd)
    rw [dist_back ha (hl d hdL), dist_back ha (hl c hc)]
    have := hmin d hdL; omega

theorem le_maxOf (f : Char → Nat) : ∀ (L : List Char), ∀ d ∈ L, f d ≤ maxOf f L
  | [], _, h => absurd h (List.not_mem_nil)
  | e :: es, d, h => by
    simp only [maxOf]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := le_maxOf f es d h; omega

/-- Going back from `a` to `c`, then to `d`, is at least going back from `a` to `d`. -/
theorem back_le {a c d : Char} (ha : a ∈ colors) (hc : c ∈ colors) (hd : d ∈ colors) :
    back a d ≤ back a c + back c d := by
  have := idx_lt ha; have := idx_lt hc; have := idx_lt hd; unfold back; omega

/-- No rearrangement does better than the trick: a program travels at most 6 per letter,
minus how far back the furthest letter is. -/
theorem travel_le : ∀ (L : List Char) (a : Char), a ∈ colors → (∀ d ∈ L, d ∈ colors) →
    travel a L + maxOf (back a) L ≤ 6 * L.length
  | [], _, _, _ => by simp [travel, maxOf]
  | c :: cs, a, ha, hl => by
    have hc := hl c (by simp)
    have hcs : ∀ d ∈ cs, d ∈ colors := fun d hd => hl d (by simp [hd])
    have ih := travel_le cs c hc hcs
    have hmax : maxOf (back a) cs ≤ back a c + maxOf (back c) cs :=
      maxOf_le _ _ cs fun d hd => Nat.le_trans (back_le ha hc (hcs d hd))
        (Nat.add_le_add_left (le_maxOf _ cs d hd) _)
    have : back a c < 6 := by unfold back; omega
    show dist a c + travel c cs + max (back a c) (maxOf (back a) cs) ≤ 6 * (cs.length + 1)
    rw [dist_back ha hc]; omega

/-! ### The loop of part 2 is `6 · letters - furthest back` -/

/-- How many colour bytes. -/
def cnt : List UInt8 → Nat
  | [] => 0
  | b :: bs => (if colorIdx b < 6 then 1 else 0) + cnt bs

/-- The furthest back from red any colour byte is. -/
def mx : List UInt8 → Nat
  | [] => 0
  | b :: bs => max (if colorIdx b < 6 then (6 - colorIdx b) % 6 else 0) (mx bs)

theorem part2Go_eq (bytes : ByteArray) (i n bk : Nat) :
    part2Go bytes i n bk = 6 * (n + cnt (bytes.data.toList.drop i)) - max bk (mx (bytes.data.toList.drop i)) := by
  induction i, n, bk using part2Go.induct (bytes := bytes) with
  | case1 i n bk h c hc ih =>
    have hc' : colorIdx bytes[i] < 6 := hc
    rw [part2Go, dite_eq_left h, Aoc.IntAscii.drop_cons bytes i h]
    simp only [cnt, mx, hc', ↓reduceIte]
    rw [ih]; simp only [c]; omega
  | case2 i n bk h c hc ih =>
    have hc' : ¬ colorIdx bytes[i] < 6 := hc
    rw [part2Go, dite_eq_left h, Aoc.IntAscii.drop_cons bytes i h]
    simp only [cnt, mx, hc', ↓reduceIte]
    rw [ih]; omega
  | case3 i n bk h =>
    rw [part2Go, dite_eq_right h, List.drop_of_length_le (by simpa using Nat.le_of_not_lt h)]
    simp [cnt, mx]

theorem cnt_mx : ∀ (cs : List Char), (∀ c ∈ cs, c ∈ colors) →
    cnt (cs.flatMap String.utf8EncodeChar) = cs.length ∧
    mx (cs.flatMap String.utf8EncodeChar) = maxOf (back 'r') cs
  | [], _ => ⟨rfl, rfl⟩
  | c :: cs, h => by
    have hc := h c (by simp)
    have ih := cnt_mx cs fun d hd => h d (by simp [hd])
    have hlt : colorIdx (byte c) < 6 := idx_lt hc
    rw [List.flatMap_cons, encode_color hc]
    simp only [List.cons_append, List.nil_append, cnt, mx, hlt, ↓reduceIte, ih, List.length_cons, maxOf]
    refine ⟨by omega, ?_⟩
    unfold back idx; rfl

theorem cnt_append (a b : List UInt8) : cnt (a ++ b) = cnt a + cnt b := by
  induction a with
  | nil => simp [cnt]
  | cons x xs ih => simp only [List.cons_append, cnt, ih]; omega

theorem mx_append (a b : List UInt8) : mx (a ++ b) = max (mx a) (mx b) := by
  induction a with
  | nil => simp [mx]
  | cons x xs ih => simp only [List.cons_append, mx, ih]; omega

theorem part2_eq (input : String) (prog : List Char)
    (hp : input.toList = prog ∨ input.toList = prog ++ ['\n']) (hl : ∀ c ∈ prog, c ∈ colors) :
    part2 input = 6 * prog.length - maxOf (back 'r') prog := by
  unfold part2
  rw [part2Go_eq, List.drop_zero, input_bytes]
  obtain ⟨h1, h2⟩ := cnt_mx prog hl
  rcases hp with hp | hp <;> rw [hp]
  · rw [h1, h2]; omega
  · rw [List.flatMap_append, cnt_append, mx_append, h1, h2]
    have : ['\n'].flatMap String.utf8EncodeChar = [10] := by decide
    have h10 : ¬ colorIdx 10 < 6 := by decide
    rw [this]; simp only [cnt, mx, h10, ↓reduceIte]; omega

/-! ### The theorems of `Spec.lean`, about the model by colour -/

theorem part2_model (input : String) (prog : List Char)
    (hp : input.toList = prog ∨ input.toList = prog ++ ['\n']) (hl : ∀ c ∈ prog, c ∈ colors) :
    (∃ prog', prog'.Perm prog ∧ travel 'r' prog' = part2 input) ∧
      (∀ prog', prog'.Perm prog → travel 'r' prog' ≤ part2 input) := by
  rw [part2_eq input prog hp hl]
  have hl' : ∀ L : List Char, L.Perm prog → ∀ c ∈ L, c ∈ colors :=
    fun L h c hc => hl c (h.mem_iff.1 hc)
  obtain ⟨L', hperm, ht⟩ := exists_trick _ prog 'r' (by decide) rfl hl
  refine ⟨⟨L', hperm, ?_⟩, fun prog' hperm' => ?_⟩
  · rw [trick_eq L' 'r' (by decide) ht (hl' L' hperm), hperm.length_eq, maxOf_perm _ hperm]
  · have := travel_le prog' 'r' (by decide) (hl' prog' hperm')
    rw [hperm'.length_eq, maxOf_perm _ hperm'] at this
    omega

/-! ### The puzzle's waypoints are the model by colour -/

theorem waypoint_eq {c : Char} (h : c ∈ colors) (k : Nat) : waypoint k = c ↔ k % 6 = idx c := by
  have : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by omega
  rcases mem_colors.1 h with rfl|rfl|rfl|rfl|rfl|rfl <;>
  rcases this with h|h|h|h|h|h <;> simp [waypoint, colors, h] <;> decide

theorem waypoint_mem (k : Nat) : waypoint k ∈ colors ∧ idx (waypoint k) = k % 6 := by
  have : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by omega
  rcases this with h|h|h|h|h|h <;> simp [waypoint, h] <;> decide

/-- The very next waypoint, said another way: after `p`, of colour `c`, and none of colour `c`
in between. -/
def Between (p : Nat) (c : Char) (q : Nat) : Prop :=
  p < q ∧ waypoint q = c ∧ ∀ k, p < k → k < q → waypoint k ≠ c

theorem between_iff {c : Char} (h : c ∈ colors) (p q : Nat) :
    Between p c q ↔ q = p + cost (p % 6) (idx c) := by
  have hi := idx_lt h
  unfold Between cost
  simp only [ne_eq, waypoint_eq h]
  constructor
  · rintro ⟨h1, h2, h3⟩
    rcases Nat.lt_trichotomy q (p + ((idx c + 5 - p % 6) % 6 + 1)) with hlt | heq | hgt
    · omega
    · exact heq
    · exact absurd (by omega) (h3 _ (by omega) hgt)
  · rintro rfl
    exact ⟨by omega, by omega, fun k h1 h2 => by omega⟩

/-- Moving to the next waypoint of colour `c` covers `dist`, and lands on colour `c`. -/
theorem next_dist {c : Char} (h : c ∈ colors) (p : Nat) :
    p + cost (p % 6) (idx c) - p = dist (waypoint p) c ∧ waypoint (p + cost (p % 6) (idx c)) = c := by
  obtain ⟨hm, hi⟩ := waypoint_mem p
  refine ⟨by rw [dist_eq hm h, hi]; omega, (waypoint_eq h _).2 ?_⟩
  have := idx_lt h; unfold cost; omega

/-- Searching `s, s + 1, …` finds the first `q` that holds. -/
theorem find_range' (P : Nat → Bool) (q : Nat) (hq : P q) :
    ∀ n s, s ≤ q → q < s + n → (∀ k, s ≤ k → k < q → P k = false) →
      (List.range' s n).find? P = some q
  | 0, s, h1, h2, _ => absurd h2 (by omega)
  | n + 1, s, h1, h2, h3 => by
    rw [List.range'_succ, List.find?_cons]
    rcases Nat.lt_or_eq_of_le h1 with hlt | rfl
    · rw [h3 s (Nat.le_refl _) hlt]
      exact find_range' P q hq n (s + 1) hlt (by omega) fun k a b => h3 k (by omega) b
    · rw [hq]

theorem next_eq {c : Char} (h : c ∈ colors) (p : Nat) :
    move p c = p + cost (p % 6) (idx c) := by
  obtain ⟨h1, h2, h3⟩ := (between_iff h p _).2 rfl
  unfold move
  rw [find_range' _ (p + cost (p % 6) (idx c)) (by simp [h2]) 6 (p + 1) (by omega) (by unfold cost; omega)
    fun k a b => by simpa using h3 k (by omega) b]
  rfl

theorem distance_eq : ∀ (cs : List Char) (p : Nat), (∀ c ∈ cs, c ∈ colors) →
    distance p cs = travel (waypoint p) cs
  | [], _, _ => rfl
  | c :: cs, p, hl => by
    have hc := hl c (by simp)
    obtain ⟨h1, h2⟩ := next_dist hc p
    show _ + _ = dist _ _ + travel c cs
    rw [next_eq hc, h1, distance_eq cs _ fun d hd => hl d (by simp [hd]), h2]

/-! ### The theorems of `Spec.lean`, unfolded -/

theorem waypoint_zero : waypoint 0 = 'r' := by decide

theorem part1_ok (input : String) (prog : List Char)
    (hp : input.toList = prog ∨ input.toList = prog ++ ['\n']) (hl : ∀ c ∈ prog, c ∈ colors) :
    part1 input = distance 0 prog := by
  rw [distance_eq prog 0 hl, waypoint_zero]
  exact part1_eq input prog hp hl

theorem part2_ok (input : String) (prog : List Char)
    (hp : input.toList = prog ∨ input.toList = prog ++ ['\n']) (hl : ∀ c ∈ prog, c ∈ colors) :
    (∃ prog', prog'.Perm prog ∧ distance 0 prog' = part2 input) ∧
      (∀ prog', prog'.Perm prog → distance 0 prog' ≤ part2 input) := by
  obtain ⟨⟨L', hperm, hd⟩, hmax⟩ := part2_model input prog hp hl
  have hl' : ∀ L : List Char, L.Perm prog → ∀ c ∈ L, c ∈ colors :=
    fun L h c hc => hl c (h.mem_iff.1 hc)
  refine ⟨⟨L', hperm, ?_⟩, fun prog' hperm' => ?_⟩
  · rw [distance_eq L' 0 (hl' L' hperm), waypoint_zero]; exact hd
  · rw [distance_eq prog' 0 (hl' prog' hperm'), waypoint_zero]; exact hmax prog' hperm'

set_option hygiene false in
/-- Closes the goal of `Spec.part1_correct` / `Spec.part2_correct` from the unfolded theorem
`p` (`part1_ok` / `part2_ok`): this is all the glue between the two files, kept here so that
`Spec.lean` has nothing to show but statements. It unpacks `InputSpec` (`h`), then turns what
`p` proves about the definitions of this file into `PartNSpec`, about those of `Spec.lean`:
`colors`, `waypoint` and `move` are the same terms on both sides, and the recursive
`distance` is shown equal letter by letter. -/
macro "from_proofs " p:term : tactic =>
  `(tactic| (
    obtain ⟨hp, hl⟩ := h
    have r := $p input prog hp hl
    have convD : ∀ L a, Aoc.Y2026.Day02.Proofs.distance a L = distance a L := by
      intro L
      induction L with
      | nil => intro a; rfl
      | cons c cs ih =>
        intro a
        simp only [distance, Aoc.Y2026.Day02.Proofs.distance, ih]
        rfl
    first
    | exact ⟨r.trans (convD _ _)⟩
    | obtain ⟨⟨prog', hperm, hd⟩, hmax⟩ := r
      exact ⟨⟨prog', hperm, (convD _ _).symm.trans hd⟩,
        fun prog'' hp' => (convD _ _) ▸ hmax prog'' hp'⟩))

end Aoc.Y2026.Day02.Proofs

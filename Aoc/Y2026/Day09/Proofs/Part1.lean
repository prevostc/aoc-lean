import Aoc.Y2026.Day09.Proofs.Sound

/-! # Part 1

The possibilities of a tile are the characters of the bits left by `propagate`. -/

namespace Aoc.Y2026.Day09.Proofs
open Aoc.Y2026.Day09

set_option linter.deprecated false

instance (W H : Nat) (p : Pos) : Decidable (GInside W H p) := by unfold GInside; infer_instance

theorem ginside_iff {W H : Nat} {p : Pos} : GInside W H p ↔ Inside W H p := Iff.rfl

/-- The characters of the bits of `m`. -/
def decode (c0 : Char) (m : Nat) : List Char :=
  ((List.range 7).filter (m.testBit ·)).map (bitChar c0)

theorem mem_decode {c0 c : Char} {m : Nat} :
    c ∈ decode c0 m ↔ ∃ k < 7, m.testBit k = true ∧ bitChar c0 k = c := by
  simp only [decode, List.mem_map, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨k, ⟨hk, hb⟩, e⟩; exact ⟨k, hk, hb, e⟩
  · rintro ⟨k, hk, hb, e⟩; exact ⟨k, ⟨hk, hb⟩, e⟩

theorem length_decode (c0 : Char) (m : Nat) : (decode c0 m).length = popcount m := by
  simp [decode, popcount_eq, List.countP_eq_length_filter]

theorem decode_single {c0 : Char} {m : Nat} (h : popcount m = 1) :
    decode c0 m = [bitChar c0 (lowBit m)] := by
  have hl : ((List.range 7).filter (m.testBit ·)).length = 1 := by
    rw [← h]; simp [popcount_eq, List.countP_eq_length_filter]
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hl
  have hlow : lowBit m = x := by
    simp only [lowBit_eq, ← List.head?_filter, hx, List.head?_cons, Option.getD_some]
  simp only [decode, hx, List.map_cons, List.map_nil, hlow]

theorem lowBit_spec {m : Nat} (h : popcount m = 1) : lowBit m < 7 ∧ m.testBit (lowBit m) = true := by
  have hl : ((List.range 7).filter (m.testBit ·)).length = 1 := by
    rw [← h]; simp [popcount_eq, List.countP_eq_length_filter]
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hl
  have hlow : lowBit m = x := by
    simp only [lowBit_eq, ← List.head?_filter, hx, List.head?_cons, Option.getD_some]
  have hmem : x ∈ (List.range 7).filter (m.testBit ·) := by rw [hx]; simp
  simp only [List.mem_filter, List.mem_range] at hmem
  rw [hlow]; exact hmem

theorem nodup_map_on {α β : Type} {f : α → β} {l : List α} (hl : l.Nodup)
    (h : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, ih hl.2 fun x hx y hy e => h x (List.mem_cons_of_mem _ hx) y
      (List.mem_cons_of_mem _ hy) e⟩
    rintro ⟨b, hb, e⟩
    have := h b (List.mem_cons_of_mem _ hb) a (List.mem_cons_self ..) e
    subst this; exact hl.1 hb

theorem foldl_add_eq_sum {α : Type} (g : α → Int) (l : List α) (a : Int) :
    l.foldl (fun acc x => acc + g x) a = a + (l.map g).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega

theorem baseTime_eq (c : Char) : baseTime c = gbaseTime c := by
  unfold baseTime gbaseTime; split <;> split <;> simp_all

theorem gbaseTime_other {c : Char} (hc : c ∉ gtraces) : gbaseTime c = 0 := by
  unfold gbaseTime; split <;> simp_all [gtraces]

theorem baseTime_shapeChar6 : baseTime (shapeChar 6) = 0 := rfl

/-- The part of `time` that `gprintTime` is about. -/
theorem sumUpTo_eq (f : Nat → Int) : ∀ n acc, sumUpTo f n acc = acc + ((List.range n).map f).sum := by
  intro n
  induction n with
  | zero => intro acc; simp [sumUpTo]
  | succ n ih =>
    intro acc
    simp only [sumUpTo, ih, List.range_succ, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil]
    omega

theorem sum_flatMap_int {α : Type} (l : List α) (g : α → List Int) :
    (l.flatMap g).sum = (l.map fun a => (g a).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem time_eq (p : Prob) (f : Nat → Char) (W H : Nat) (hw : p.w = W) (hh : p.h = H)
    (tile : Pos → Char) (e : ∀ i < W * H, baseTime (f i) = gbaseTime (tile (posOf W i))) :
    time p f = gprintTime W H tile := by
  unfold time gprintTime gcells
  rw [hw, hh]
  simp only [sumUpTo_eq, Int.zero_add]
  rw [List.map_flatMap, sum_flatMap_int]
  congr 1
  apply List.map_congr_left
  intro y hy
  have hy : y < H := List.mem_range.mp hy
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro x hx
  have hx : x < W := List.mem_range.mp hx
  have hi : y * W + x < W * H := by
    calc y * W + x < y * W + W := by omega
      _ = (y + 1) * W := by rw [Nat.succ_mul]
      _ ≤ H * W := Nat.mul_le_mul_right _ (by omega)
      _ = W * H := Nat.mul_comm _ _
  have hpos : posOf W (y * W + x) = ⟨(x : Int), (y : Int)⟩ := by
    simp only [posOf]
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx, Nat.mul_add_div (by omega),
      Nat.div_eq_of_lt hx, Nat.add_zero]
  simp only [Function.comp, gpositionFactor, e _ hi, hpos]

/-- A tile can't connect off the board or to an obstruction. -/
theorem compat_six {k d : Nat} : compat k d 6 = true ↔ (dirBits k).testBit d = false := by
  rw [compat_iff]; simp [dirBits]

section
variable {Dir : Type} {opp : Dir → Dir} {mv : Pos → Dir → Pos} {dirs : Char → List Dir}
  {code : Dir → Nat}

theorem gcompatible_iff (hD : DirOK opp mv dirs code) {c c' : Char} {d : Dir} :
    GCompatible opp dirs c d c' ↔
      ((cdirs c).testBit (code d) = true ↔ (cdirs c').testBit (code d ^^^ 1) = true) := by
  unfold GCompatible
  rw [hD.dirs_eq, hD.dirs_eq, hD.opp_eq]

end

theorem part1_empty {Dir : Type} (opp : Dir → Dir) (mv : Pos → Dir → Pos) (dirs : Char → List Dir)
    (input : String) (W : Nat) (tile : Pos → Char) (hp : GParsed input W 0 tile) :
    ∃ o, GDeduced opp mv dirs W 0 tile o ∧
      part1 input = gprintTime W 0 (fun p => match o p with | [c] => c | _ => '.') := by
  have hlines : (input.splitOn "\n").filter (· ≠ "") = [] := by rw [hp]; rfl
  have hh : (parse input).h = 0 := by simp only [parse]; rw [hlines]; rfl
  have nocell : ∀ p : GCell W 0, False := fun p => by have := p.2; unfold GInside at this; omega
  refine ⟨fun _ => [], ⟨fun p => (nocell p).elim, fun p => (nocell p).elim,
    fun p => (nocell p).elim, fun _ _ _ p => (nocell p).elim⟩, ?_⟩
  unfold part1
  simp only
  split
  · rfl
  · unfold time gprintTime gcells
    rw [hh]; simp [sumUpTo]

theorem sum_le_mul (l : List Nat) (c : Nat) (h : ∀ x ∈ l, x ≤ c) : l.sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    have := h x (List.mem_cons_self ..)
    have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

theorem part1_main {Dir : Type} (opp : Dir → Dir) (mv : Pos → Dir → Pos) (dirs : Char → List Dir)
    (code : Dir → Nat) (hD : DirOK opp mv dirs code)
    (input : String) (W H : Nat) (tile : Pos → Char) (hp : GParsed input W H tile) (hH : 0 < H) :
    ∃ o, GDeduced opp mv dirs W H tile o ∧
      part1 input = gprintTime W H (fun p => match o p with | [c] => c | _ => '.') := by
  obtain ⟨hw, hh, hsz, hbase⟩ := parse_spec hp hH
  -- the initial masks
  have hisz : (parse input).initial.size = W * H := by simp [Prob.initial, hsz]
  have hinit : ∀ i < W * H, (parse input).initial[i]! = charMask (tile (posOf W i)) := by
    intro i hi
    rw [getElem!_pos _ i (by rw [hisz]; exact hi)]
    simp only [Prob.initial, Array.getElem_map]
    rw [← hbase i hi, getElem!_pos _ i (by rw [hsz]; exact hi)]
  -- propagation
  obtain ⟨O, hO⟩ : ∃ O, propagate W H false (40 * (W * H) + 8) (parse input).initial
      (Array.range (W * H)) = some O := by
    cases e : propagate W H false (40 * (W * H) + 8) (parse input).initial (Array.range (W * H))
    · exact absurd e (propagate_false_ne_none _ _ _)
    · exact ⟨_, rfl⟩
  have hOsz : O.size = W * H := by rw [propagate_size _ _ _ _ hO, hisz]
  have hsmall : Small (parse input).initial := by
    intro i
    by_cases hi : i < W * H
    · rw [hinit i hi]; unfold charMask; split <;> decide
    · rw [getElem!_neg _ i (by rw [hisz]; exact hi)]; decide
  have hpot : potential (parse input).initial (Array.range (W * H)) < 40 * (W * H) + 8 := by
    unfold potential
    have : ((List.range (parse input).initial.size).map fun i =>
        popcount (parse input).initial[i]!).sum ≤ 7 * (W * H) := by
      rw [hisz]
      have hle : ∀ x ∈ (List.range (W * H)).map (fun i => popcount (parse input).initial[i]!),
          x ≤ 7 := by
        intro x hx
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
        rw [popcount_eq]
        exact Nat.le_trans (List.countP_le_length) (by simp)
      have := sum_le_mul _ 7 hle
      simp only [List.length_map, List.length_range] at this
      omega
    simp only [Array.size_range]
    omega
  have hstable : ∀ i < W * H, Stable W H O i := by
    intro i hi
    exact propagate_fix _ _ _ hisz hsmall
      (fun j hj hm => absurd (by rw [Array.mem_range]; rwa [hisz] at hj) hm) hpot O hO
      i (by rw [hOsz]; exact hi)
  have hshr : ∀ (i k : Nat), O[i]!.testBit k = true → (parse input).initial[i]!.testBit k = true :=
    propagate_shrink _ _ _ _ hO
  have hallowed : ∀ i < W * H, ∀ k < 7, O[i]!.testBit k = true → Allowed (tile (posOf W i)) k := by
    intro i hi k hk hb
    have := hshr i k hb
    rw [hinit i hi] at this
    exact ⟨hk, this⟩
  -- the possibilities
  let o : Pos → List Char := fun p => if GInside W H p then decode (tile p) O[idxOf W p]! else []
  have ho : ∀ p : GCell W H, o p = decode (tile p) O[idxOf W p]! := fun p => by
    simp only [o, if_pos p.2]
  have hcell : ∀ p : GCell W H, idxOf W p < W * H ∧ posOf W (idxOf W p) = p := fun p =>
    ⟨idxOf_lt p.2, posOf_idxOf p.2⟩
  -- the support of a bit, in direction `d`, in terms of the board
  have hsupp : ∀ (S : Nat → Nat → Prop) (p : GCell W H) (k : Nat) (d : Dir),
      SupportedP W H S (idxOf W p) k (code d) ↔
        (if GInside W H (mv p d) then ∃ t < 7, S (idxOf W (mv p d)) t ∧ compat k (code d) t = true
         else compat k (code d) 6 = true) := by
    intro S p k d
    unfold SupportedP
    rw [nbr_spec (hcell p).1 (hD.code_lt d), (hcell p).2, ← hD.mv_eq]
    by_cases hq : GInside W H (mv p d)
    · rw [if_pos (ginside_iff.mp hq), if_pos hq]
    · rw [if_neg (fun h => hq (ginside_iff.mpr h)), if_neg hq]
  have hsuppO : ∀ (p : GCell W H) (k : Nat) (d : Dir),
      Supported W H O (idxOf W p) k (code d) ↔
        (if GInside W H (mv p d) then
           ∃ t < 7, O[idxOf W (mv p d)]!.testBit t = true ∧ compat k (code d) t = true
         else compat k (code d) 6 = true) := by
    intro p k d
    have := hsupp (fun i t => O[i]!.testBit t = true) p k d
    unfold SupportedP at this; unfold Supported
    exact this
  -- what a bit means for the characters
  have hfitc : ∀ (o' : Pos → List Char),
      (∀ q : GCell W H, ∀ c ∈ o' q, ∃ t, Allowed (tile q) t ∧ bitChar (tile q) t = c) →
      ∀ (p : GCell W H) (k : Nat), Allowed (tile p) k →
      ((∀ d : Dir, (¬GInside W H (mv p d) → compat k (code d) 6 = true) ∧
        (GInside W H (mv p d) → ∃ t < 7, Allowed (tile (mv p d)) t ∧
          bitChar (tile (mv p d)) t ∈ o' (mv p d) ∧ compat k (code d) t = true)) ↔
      GFits opp mv dirs W H o' p (bitChar (tile p) k)) := by
    intro o' ho' p k hk
    have e6 : ∀ d, compat k (code d) 6 = true ↔ d ∉ dirs (bitChar (tile p) k) := by
      intro d
      rw [compat_six, hD.dirs_eq, cdirs_bitChar hk]
      cases (dirBits k).testBit (code d) <;> simp
    unfold GFits
    constructor
    · intro h d
      obtain ⟨h1, h2⟩ := h d
      refine ⟨fun hq => (e6 d).mp (h1 hq), fun hq => ?_⟩
      obtain ⟨t, _, hat, hmem, hc⟩ := h2 hq
      refine ⟨_, hmem, ?_⟩
      rw [gcompatible_iff hD, cdirs_bitChar hk, cdirs_bitChar hat, ← compat_iff]; exact hc
    · intro h d
      obtain ⟨h1, h2⟩ := h d
      refine ⟨fun hq => (e6 d).mpr (h1 hq), fun hq => ?_⟩
      obtain ⟨c', hmem, hc⟩ := h2 hq
      obtain ⟨t, hat, rfl⟩ := ho' ⟨_, hq⟩ c' hmem
      refine ⟨t, hat.1, hat, hmem, ?_⟩
      rw [gcompatible_iff hD, cdirs_bitChar hk, cdirs_bitChar hat, ← compat_iff] at hc; exact hc
  have hbitO : ∀ p : GCell W H, ∀ k < 7, O[idxOf W p]!.testBit k = true → Allowed (tile p) k := by
    intro p k hk hb
    have := hallowed _ (hcell p).1 k hk hb
    rwa [(hcell p).2] at this
  have ho_alg : ∀ q : GCell W H, ∀ c ∈ o q, ∃ t, Allowed (tile q) t ∧ bitChar (tile q) t = c := by
    intro q c hc
    rw [ho q] at hc
    obtain ⟨t, ht, hb, rfl⟩ := mem_decode.mp hc
    exact ⟨t, hbitO q t ht hb, rfl⟩
  refine ⟨o, ⟨?valid, ?nodup, ?fit, ?largest⟩, ?time⟩
  case valid =>
    intro p c hc
    obtain ⟨k, hk, rfl⟩ := ho_alg p c hc
    unfold ginitial
    exact bitChar_mem_initial hk
  case nodup =>
    intro p
    rw [ho p]
    unfold decode
    apply nodup_map_on (List.nodup_range.sublist List.filter_sublist)
    intro x hx y hy e
    simp only [List.mem_filter, List.mem_range] at hx hy
    exact bitChar_inj (hbitO p x hx.1 hx.2) (hbitO p y hy.1 hy.2) e
  case fit =>
    intro p c hc
    rw [ho p] at hc
    obtain ⟨k, hk, hb, rfl⟩ := mem_decode.mp hc
    apply (hfitc o ho_alg p k (hbitO p k hk hb)).mp
    intro d
    have hs := hstable _ (hcell p).1
    unfold Stable at hs
    have hr : (rev W H O (idxOf W p)).testBit k = true := by rw [hs]; exact hb
    have hsu := ((rev_testBit hk).mp hr).2 (code d) (hD.code_lt d)
    rw [hsuppO] at hsu
    by_cases hq : GInside W H (mv p d)
    · rw [if_pos hq] at hsu
      refine ⟨fun h => absurd hq h, fun _ => ?_⟩
      obtain ⟨t, ht, hbt, hc⟩ := hsu
      refine ⟨t, ht, hbitO ⟨_, hq⟩ t ht hbt, ?_, hc⟩
      rw [ho ⟨_, hq⟩]
      exact mem_decode.mpr ⟨t, ht, hbt, rfl⟩
    · rw [if_neg hq] at hsu
      exact ⟨fun _ => hsu, fun h => absurd h hq⟩
  case largest =>
    intro o' hval hfit p c hc
    have ho'_alg : ∀ q : GCell W H, ∀ c ∈ o' q, ∃ t, Allowed (tile q) t ∧ bitChar (tile q) t = c :=
      fun q c hc => initial_bitChar (hval q hc)
    let S : Nat → Nat → Prop := fun i k =>
      k < 7 ∧ Allowed (tile (posOf W i)) k ∧ bitChar (tile (posOf W i)) k ∈ o' (posOf W i)
    have hcons : ConsP W H S := by
      intro i hi k hk ⟨_, hA, hmem⟩ dd hdd
      obtain ⟨d, rfl⟩ := hD.code_surj dd hdd
      let p' : GCell W H := ⟨posOf W i, inside_posOf hi⟩
      have hidx : idxOf W p' = i := idxOf_posOf
      have hf := (hfitc o' ho'_alg p' k hA).mpr (hfit p' _ hmem) d
      rw [← hidx, hsupp S p' k d]
      by_cases hq : GInside W H (mv p' d)
      · rw [if_pos hq]
        obtain ⟨t, ht, hat, hmem', hc⟩ := hf.2 hq
        have hq' := hcell ⟨_, hq⟩
        refine ⟨t, ht, ⟨ht, ?_, ?_⟩, hc⟩
        · show Allowed (tile (posOf W (idxOf W (mv p' d)))) t
          rw [hq'.2]; exact hat
        · show bitChar (tile (posOf W (idxOf W (mv p' d)))) t ∈ o' (posOf W (idxOf W (mv p' d)))
          rw [hq'.2]; exact hmem'
      · rw [if_neg hq]; exact hf.1 hq
    have hsub : SubP W H S (parse input).initial := by
      intro i hi k _ ⟨_, hA, _⟩
      rw [hinit i hi]; exact hA.2
    have hSO := (propagate_soundP hcons _ _ _ hisz hsub).1 O hO
    obtain ⟨k, hA, rfl⟩ := ho'_alg p c hc
    have hb := hSO _ (hcell p).1 k hA.1
      ⟨hA.1, by rw [(hcell p).2]; exact hA, by rw [(hcell p).2]; exact hc⟩
    rw [ho p]
    exact mem_decode.mpr ⟨k, hA.1, hb, rfl⟩
  case time =>
    have hmatch : ∀ l : List Char, l.length ≠ 1 → (match l with | [c] => c | _ => '.') = '.' := by
      intro l hl; match l, hl with
      | [], _ => rfl
      | [a], hl => exact absurd rfl hl
      | _ :: _ :: _, _ => rfl
    unfold part1
    simp only [hw, hh, hO]
    apply time_eq _ _ W H hw hh
    intro i hi
    have hp' := hcell ⟨posOf W i, inside_posOf hi⟩
    have hoi : o (posOf W i) = decode (tile (posOf W i)) O[i]! := by
      rw [ho ⟨posOf W i, inside_posOf hi⟩]; simp only [idxOf_posOf]
    rw [hoi]
    by_cases hpc : popcount O[i]! = 1
    · obtain ⟨hl7, hlb⟩ := lowBit_spec hpc
      have hA := hallowed i hi _ hl7 hlb
      rw [decode_single hpc]
      simp only [hpc, beq_self_eq_true, if_true]
      unfold bitChar
      by_cases h6 : lowBit O[i]! < 6
      · rw [if_pos h6, baseTime_eq]
      · rw [if_neg h6]
        have : lowBit O[i]! = 6 := by omega
        rw [this, baseTime_shapeChar6]
        rw [this] at hA
        rcases char_cases (tile (posOf W i)) with e | ⟨s, hs, e⟩ | ⟨ht, _⟩
        · rw [e] at hA; exact absurd (allowed_dot.mp hA) (by omega)
        · rw [e] at hA; exact absurd ((allowed_shape hs).mp hA) (by omega)
        · rw [gbaseTime_other ht]
    · rw [hmatch _ (by rw [length_decode]; exact hpc)]
      have : (popcount O[i]! == 1) = false := by simp [hpc]
      simp only [this]
      rfl

end Aoc.Y2026.Day09.Proofs

import Aoc.Y2026.Day09.Proofs.Propagate

/-! # The fixpoint of `propagate`

With enough fuel (`potential` decreases at each step) and every unstable cell on the stack,
`propagate` ends with every cell stable. -/

namespace Aoc.Y2026.Day09.Proofs
open Aoc.Y2026.Day09

set_option linter.deprecated false

theorem moveN_moveN {p : Pos} {d : Nat} (hd : d < 4) : moveN (moveN p d) (d ^^^ 1) = p := by
  obtain _ | _ | _ | _ | d := d
  all_goals first | omega | (cases p; simp [moveN])

theorem moveN_ne {p : Pos} {d : Nat} (hd : d < 4) : moveN p d ≠ p := by
  obtain _ | _ | _ | _ | d := d
  all_goals first | omega | (cases p; simp [moveN]; omega)

/-- Neighbours are mutual. -/
theorem nbr_symm {w H i j d : Nat} (hi : i < w * H) (hd : d < 4) (e : nbr w H i d = some j) :
    nbr w H j (d ^^^ 1) = some i := by
  rw [nbr_spec hi hd] at e
  split at e
  · rename_i hin
    cases e
    rw [nbr_spec (idxOf_lt hin) (xor1_lt hd), posOf_idxOf hin, moveN_moveN hd,
      if_pos (inside_posOf hi), idxOf_posOf]
  · simp at e

theorem nbr_ne {w H i j d : Nat} (hi : i < w * H) (hd : d < 4) (e : nbr w H i d = some j) :
    j ≠ i := by
  rw [nbr_spec hi hd] at e
  split at e
  · rename_i hin
    cases e
    intro h'
    have hp := congrArg (posOf w) h'
    rw [posOf_idxOf hin] at hp
    exact moveN_ne hd hp
  · simp at e

theorem nbr_lt {w H i j d : Nat} (hi : i < w * H) (hd : d < 4) (e : nbr w H i d = some j) :
    j < w * H := by
  rw [nbr_spec hi hd] at e
  split at e
  · cases e; exact idxOf_lt (by assumption)
  · simp at e

theorem mem_optPush {x : Nat} {o : Option Nat} {st : Array Nat} :
    x ∈ optPush st o ↔ x ∈ st ∨ o = some x := by
  cases o <;> simp [optPush, Array.mem_push, eq_comm]

theorem size_optPush {o : Option Nat} {st : Array Nat} : (optPush st o).size ≤ st.size + 1 := by
  cases o <;> simp [optPush]

theorem exists_lt4 {P : Nat → Prop} : (∃ d < 4, P d) ↔ P 0 ∨ P 1 ∨ P 2 ∨ P 3 := by
  constructor
  · rintro ⟨d, hd, h⟩
    obtain _ | _ | _ | _ | d := d
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · omega
  · rintro (h | h | h | h)
    · exact ⟨0, by omega, h⟩
    · exact ⟨1, by omega, h⟩
    · exact ⟨2, by omega, h⟩
    · exact ⟨3, by omega, h⟩

theorem mem_pushNbrs {w H i j : Nat} {st : Array Nat} :
    j ∈ pushNbrs w H i st ↔ j ∈ st ∨ ∃ d < 4, nbr w H i d = some j := by
  simp only [pushNbrs, mem_optPush, exists_lt4]
  constructor
  · rintro ((((h | h) | h) | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · rintro (h | h | h | h | h)
    · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

theorem size_pushNbrs_le (w H i : Nat) (st : Array Nat) :
    (pushNbrs w H i st).size ≤ st.size + 4 := by
  simp only [pushNbrs]
  have := @size_optPush (nbr w H i 0) st
  have := @size_optPush (nbr w H i 1) (optPush st (nbr w H i 0))
  have := @size_optPush (nbr w H i 2) (optPush (optPush st (nbr w H i 0)) (nbr w H i 1))
  have := @size_optPush (nbr w H i 3)
    (optPush (optPush (optPush st (nbr w H i 0)) (nbr w H i 1)) (nbr w H i 2))
  omega

/-- Revising `j` reads only `j` and its neighbours. -/
theorem rev_congr {w H : Nat} {D D' : Array Nat} {j : Nat}
    (e : ∀ x, (x = j ∨ ∃ d < 4, nbr w H j d = some x) → D'[x]! = D[x]!) :
    rev w H D' j = rev w H D j := by
  have hs : ∀ d < 4, sup w H D' j d = sup w H D j d := by
    intro d hd
    unfold sup
    split
    · rfl
    · rename_i x ex; rw [e x (Or.inr ⟨d, hd, ex⟩)]
  simp only [rev, hs 0 (by omega), hs 1 (by omega), hs 2 (by omega), hs 3 (by omega),
    e j (Or.inl rfl)]

def Stable (w H : Nat) (D : Array Nat) (i : Nat) : Prop := rev w H D i = D[i]!

def Small (D : Array Nat) : Prop := ∀ i : Nat, D[i]! < 128

def potential (D : Array Nat) (st : Array Nat) : Nat :=
  st.size + 5 * ((List.range D.size).map fun i => popcount D[i]!).sum

theorem popcount_and_all : ∀ m < 128, ∀ s < 128,
    popcount (m &&& s) ≤ popcount m ∧ (m &&& s ≠ m → popcount (m &&& s) < popcount m) := by
  simp only [popcount_eq, lowBit_eq]
  decide +kernel

theorem and_eq_and127 {m s : Nat} (hm : m < 128) : m &&& s = m &&& (s &&& 127) := by
  apply Nat.eq_of_testBit_eq; intro k
  simp only [Nat.testBit_and]
  by_cases hk : k < 7
  · have : (127 : Nat).testBit k = true := by
      have : ∀ k < 7, (127 : Nat).testBit k = true := by decide
      exact this k hk
    simp [this]
  · have : m.testBit k = false := by
      apply Nat.testBit_lt_two_pow
      calc m < 128 := hm
        _ = 2 ^ 7 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    simp [this]

theorem popcount_and_lt {m s : Nat} (hm : m < 128) (hne : m &&& s ≠ m) :
    popcount (m &&& s) < popcount m := by
  rw [and_eq_and127 hm] at hne ⊢
  exact (popcount_and_all m hm _ (Nat.lt_of_le_of_lt Nat.and_le_right (by decide))).2 hne

theorem rev_and (w H : Nat) (D : Array Nat) (i : Nat) :
    rev w H D i = D[i]! &&& (sup w H D i 0 &&& sup w H D i 1 &&& sup w H D i 2 &&& sup w H D i 3) := by
  simp only [rev, Nat.and_assoc]

theorem sum_map_update (f g : Nat → Nat) (N i : Nat) (hi : i < N) (h : ∀ j, j ≠ i → f j = g j) :
    ((List.range N).map g).sum + f i = ((List.range N).map f).sum + g i := by
  induction N with
  | zero => omega
  | succ N ih =>
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    by_cases e : i = N
    · subst e
      have : ((List.range i).map g).sum = ((List.range i).map f).sum := by
        congr 1; apply List.map_congr_left; intro j hj
        exact (h j (by have := List.mem_range.mp hj; omega)).symm
      omega
    · have := ih (by omega)
      rw [h N (Ne.symm e)]
      omega

theorem small_set! {D : Array Nat} (hD : Small D) {i v : Nat} (hv : v < 128) :
    Small (D.set! i v) := by
  unfold Small at *
  intro j; rw [get!_set!]; split
  · exact hv
  · exact hD j

/-- With enough fuel, and every unstable cell on the stack, `propagate` ends with every cell
stable. -/
theorem propagate_fix {w H : Nat} :
    ∀ fuel D st, D.size = w * H → Small D → (∀ i < D.size, i ∉ st → Stable w H D i) →
      potential D st < fuel →
      ∀ D', propagate w H false fuel D st = some D' → ∀ i < D'.size, Stable w H D' i := by
  intro fuel
  induction fuel with
  | zero => intro D st _ _ _ hp; simp at hp
  | succ fuel ih =>
    intro D st hN hD hinv hp D' e
    cases hb : st.back? with
    | none =>
      rw [propagate_none hb] at e; cases e
      have : st = #[] := Array.back?_eq_none_iff.mp hb
      intro i hi; exact hinv i hi (by simp [this])
    | some i =>
      obtain ⟨ys, hys⟩ := Array.back?_eq_some_iff.mp hb
      have hpop : st.pop = ys := by rw [hys]; simp
      have hsz : st.size = ys.size + 1 := by rw [hys]; simp
      rcases propagate_cases (fuel := fuel) (stop := false) (D := D) hb with
        ⟨hc, e'⟩ | ⟨_, h, _, _⟩ | ⟨hc, _, e'⟩
      · -- no change
        rw [e', hpop] at e
        refine ih D ys hN hD (fun j hj hm => ?_) ?_ D' e
        · by_cases eji : j = i
          · subst eji; exact hc
          · apply hinv j hj
            rw [hys]; simp only [Array.mem_push]
            rintro (h | h)
            · exact hm h
            · exact eji h
        · unfold potential at hp ⊢; omega
      · simp at h
      · -- a change
        rw [e', hpop] at e
        have hi : i < D.size := by
          refine Classical.byContradiction fun hi => ?_
          have : D[i]! = 0 := getElem!_neg D i hi
          exact hc (by rw [this, rev_eq_zero_of_get this])
        have hiN : i < w * H := hN ▸ hi
        have hle : rev w H D i ≤ D[i]! := by rw [rev_and]; exact Nat.and_le_left
        have hm' : rev w H D i < 128 := Nat.lt_of_le_of_lt hle (hD i)
        have hget : ∀ x, x ≠ i → (D.set! i (rev w H D i))[x]! = D[x]! := by
          intro x hx; rw [get!_set!, if_neg (by omega)]
        have hgeti : (D.set! i (rev w H D i))[i]! = rev w H D i := by
          rw [get!_set!, if_pos ⟨rfl, hi⟩]
        have hS : ∀ d < 4, sup w H (D.set! i (rev w H D i)) i d = sup w H D i d := by
          intro d hd; unfold sup; split
          · rfl
          · rename_i x ex; rw [hget x (nbr_ne hiN hd ex)]
        refine ih _ _ (by rw [Array.size_set!]; exact hN) (small_set! hD hm') ?_ ?_ D' e
        · intro j hj hm
          rw [Array.size_set!] at hj
          rw [mem_pushNbrs] at hm
          by_cases eji : j = i
          · subst eji
            unfold Stable
            rw [rev_and, hS 0 (by omega), hS 1 (by omega), hS 2 (by omega), hS 3 (by omega),
              hgeti, rev_and, Nat.and_assoc, Nat.and_self]
          · have hjN : j < w * H := hN ▸ hj
            have hjst : j ∉ st := by
              rw [hys]; simp only [Array.mem_push]
              rintro (h | h)
              · exact hm (Or.inl h)
              · exact eji h
            have hs := hinv j hj hjst
            unfold Stable at hs ⊢
            rw [hget j eji, rev_congr (D := D) (fun x hx => by
              rcases hx with rfl | ⟨d, hd, ex⟩
              · exact hget x eji
              · apply hget x
                rintro rfl
                exact hm (Or.inr ⟨d ^^^ 1, xor1_lt hd, nbr_symm hjN hd ex⟩)), hs]
        · have hlt : popcount (rev w H D i) < popcount D[i]! := by
            rw [rev_and]; rw [rev_and] at hc; exact popcount_and_lt (hD i) hc
          have hsum := sum_map_update (fun x => popcount (D.set! i (rev w H D i))[x]!)
            (fun x => popcount D[x]!) D.size i hi (fun x hx => by simp only [hget x hx])
          simp only [hgeti] at hsum
          have hps := size_pushNbrs_le w H i ys
          unfold potential at hp ⊢
          rw [Array.size_set!]
          omega

end Aoc.Y2026.Day09.Proofs

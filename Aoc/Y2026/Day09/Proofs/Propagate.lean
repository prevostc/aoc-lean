import Aoc.Y2026.Day09.Proofs.Grid

/-! # Propagation

`propagate` never drops a bit of a consistent `T ⊑ D` (`propagate_sound`), and, with enough fuel and
every unstable cell on the stack, ends with every cell stable (`propagate_fix`). -/

namespace Aoc.Y2026.Day09.Proofs
open Aoc.Y2026.Day09

set_option linter.deprecated false

theorem get!_set! {α : Type} [Inhabited α] (D : Array α) (i j : Nat) (v : α) :
    (D.set! i v)[j]! = if i = j ∧ i < D.size then v else D[j]! := by
  rw [Array.set!_eq_setIfInBounds]
  by_cases hj : j < D.size
  · rw [getElem!_pos (D.setIfInBounds i v) j (by simpa using hj), getElem!_pos D j hj,
      Array.getElem_setIfInBounds hj]
    by_cases e : i = j
    · subst e; simp [hj]
    · simp [e]
  · rw [getElem!_neg (D.setIfInBounds i v) j (by simpa using hj), getElem!_neg D j hj]
    split
    · omega
    · rfl

theorem testBit_get!_lt {D : Array Nat} {j k : Nat} (h : D[j]!.testBit k = true) : j < D.size := by
  refine Classical.byContradiction fun hj => ?_
  rw [getElem!_neg D j hj] at h
  simp at h

theorem xor1_lt {d : Nat} (hd : d < 4) : d ^^^ 1 < 4 := by
  have : ∀ d < 4, d ^^^ 1 < 4 := by decide
  exact this d hd

theorem xor1_xor1 {d : Nat} (hd : d < 4) : d ^^^ 1 ^^^ 1 = d := by
  have : ∀ d < 4, d ^^^ 1 ^^^ 1 = d := by decide
  exact this d hd

/-- Tile `k` at cell `i` agrees, in direction `d`, with something still possible there. -/
def Supported (w H : Nat) (D : Array Nat) (i k d : Nat) : Prop :=
  match nbr w H i d with
  | none => compat k d 6 = true
  | some j => ∃ t < 7, D[j]!.testBit t = true ∧ compat k d t = true

/-- Every bit is supported in every direction. -/
def Cons (w H : Nat) (D : Array Nat) : Prop :=
  ∀ i < D.size, ∀ k < 7, D[i]!.testBit k = true → ∀ d < 4, Supported w H D i k d

/-- `T ⊑ D`, on the bits 0–6. -/
def Sub (T D : Array Nat) : Prop :=
  T.size = D.size ∧ ∀ i < D.size, ∀ k < 7, T[i]!.testBit k = true → D[i]!.testBit k = true

def rev (w H : Nat) (D : Array Nat) (i : Nat) : Nat :=
  D[i]! &&& sup w H D i 0 &&& sup w H D i 1 &&& sup w H D i 2 &&& sup w H D i 3

theorem sup_testBit {w H : Nat} {D : Array Nat} {i k d : Nat} (hd : d < 4) (hk : k < 7) :
    (sup w H D i d).testBit k = true ↔ Supported w H D i k d := by
  have h64 : ∀ t < 7, (64 : Nat).testBit t = true → t = 6 := by decide
  unfold sup Supported
  rcases e : nbr w H i d with _ | j
  · simp only
    rw [suppTab_get hd (by decide), suppFn_testBit hd hk]
    constructor
    · rintro ⟨t, ht, h1, h2⟩
      cases h64 t ht h1; exact h2
    · intro h2; exact ⟨6, by decide, by decide, h2⟩
  · simp only
    rw [suppTab_get hd (Nat.lt_of_le_of_lt Nat.and_le_right (by decide)), suppFn_testBit hd hk]
    constructor
    · rintro ⟨t, ht, h1, h2⟩; exact ⟨t, ht, by rwa [testBit_and127 ht] at h1, h2⟩
    · rintro ⟨t, ht, h1, h2⟩; exact ⟨t, ht, by rwa [testBit_and127 ht], h2⟩

theorem forall_lt4 {P : Nat → Prop} : (∀ d < 4, P d) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
  constructor
  · intro h; exact ⟨h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega)⟩
  · rintro ⟨h0, h1, h2, h3⟩ d hd
    obtain _ | _ | _ | _ | d := d <;> first | assumption | omega

theorem rev_testBit {w H : Nat} {D : Array Nat} {i k : Nat} (hk : k < 7) :
    (rev w H D i).testBit k = true ↔ D[i]!.testBit k = true ∧ ∀ d < 4, Supported w H D i k d := by
  simp only [rev, Nat.testBit_and, Bool.and_eq_true, forall_lt4]
  rw [sup_testBit (by omega) hk, sup_testBit (by omega) hk, sup_testBit (by omega) hk,
    sup_testBit (by omega) hk]
  constructor
  · rintro ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩; exact ⟨a, b, c, d, e⟩
  · rintro ⟨a, b, c, d, e⟩; exact ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩

theorem supported_mono {w H : Nat} {T D : Array Nat} (hs : Sub T D) {i k d : Nat}
    (hsu : Supported w H T i k d) : Supported w H D i k d := by
  unfold Supported at *
  rcases e : nbr w H i d with _ | j <;> simp only [e] at hsu ⊢
  · exact hsu
  · obtain ⟨t, ht, h1, h2⟩ := hsu
    have hj : j < T.size := testBit_get!_lt h1
    exact ⟨t, ht, hs.2 j (hs.1 ▸ hj) t ht h1, h2⟩

theorem rev_eq_zero_of_get {w H : Nat} {D : Array Nat} {i : Nat} (hi : D[i]! = 0) :
    rev w H D i = 0 := by
  simp [rev, hi]

/-! ## One step -/

theorem propagate_none {w H stop fuel} {D st : Array Nat} (hb : st.back? = none) :
    propagate w H stop (fuel + 1) D st = some D := by
  simp only [propagate, hb]

theorem propagate_same {w H stop fuel} {D st : Array Nat} {i} (hb : st.back? = some i)
    (hc : rev w H D i = D[i]!) :
    propagate w H stop (fuel + 1) D st = propagate w H stop fuel D st.pop := by
  simp only [propagate, hb]
  rw [if_pos (by simp only [beq_iff_eq]; exact hc)]

theorem propagate_empty {w H fuel} {D st : Array Nat} {i} (hb : st.back? = some i)
    (hc : rev w H D i ≠ D[i]!) (hz : rev w H D i = 0) :
    propagate w H true (fuel + 1) D st = none := by
  simp only [propagate, hb]
  rw [if_neg (by simp only [beq_iff_eq]; exact hc),
    if_pos (by simp only [Bool.true_and, beq_iff_eq]; exact hz)]

theorem propagate_change {w H stop fuel} {D st : Array Nat} {i} (hb : st.back? = some i)
    (hc : rev w H D i ≠ D[i]!) (hz : ¬(stop = true ∧ rev w H D i = 0)) :
    propagate w H stop (fuel + 1) D st =
      propagate w H stop fuel (D.set! i (rev w H D i)) (pushNbrs w H i st.pop) := by
  simp only [propagate, hb]
  rw [if_neg (by simp only [beq_iff_eq]; exact hc),
    if_neg (by simp only [Bool.and_eq_true, beq_iff_eq]; exact hz)]
  rfl

/-- The three cases of a step. -/
theorem propagate_cases {w H stop fuel} {D st : Array Nat} {i} (hb : st.back? = some i) :
    (rev w H D i = D[i]! ∧
      propagate w H stop (fuel + 1) D st = propagate w H stop fuel D st.pop) ∨
    (rev w H D i ≠ D[i]! ∧ stop = true ∧ rev w H D i = 0 ∧
      propagate w H stop (fuel + 1) D st = none) ∨
    (rev w H D i ≠ D[i]! ∧ ¬(stop = true ∧ rev w H D i = 0) ∧
      propagate w H stop (fuel + 1) D st =
        propagate w H stop fuel (D.set! i (rev w H D i)) (pushNbrs w H i st.pop)) := by
  by_cases hc : rev w H D i = D[i]!
  · exact Or.inl ⟨hc, propagate_same hb hc⟩
  · by_cases hz : stop = true ∧ rev w H D i = 0
    · obtain ⟨rfl, hz⟩ := hz
      exact Or.inr (Or.inl ⟨hc, rfl, hz, propagate_empty hb hc hz⟩)
    · exact Or.inr (Or.inr ⟨hc, hz, propagate_change hb hc hz⟩)

/-! ## Soundness -/

/-- `propagate` keeps every bit of a consistent `T ⊑ D`; it fails only if some tile of `T` is empty. -/
theorem propagate_sound {w H : Nat} {T : Array Nat} (hT : Cons w H T) {stop : Bool} :
    ∀ fuel D st, Sub T D →
      (∀ D', propagate w H stop fuel D st = some D' → Sub T D') ∧
      (propagate w H stop fuel D st = none → ∃ i < T.size, ∀ k < 7, T[i]!.testBit k = false) := by
  intro fuel
  induction fuel with
  | zero => intro D st hs; simp only [propagate]; exact ⟨fun D' e => by cases e; exact hs, by simp⟩
  | succ fuel ih =>
    intro D st hs
    cases hb : st.back? with
    | none => rw [propagate_none hb]; exact ⟨fun D' e => by cases e; exact hs, by simp⟩
    | some i =>
      -- the bits of `T` at `i` survive the revision
      have keep : ∀ k < 7, T[i]!.testBit k = true → (rev w H D i).testBit k = true := by
        intro k hk hb
        have hi : i < T.size := testBit_get!_lt hb
        rw [rev_testBit hk]
        exact ⟨hs.2 i (hs.1 ▸ hi) k hk hb, fun d hd =>
          supported_mono hs (hT i hi k hk hb d hd)⟩
      rcases propagate_cases (fuel := fuel) (stop := stop) hb with
        ⟨_, e⟩ | ⟨hc, _, hz, e⟩ | ⟨_, _, e⟩
      · rw [e]; exact ih D _ hs
      · rw [e]
        refine ⟨fun D' e => by simp at e, fun _ => ?_⟩
        by_cases hi : i < T.size
        · refine ⟨i, hi, fun k hk => ?_⟩
          cases hb' : T[i]!.testBit k
          · rfl
          · have := keep k hk hb'
            rw [hz] at this; simp at this
        · exfalso
          have : D[i]! = 0 := getElem!_neg D i (by rw [← hs.1]; exact hi)
          exact hc (by rw [this, rev_eq_zero_of_get this])
      · rw [e]
        apply ih
        refine ⟨by rw [Array.size_set!]; exact hs.1, fun j hj k hk hb => ?_⟩
        rw [Array.size_set!] at hj
        rw [get!_set!]
        split
        · rename_i e; obtain ⟨rfl, _⟩ := e; exact keep k hk hb
        · exact hs.2 j hj k hk hb

/-- `propagate` keeps the size. -/
theorem propagate_size {w H : Nat} {stop : Bool} :
    ∀ fuel D st D', propagate w H stop fuel D st = some D' → D'.size = D.size := by
  intro fuel
  induction fuel with
  | zero => intro D st D' e; simp only [propagate] at e; cases e; rfl
  | succ fuel ih =>
    intro D st D' e
    cases hb : st.back? with
    | none => rw [propagate_none hb] at e; cases e; rfl
    | some i =>
      rcases propagate_cases (fuel := fuel) (stop := stop) (D := D) hb with
        ⟨_, e'⟩ | ⟨_, _, _, e'⟩ | ⟨_, _, e'⟩ <;> rw [e'] at e
      · exact ih _ _ _ e
      · simp at e
      · rw [ih _ _ _ e, Array.size_set!]

/-- `propagate` only clears bits. -/
theorem propagate_shrink {w H : Nat} {stop : Bool} :
    ∀ fuel D st D', propagate w H stop fuel D st = some D' →
      ∀ (i k : Nat), D'[i]!.testBit k = true → D[i]!.testBit k = true := by
  intro fuel
  induction fuel with
  | zero => intro D st D' e; simp only [propagate] at e; cases e; exact fun _ _ h => h
  | succ fuel ih =>
    intro D st D' e
    cases hb : st.back? with
    | none => rw [propagate_none hb] at e; cases e; exact fun _ _ h => h
    | some i =>
      rcases propagate_cases (fuel := fuel) (stop := stop) (D := D) hb with
        ⟨_, e'⟩ | ⟨_, _, _, e'⟩ | ⟨_, _, e'⟩ <;> rw [e'] at e
      · exact ih _ _ _ e
      · simp at e
      · intro j k hb'
        have := ih _ _ _ e j k hb'
        rw [get!_set!] at this
        split at this
        · rename_i hh; obtain ⟨rfl, _⟩ := hh
          rw [rev, Nat.testBit_and, Nat.testBit_and, Nat.testBit_and, Nat.testBit_and] at this
          simp only [Bool.and_eq_true] at this
          exact this.1.1.1.1
        · exact this

end Aoc.Y2026.Day09.Proofs

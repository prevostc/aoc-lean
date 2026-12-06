import Aoc.Y2026.Day06.Proofs.Defs

/-! The layouts of `Spec.lean`, restated, and the grid model they give: `g c r` is the light at
column `c` and row `r`. -/

namespace Aoc.Y2026.Day06.Proofs

def At (rows : List (List Nat)) (left top : Int) (i : Nat) (x y : Int) : Prop :=
  ∃ c r : Nat, (∃ row, rows[r]? = some row ∧ row[c]? = some i) ∧ x = left + c ∧ y = top + r

abbrev At0 (rows : List (List Nat)) := At rows 0 0

structure Layout (lines : List Line) (rows : List (List Nat)) : Prop where
  square : ∀ row ∈ rows, row.length = rows.length
  lights : ∀ i, Light lines i ↔ i ∈ rows.flatten
  once : rows.flatten.Nodup
  wires : ∀ i j x y x' y', At0 rows i x y → At0 rows j x' y' →
    (Linked lines i j ↔ (x - x').natAbs + (y - y').natAbs = 1)

/-- The light at column `c`, row `r`. -/
def cell (rows : List (List Nat)) (c r : Nat) : Nat := ((rows[r]?).bind (·[c]?)).getD 0

theorem cell_spec {rows : List (List Nat)} (sq : ∀ row ∈ rows, row.length = rows.length)
    {c r : Nat} (hc : c < rows.length) (hr : r < rows.length) :
    ∃ row, rows[r]? = some row ∧ row[c]? = some (cell rows c r) := by
  have hrow : (rows[r]'hr).length = rows.length := sq _ (List.getElem_mem hr)
  refine ⟨rows[r], List.getElem?_eq_getElem hr, ?_⟩
  rw [List.getElem?_eq_getElem (by omega)]
  simp [cell, List.getElem?_eq_getElem hr, List.getElem?_eq_getElem (show c < (rows[r]).length by omega)]

theorem cell_eq {rows : List (List Nat)} {c r i : Nat} {row : List Nat}
    (h1 : rows[r]? = some row) (h2 : row[c]? = some i) : cell rows c r = i := by
  simp [cell, h1, h2]

structure Model (lines : List Line) (N : Nat) (g : Nat → Nat → Nat) : Prop where
  lights : ∀ i, Light lines i ↔ ∃ c r, c < N ∧ r < N ∧ g c r = i
  inj : ∀ c r c' r', c < N → r < N → c' < N → r' < N → g c r = g c' r' → c = c' ∧ r = r'
  wires : ∀ c r c' r', c < N → r < N → c' < N → r' < N →
    (Linked lines (g c r) (g c' r') ↔ ((c : Int) - c').natAbs + ((r : Int) - r').natAbs = 1)

theorem at_iff {rows : List (List Nat)} (sq : ∀ row ∈ rows, row.length = rows.length)
    {left top : Int} {i : Nat} {x y : Int} :
    At rows left top i x y ↔
      ∃ c r, c < rows.length ∧ r < rows.length ∧ cell rows c r = i ∧ x = left + c ∧ y = top + r := by
  constructor
  · rintro ⟨c, r, ⟨row, h1, h2⟩, hx, hy⟩
    have hr : r < rows.length := (List.getElem?_eq_some_iff.1 h1).1
    have hrow : row.length = rows.length := sq row (List.mem_of_getElem? h1)
    have hc : c < rows.length := hrow ▸ (List.getElem?_eq_some_iff.1 h2).1
    exact ⟨c, r, hc, hr, cell_eq h1 h2, hx, hy⟩
  · rintro ⟨c, r, hc, hr, hi, hx, hy⟩
    obtain ⟨row, h1, h2⟩ := cell_spec sq hc hr
    exact ⟨c, r, ⟨row, h1, hi ▸ h2⟩, hx, hy⟩

theorem Layout.model {lines : List Line} {rows : List (List Nat)} (L : Layout lines rows) :
    Model lines rows.length (cell rows) where
  lights i := by
    rw [L.lights i, List.mem_flatten]
    constructor
    · rintro ⟨row, hrow, hi⟩
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hrow
      obtain ⟨c, hc, hci⟩ := List.getElem_of_mem hi
      have hc' : c < rows.length := (L.square _ hrow) ▸ hc
      refine ⟨c, r, hc', hr, ?_⟩
      exact cell_eq (List.getElem?_eq_getElem hr) (by rw [List.getElem?_eq_getElem hc, hci])
    · rintro ⟨c, r, hc, hr, rfl⟩
      obtain ⟨row, h1, h2⟩ := cell_spec L.square hc hr
      exact ⟨row, List.mem_of_getElem? h1, List.mem_of_getElem? h2⟩
  inj c r c' r' hc hr hc' hr' h := by
    obtain ⟨row, h1, h2⟩ := cell_spec L.square hc hr
    obtain ⟨row', h1', h2'⟩ := cell_spec L.square hc' hr'
    rw [h] at h2
    have hnd := List.pairwise_flatten.1 L.once
    have disj : ∀ (r r' : Nat) (row row' : List Nat), r < r' → rows[r]? = some row →
        rows[r']? = some row' → ∀ x, x ∈ row → x ∈ row' → False := by
      intro r r' row row' hlt e e' x hx hx'
      have hr' : r' < rows.length := (List.getElem?_eq_some_iff.1 e').1
      have hr : r < rows.length := by omega
      have := (List.pairwise_iff_getElem.1 hnd.2) r r' hr hr' hlt
      rw [List.getElem?_eq_getElem hr] at e
      rw [List.getElem?_eq_getElem hr'] at e'
      cases e; cases e'
      exact this x hx x hx' rfl
    have key : r = r' := by
      rcases Nat.lt_trichotomy r r' with hlt | heq | hlt
      · exact (disj r r' row row' hlt h1 h1' _ (List.mem_of_getElem? h2) (List.mem_of_getElem? h2')).elim
      · exact heq
      · exact (disj r' r row' row hlt h1' h1 _ (List.mem_of_getElem? h2') (List.mem_of_getElem? h2)).elim
    subst key
    cases h1.symm.trans h1'
    have hrow := hnd.1 row (List.mem_of_getElem? h1)
    have a1 := List.getElem?_eq_some_iff.1 h2
    have a2 := List.getElem?_eq_some_iff.1 h2'
    refine ⟨?_, rfl⟩
    have hv : row[c]'a1.1 = row[c']'a2.1 := a1.2.trans a2.2.symm
    rcases Nat.lt_trichotomy c c' with hlt | heq | hlt
    · exact ((List.pairwise_iff_getElem.1 hrow) c c' a1.1 a2.1 hlt hv).elim
    · exact heq
    · exact ((List.pairwise_iff_getElem.1 hrow) c' c a2.1 a1.1 hlt hv.symm).elim
  wires c r c' r' hc hr hc' hr' := by
    exact L.wires _ _ _ _ _ _ ((at_iff L.square).2 ⟨c, r, hc, hr, rfl, by simp, by simp⟩)
      ((at_iff L.square).2 ⟨c', r', hc', hr', rfl, by simp, by simp⟩)

end Aoc.Y2026.Day06.Proofs

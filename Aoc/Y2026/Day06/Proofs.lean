import Aoc.Y2026.Day06.Proofs.Parse
import Aoc.Y2026.Day06.Proofs.Locate

/-! The proofs behind `Spec.lean`. Nothing to read here unless you are curious: the
statements worth reading are in that file; the two last theorems below are their unfolded
form.

* `Proofs/Parse.lean`: `parse` reads the lights and the wires of the manual.
* `Proofs/Bfs.lean`: the breadth-first search finds the distances.
* `Proofs/Model.lean`, `Proofs/Degree.lean`: a layout is a grid of lights; the corners are the
  lights with two neighbours.
* `Proofs/Scans.lean`, `Proofs/Frame.lean`: the searches for the corners and the middle.
* `Proofs/Parts.lean`, `Proofs/Locate.lean`: the middle, and the turn that puts the lights
  where the puzzle has them. -/

namespace Aoc.Y2026.Day06.Proofs
open Aoc.Y2026.Day06

theorem flatten_length (n : Nat) : ∀ l : List (List Nat), (∀ row ∈ l, row.length = n) →
    l.flatten.length = l.length * n
  | [], _ => by simp
  | row :: l, h => by
    rw [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul,
      h row (List.mem_cons_self), flatten_length n l (fun r hr => h r (List.mem_cons_of_mem _ hr))]
    omega

/-- There are as many lights as ids below `adj.size`, at most. -/
theorem layout_size {lines : List Line} {rows : List (List Nat)} {adj : Array (Array Nat)}
    (L : Layout lines rows) (A : Adj lines adj) : rows.length * rows.length ≤ adj.size := by
  have h := L.once.length_le_of_subset (l₂ := List.range adj.size)
    (fun i hi => List.mem_range.2 (A.size i ((L.lights i).2 hi)))
  rwa [flatten_length rows.length rows L.square, List.length_range] at h

/-- All the layouts have the same side. -/
theorem layout_length_eq {lines : List Line} {rows rows' : List (List Nat)}
    (L : Layout lines rows) (L' : Layout lines rows') : rows.length = rows'.length := by
  have p : rows.flatten.Perm rows'.flatten :=
    (List.perm_ext_iff_of_nodup L.once L'.once).2 fun i => by rw [← L.lights, ← L'.lights]
  have := p.length_eq
  rw [flatten_length rows.length rows L.square, flatten_length rows'.length rows' L'.square] at this
  exact Nat.mul_self_inj.1 this

/-- A grid with an odd side and some wires has a side of at least 3. -/
theorem layout_three_le {lines : List Line} {rows : List (List Nat)} (L : Layout lines rows)
    (hne : ∀ l ∈ lines, l.2 ≠ []) (hodd : rows.length % 2 = 1) : 3 ≤ rows.length := by
  refine Decidable.byContradiction fun hlt => ?_
  have h1 : rows.length = 1 := by omega
  have M := L.model
  have hl : Light lines (cell rows 0 0) := (M.lights _).2 ⟨0, 0, by omega, by omega, rfl⟩
  obtain ⟨a, bs, hm, _⟩ := hl
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ (hne _ hm)
  have la : Light lines a := ⟨a, bs, hm, Or.inl rfl⟩
  have lb : Light lines b := ⟨a, bs, hm, Or.inr hb⟩
  obtain ⟨c, r, hc, hr, rfl⟩ := (M.lights a).1 la
  obtain ⟨c', r', hc', hr', rfl⟩ := (M.lights b).1 lb
  have := (M.wires c r c' r' hc hr hc' hr').1 ⟨_, bs, hm, Or.inl ⟨rfl, hb⟩⟩
  omega

/-- A light has a neighbour. -/
theorem adj_ne_of_light {lines : List Line} {adj : Array (Array Nat)} (A : Adj lines adj)
    (hne : ∀ l ∈ lines, l.2 ≠ []) {i : Nat} (hl : Light lines i) :
    (adj[i]! : Array Nat).size ≠ 0 := by
  obtain ⟨a, bs, hm, h | h⟩ := hl
  · obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ (hne _ hm)
    have := List.length_pos_of_mem ((A.mem i b).2 ⟨a, bs, hm, Or.inl ⟨h.symm, hb⟩⟩)
    rw [Array.length_toList] at this
    omega
  · have := List.length_pos_of_mem ((A.mem i a).2 ⟨a, bs, hm, Or.inr ⟨rfl, h⟩⟩)
    rw [Array.length_toList] at this
    omega

/-- The unfolded form of `Spec.part1_correct`. -/
theorem part1_ok (input : String) (lines : List Line)
    (h : input = "\n".intercalate (lines.map Line.label) ∨
         input = "\n".intercalate (lines.map Line.label) ++ "\n")
    (hne : ∀ l ∈ lines, l.2 ≠ [])
    (rows0 : List (List Nat)) (L0 : Layout lines rows0) (h0 : rows0.length % 2 = 1) :
    ∀ rows, Layout lines rows → At0 rows (part1 input) (rows.length / 2) (rows.length / 2) := by
  intro rows L
  have A := parse_adj input lines h hne
  have hN : rows.length = rows0.length := layout_length_eq L L0
  have h3 := layout_three_le L0 hne h0
  obtain ⟨f, hf, hm⟩ := middle_spec L.model A (by omega) (layout_size L A) (by omega)
  have e : part1 input = cell rows (rows.length / 2) (rows.length / 2) := by
    unfold part1
    dsimp only
    rw [hf]
    exact hm
  rw [e]
  have hk : rows.length / 2 < rows.length := by omega
  exact (at_iff L.square).2 ⟨_, _, hk, hk, rfl, by simp, by simp⟩

/-- The unfolded form of `Spec.part2_correct`. -/
theorem part2_ok (input : String) (lines : List Line)
    (h : input = "\n".intercalate (lines.map Line.label) ∨
         input = "\n".intercalate (lines.map Line.label) ++ "\n")
    (hne : ∀ l ∈ lines, l.2 ≠ [])
    (rows0 : List (List Nat)) (L0 : Layout lines rows0) (h0 : rows0.length % 2 = 1) :
    Light lines 2026 → ∀ rows left top, Layout lines rows →
      At rows left top 1 47 30 → At rows left top 2 29 59 → At rows left top 3 56 35 →
      ∃ x y, At rows left top 2026 x y ∧ part2 input = s!"{x},{y}" := by
  intro hl rows left top L a1 a2 a3
  have A := parse_adj input lines h hne
  have hN : rows.length = rows0.length := layout_length_eq L L0
  have h3 := layout_three_le L0 hne h0
  have M := L.model
  have hsize := layout_size L A
  obtain ⟨c1, r1, hc1, hr1, hg1, he1, he1'⟩ := (at_iff L.square).1 a1
  obtain ⟨c2, r2, hc2, hr2, hg2, he2, he2'⟩ := (at_iff L.square).1 a2
  obtain ⟨c3, r3, hc3, hr3, hg3, he3, he3'⟩ := (at_iff L.square).1 a3
  obtain ⟨cq, rq, hcq, hrq, hgq⟩ := (M.lights 2026).1 hl
  obtain ⟨f, ca, ra, cb, rb, hf, hca, hra, hcb, hrb, hcA, hrA, hcB, hrB, hd, hfa, hfb, hside,
    hdA, hdB⟩ := frame_spec M A (by omega) hsize
  obtain ⟨u, w, hmem, P⟩ := orient (by omega) hca hra hcb hrb hcA hrA hcB hrB hd
  have hlt : ∀ c r, c < rows.length → r < rows.length → cell rows c r < (parse input).size :=
    fun c r hc hr => A.size _ ((M.lights _).2 ⟨c, r, hc, hr, rfl⟩)
  -- the light at `c, r` is where the frame says
  have hat : ∀ c r, c < rows.length → r < rows.length →
      (c : Int) - ca = ((f.dA[cell rows c r]! : Int) - f.dB[cell rows c r]! + f.dA[f.b]!) / 2 * u.1 +
        ((f.dA[cell rows c r]! : Int) + f.dB[cell rows c r]! - f.dA[f.b]!) / 2 * w.1 ∧
      (r : Int) - ra = ((f.dA[cell rows c r]! : Int) - f.dB[cell rows c r]! + f.dA[f.b]!) / 2 * u.2 +
        ((f.dA[cell rows c r]! : Int) + f.dB[cell rows c r]! - f.dA[f.b]!) / 2 * w.2 := by
    intro c r hc hr
    refine P c r _ _ (f.dA[f.b]! : Int) hc hr ?_ ?_ (by omega)
    · rw [hdA _ (hlt c r hc hr), Dm_cell M hc hr]
    · rw [hdB _ (hlt c r hc hr), Dm_cell M hc hr]
  have place : ∀ c r, c < rows.length → r < rows.length → ∀ k, cell rows c r = k →
      f.place (47, 30) u w k = ((left + c : Int), (top + r : Int)) := by
    intro c r hc hr k hk
    subst hk
    have e1 := hat c r hc hr
    have e2 := hat c1 r1 hc1 hr1
    rw [hg1] at e2
    obtain ⟨e1a, e1b⟩ := e1
    obtain ⟨e2a, e2b⟩ := e2
    simp only [turns, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (simp only [Frame.place, Frame.s, Frame.t, Prod.mk.injEq]
     dsimp only at e1a e1b e2a e2b ⊢
     omega)
  have hmem' : (u, w) ∈ turns := hmem
  have h2 : f.place (47, 30) u w 2 = (29, 59) := by
    rw [place c2 r2 hc2 hr2 2 hg2]; simp only [Prod.mk.injEq]; omega
  have h3' : f.place (47, 30) u w 3 = (56, 35) := by
    rw [place c3 r3 hc3 hr3 3 hg3]; simp only [Prod.mk.injEq]; omega
  have hs := A.size 2026 hl
  have hn := adj_ne_of_light A hne hl
  have hne2026 : ((parse input)[2026]?.getD #[]).isEmpty = false := by
    rw [getElem!_pos (parse input) 2026 hs] at hn
    rw [getElem?_pos (parse input) 2026 hs]
    simp only [Option.getD_some, Array.isEmpty]
    simp only [decide_eq_false_iff_not]
    omega
  have e : part2 input = locate f (47, 30) (29, 59) (56, 35) 2026 := by
    unfold part2
    dsimp only
    rw [hf]
    dsimp only
    simp only [hne2026]
    rfl
  refine ⟨left + cq, top + rq, (at_iff L.square).2 ⟨cq, rq, hcq, hrq, hgq, rfl, rfl⟩, ?_⟩
  rw [e, locate_spec f u w hmem' h2 h3' 2026, place cq rq hcq hrq 2026 hgq]

set_option hygiene false in
/-- Closes the goal of `Spec.part1_correct` from `part1_ok`: unpacks `InputSpec` (`h`) and the
layouts, which are the same structures there as here. -/
macro "from_proofs1" : tactic =>
  `(tactic| (
    obtain ⟨hp, hl, rows0, L0, h0⟩ := h
    exact ⟨fun rows L => Aoc.Y2026.Day06.Proofs.part1_ok input lines hp hl rows0
      ⟨L0.square, L0.lights, L0.once, L0.wires⟩ h0 rows ⟨L.square, L.lights, L.once, L.wires⟩⟩))

set_option hygiene false in
/-- The same for `Spec.part2_correct`, from `part2_ok`. -/
macro "from_proofs2" : tactic =>
  `(tactic| (
    obtain ⟨hp, hl, rows0, L0, h0⟩ := h
    exact ⟨fun l23 rows left top L a1 a2 a3 => Aoc.Y2026.Day06.Proofs.part2_ok input lines hp hl
      rows0 ⟨L0.square, L0.lights, L0.once, L0.wires⟩ h0 l23 rows left top
      ⟨L.square, L.lights, L.once, L.wires⟩ a1 a2 a3⟩))

end Aoc.Y2026.Day06.Proofs

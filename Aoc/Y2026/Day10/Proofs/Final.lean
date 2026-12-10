import Aoc.Lib.Pos
import Aoc.Y2026.Day10.Proofs.Solve

/-! From the map of `Spec.lean`, with positions in the plane, to the boards of the solution, with
cells numbered row by row. `Spec.lean` imports this file, so its definitions are repeated here,
for any type of directions `D`. -/

namespace Aoc.Y2026.Day10.Proofs
open Aoc Aoc.Y2026.Day10

deriving instance ReflBEq, LawfulBEq for Aoc.Pos

/-! ## The definitions of the spec -/

structure Map where
  width : Nat
  height : Nat
  tile : Pos → Char

def Map.cells (m : Map) : List Pos :=
  (List.range m.height).flatMap fun (y : Nat) =>
    (List.range m.width).map fun (x : Nat) => ⟨x, y⟩

def Map.robots (m : Map) : List Pos := m.cells.filter (m.tile · = '@')

def Map.shelters (m : Map) : List Pos := m.cells.filter (m.tile · = 'S')

def Map.IsOpen (m : Map) (p : Pos) : Prop :=
  0 ≤ p.x ∧ p.x < m.width ∧ 0 ≤ p.y ∧ p.y < m.height ∧ m.tile p ≠ '#'

instance (m : Map) (p : Pos) : Decidable (m.IsOpen p) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

/-- One step by `o`, if possible. -/
def Map.step (m : Map) (o p : Pos) : Pos := if m.IsOpen (p + o) then p + o else p

def Map.AllSheltered (m : Map) (robots : List Pos) : Prop :=
  (∀ p ∈ robots, p ∈ m.shelters) ∧ robots.Nodup

def Map.lines (m : Map) : List String :=
  (List.range m.height).map fun (y : Nat) =>
    String.ofList ((List.range m.width).map fun (x : Nat) => m.tile ⟨x, y⟩)

section Directions
variable {D : Type} (off : D → Pos)

def Map.Reachable (m : Map) (p q : Pos) : Prop :=
  ∃ walk : List D, walk.foldl (fun p d => m.step (off d) p) p = q

structure Map.Isolated (m : Map) : Prop where
  alone : ∀ a ∈ m.robots, ∀ b ∈ m.robots, m.Reachable off a b → a = b
  has_shelter : ∀ a ∈ m.robots, ∃ s ∈ m.shelters, m.Reachable off a s
  only_one : ∀ a ∈ m.robots, ∀ s ∈ m.shelters, ∀ t ∈ m.shelters,
    m.Reachable off a s → m.Reachable off a t → s = t
  no_spare : ∀ s ∈ m.shelters, ∃ a ∈ m.robots, m.Reachable off a s

def Map.send (m : Map) (robots : List Pos) : Nat × D → List Pos
  | (n, d) => robots.modify n fun p =>
    if robots.contains (m.step (off d) p) then p else m.step (off d) p

def Map.SolvedBy (m : Map) (instructions : List (Nat × D)) : Prop :=
  m.AllSheltered (instructions.foldl (m.send off) m.robots)

def Map.broadcast (m : Map) (robots : List Pos) (d : D) : List Pos :=
  robots.map (m.step (off d))

def Map.SolvedByBroadcast (m : Map) (dirs : List D) : Prop :=
  m.AllSheltered (dirs.foldl (m.broadcast off) m.robots)

end Directions

/-- The directions, in the order of the solution: up, down, left, right. -/
def offsets : Fin 4 → Pos
  | 0 => ⟨0, -1⟩
  | 1 => ⟨0, 1⟩
  | 2 => ⟨-1, 0⟩
  | 3 => ⟨1, 0⟩

/-! ## The board of a map -/

def Map.board (m : Map) : Board := Board.ofLines m.lines

/-- The position of cell `i`. -/
def Map.pos (m : Map) (i : Nat) : Pos := ⟨(i % m.board.w : Nat), (i / m.board.w : Nat)⟩

theorem board_h (m : Map) : m.board.h = m.height := by
  simp [Map.board, Board.ofLines, Map.lines]

theorem board_w {m : Map} (h : 0 < m.height) : m.board.w = m.width := by
  obtain ⟨k, e⟩ : ∃ k, m.height = k + 1 := ⟨m.height - 1, by omega⟩
  simp [Map.board, Board.ofLines, Map.lines, e, List.range_succ_eq_map]

theorem pos_board {m : Map} {i : Nat} (h : i < m.board.size) :
    0 < m.height ∧ m.board.w = m.width ∧ 0 < m.width ∧ i < m.width * m.height := by
  have hh : 0 < m.height := by
    rcases Nat.eq_zero_or_pos m.height with e | e
    · simp [Board.size, board_h, e] at h
    · exact e
  have hw := board_w hh
  rw [Board.size, board_h, hw] at h
  refine ⟨hh, hw, ?_, h⟩
  rcases Nat.eq_zero_or_pos m.width with e | e
  · simp [e] at h
  · exact e

theorem grid (w h : Nat) :
    ((List.range h).flatMap fun (y : Nat) => (List.range w).map fun (x : Nat) => (⟨x, y⟩ : Pos))
      = (List.range (w * h)).map fun i => (⟨(i % w : Nat), (i / w : Nat)⟩ : Pos) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [List.range_succ, List.flatMap_append, ih, Nat.mul_succ, List.range_add, List.map_append,
      List.map_map]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    congr 1
    apply List.map_congr_left
    intro x hx
    have hx := List.mem_range.1 hx
    have hw : 0 < w := by omega
    have h1 : (w * h + x) % w = x := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
    have h2 : (w * h + x) / w = h := by rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hx, Nat.add_zero]
    simp only [Function.comp_apply, h1, h2]

theorem cells_eq (m : Map) : m.cells = (List.range m.board.size).map m.pos := by
  rcases Nat.eq_zero_or_pos m.height with e | e
  · simp [Map.cells, Board.size, board_h, e]
  · unfold Map.cells Map.pos Board.size
    rw [board_h, board_w e]
    exact grid _ _

theorem tile_eq {m : Map} {i : Nat} (h : i < m.board.size) : m.board.tile i = m.tile (m.pos i) := by
  have e : m.board.tiles = (m.cells.map m.tile).toArray := by
    show (m.lines.flatMap String.toList).toArray = _
    congr 1
    simp only [Map.lines, Map.cells, List.flatMap_map, List.map_flatMap, String.toList_ofList,
      List.map_map]
    rfl
  unfold Board.tile
  rw [e, cells_eq, List.map_map, Array.getD_eq_getD_getElem?]
  simp [h]

theorem pos_inj {m : Map} {i j : Nat} (e : m.pos i = m.pos j) : i = j := by
  simp only [Map.pos, Pos.mk.injEq, Int.ofNat_inj] at e
  rw [← Nat.mod_add_div i m.board.w, ← Nat.mod_add_div j m.board.w, e.1, e.2]

theorem pos_mk (m : Map) (hw : m.board.w = m.width) {x y : Nat} (hx : x < m.width) :
    m.pos (x + m.width * y) = ⟨x, y⟩ := by
  have h0 : 0 < m.width := by omega
  unfold Map.pos
  rw [hw, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.add_mul_div_left _ _ h0,
    Nat.div_eq_of_lt hx, Nat.zero_add]

/-- The neighbour on the board is the neighbour in the plane, unless that one is off the map. -/
theorem nbr_pos {m : Map} {i : Nat} (hi : i < m.board.size) (d : Fin 4) :
    let q := m.pos i + offsets d
    (m.board.nbr i d.val < m.board.size ∧ q = m.pos (m.board.nbr i d.val) ∧
        0 ≤ q.x ∧ q.x < m.width ∧ 0 ≤ q.y ∧ q.y < m.height) ∨
      (m.board.nbr i d.val = i ∧ ¬(0 ≤ q.x ∧ q.x < m.width ∧ 0 ≤ q.y ∧ q.y < m.height)) := by
  obtain ⟨hh, hw, hw0, hlt⟩ := pos_board hi
  have hx : i % m.width < m.width := Nat.mod_lt _ hw0
  have hy : i / m.width < m.height := Nat.div_lt_of_lt_mul hlt
  have e := Nat.mod_add_div i m.width
  have hsize : m.board.size = m.width * m.height := by rw [Board.size, board_h, hw]
  -- a cell given by its column and row
  have at_ : ∀ x y, x < m.width → y < m.height →
      x + m.width * y < m.board.size ∧ m.pos (x + m.width * y) = ⟨x, y⟩ := by
    intro x y hx hy
    refine ⟨?_, pos_mk m hw hx⟩
    rw [hsize]
    have : m.width * (y + 1) ≤ m.width * m.height := Nat.mul_le_mul_left _ hy
    rw [Nat.mul_add] at this
    omega
  have hp : m.pos i = ⟨(i % m.width : Nat), (i / m.width : Nat)⟩ := by rw [Map.pos, hw]
  have found : ∀ (j x y : Nat) (q : Pos), j = x + m.width * y → x < m.width → y < m.height →
      q.x = x → q.y = y →
      j < m.board.size ∧ q = m.pos j ∧ 0 ≤ q.x ∧ q.x < m.width ∧ 0 ≤ q.y ∧ q.y < m.height := by
    intro j x y q hj hx hy qx qy
    subst hj
    have a := at_ x y hx hy
    refine ⟨a.1, ?_, by omega, by omega, by omega, by omega⟩
    rw [a.2]
    cases q
    simp_all
  intro q
  have qx : q.x = (i % m.width : Nat) + (offsets d).x := by simp only [q, hp]; rfl
  have qy : q.y = (i / m.width : Nat) + (offsets d).y := by simp only [q, hp]; rfl
  match d with
  | 0 =>
    simp only [offsets] at qx qy
    simp only [Board.nbr, show ((0 : Fin 4).val) = 0 from rfl, hw]
    split
    case isTrue h =>
      have : 0 < i / m.width := Nat.div_pos h hw0
      have : m.width * (i / m.width - 1) + m.width = m.width * (i / m.width) := by
        rw [← Nat.mul_succ]
        congr 1
        omega
      exact .inl (found _ (i % m.width) (i / m.width - 1) q (by omega) hx (by omega)
        (by omega) (by omega))
    case isFalse h =>
      have : i / m.width = 0 := Nat.div_eq_of_lt (by omega)
      exact .inr ⟨rfl, by omega⟩
  | 1 =>
    simp only [offsets] at qx qy
    simp only [Board.nbr, show ((1 : Fin 4).val) = 1 from rfl, hw]
    have next : m.width * (i / m.width + 1) = m.width * (i / m.width) + m.width := Nat.mul_succ _ _
    split
    case isTrue h =>
      have : i / m.width + 1 < m.height := by
        apply Nat.lt_of_mul_lt_mul_left (a := m.width)
        omega
      exact .inl (found _ (i % m.width) (i / m.width + 1) q (by omega) hx this
        (by omega) (by omega))
    case isFalse h =>
      have : ¬i / m.width + 1 < m.height := by
        intro c
        have : m.width * (i / m.width + 1 + 1) ≤ m.width * m.height := Nat.mul_le_mul_left _ c
        rw [Nat.mul_succ] at this
        omega
      exact .inr ⟨rfl, by omega⟩
  | 2 =>
    simp only [offsets] at qx qy
    simp only [Board.nbr, show ((2 : Fin 4).val) = 2 from rfl, hw]
    split
    case isTrue h =>
      exact .inl (found _ (i % m.width - 1) (i / m.width) q (by omega) (by omega) hy
        (by omega) (by omega))
    case isFalse h => exact .inr ⟨rfl, by omega⟩
  | 3 =>
    simp only [offsets] at qx qy
    simp only [Board.nbr, show ((3 : Fin 4).val) = 3 from rfl, hw]
    split
    case isTrue h =>
      exact .inl (found _ (i % m.width + 1) (i / m.width) q (by omega) h hy
        (by omega) (by omega))
    case isFalse h => exact .inr ⟨rfl, by omega⟩

theorem step_pos {m : Map} {i : Nat} (hi : i < m.board.size) (d : Fin 4) :
    m.step (offsets d) (m.pos i) = m.pos (m.board.move i d.val) ∧
      m.board.move i d.val < m.board.size := by
  rcases nbr_pos hi d with ⟨hj, e, b⟩ | ⟨hj, out⟩
  · have t := tile_eq hj
    rw [← e] at t
    have opn : m.IsOpen (m.pos i + offsets d) ↔ m.board.tile (m.board.nbr i d.val) ≠ '#' := by
      unfold Map.IsOpen
      rw [t]
      exact ⟨fun h => h.2.2.2.2, fun h => ⟨b.1, b.2.1, b.2.2.1, b.2.2.2, h⟩⟩
    unfold Map.step Board.move
    simp only
    by_cases c : m.board.tile (m.board.nbr i d.val) = '#'
    · rw [ite_eq_right (fun h => opn.1 h c), ite_eq_left c]
      exact ⟨rfl, hi⟩
    · rw [ite_eq_left (opn.2 c), ite_eq_right c]
      exact ⟨e, hj⟩
  · have e : m.board.move i d.val = i := by
      unfold Board.move
      simp [hj]
    rw [e]
    refine ⟨?_, hi⟩
    unfold Map.step
    rw [ite_eq_right]
    intro h
    exact out ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-! ## Translating the statements -/

theorem robots_eq (m : Map) : m.robots = m.board.starts.map m.pos := by
  unfold Map.robots Board.starts
  rw [cells_eq, List.filter_map]
  congr 1
  apply List.filter_congr
  intro i hi
  simp [tile_eq (List.mem_range.1 hi)]

theorem mem_shelters (m : Map) (q : Pos) :
    q ∈ m.shelters ↔ ∃ i, i < m.board.size ∧ m.board.tile i = 'S' ∧ q = m.pos i := by
  unfold Map.shelters
  rw [cells_eq, List.mem_filter, List.mem_map]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, h⟩
    have hi := List.mem_range.1 hi
    exact ⟨i, hi, by rw [tile_eq hi]; simpa using h, rfl⟩
  · rintro ⟨i, hi, h, rfl⟩
    exact ⟨⟨i, List.mem_range.2 hi, rfl⟩, by rw [← tile_eq hi]; simpa using h⟩

theorem pos_mem_shelters {m : Map} {i : Nat} (hi : i < m.board.size) :
    m.pos i ∈ m.shelters ↔ m.board.tile i = 'S' := by
  rw [mem_shelters]
  constructor
  · rintro ⟨j, _, h, e⟩
    rwa [pos_inj e]
  · intro h
    exact ⟨i, hi, h, rfl⟩

theorem nodup_pos (m : Map) (ps : List Nat) : (ps.map m.pos).Nodup ↔ ps.Nodup := by
  rw [List.Nodup, List.pairwise_map]
  constructor
  · exact List.Pairwise.imp fun h e => h (congrArg m.pos e)
  · exact List.Pairwise.imp fun h e => h (pos_inj e)

theorem contains_pos (m : Map) (ps : List Nat) (i : Nat) :
    (ps.map m.pos).contains (m.pos i) = ps.contains i := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.mem_map]
  constructor
  · rintro ⟨j, hj, e⟩
    rwa [← pos_inj e]
  · intro h
    exact ⟨i, h, rfl⟩

theorem allSheltered_iff {m : Map} {ps : List Nat} (h : ∀ p ∈ ps, p < m.board.size) :
    m.AllSheltered (ps.map m.pos) ↔ Solved m.board ps := by
  unfold Map.AllSheltered Solved
  rw [nodup_pos]
  constructor
  · rintro ⟨s, nd⟩
    refine ⟨fun p hp => ⟨h p hp, ?_⟩, nd⟩
    exact (pos_mem_shelters (h p hp)).1 (s _ (List.mem_map.2 ⟨p, hp, rfl⟩))
  · rintro ⟨s, nd⟩
    refine ⟨fun q hq => ?_, nd⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    exact (pos_mem_shelters (h p hp)).2 (s p hp).2

section Directions
variable {D : Type} {off : D → Pos} {code : D → Fin 4}
  (hoff : ∀ d, off d = offsets (code d))
include hoff

theorem walk_pos {m : Map} (walk : List D) {i : Nat} (hi : i < m.board.size) :
    walk.foldl (fun p d => m.step (off d) p) (m.pos i)
        = m.pos (run m.board i (walk.map code)) ∧
      run m.board i (walk.map code) < m.board.size := by
  induction walk generalizing i with
  | nil => exact ⟨rfl, hi⟩
  | cons d w ih =>
    have s := step_pos hi (code d)
    rw [List.foldl_cons, hoff d, s.1]
    exact ih s.2

theorem send_pos {m : Map} {ps : List Nat} (h : ∀ p ∈ ps, p < m.board.size) (x : Nat × D) :
    m.send off (ps.map m.pos) x = (send m.board ps (x.1, code x.2)).map m.pos ∧
      ∀ p ∈ send m.board ps (x.1, code x.2), p < m.board.size := by
  obtain ⟨n, d⟩ := x
  constructor
  · simp only [Map.send, send]
    apply List.ext_getElem
    · simp
    intro k h1 h2
    have hk : k < ps.length := by simpa using h1
    have s := step_pos (h _ (List.getElem_mem hk)) (code d)
    simp only [List.getElem_modify, List.getElem_map]
    split
    · have e : m.step (off d) (m.pos ps[k]) = m.pos (m.board.move ps[k] (code d).val) := by
        rw [← s.1, ← hoff d]
      simp only [e, contains_pos]
      split <;> rfl
    · rfl
  · intro p hp
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hp
    have hk' : k < ps.length := by simpa [send] using hk
    have old := h _ (List.getElem_mem hk')
    simp only [send, List.getElem_modify]
    split
    · split
      · exact old
      · exact (step_pos old (code d)).2
    · exact old

theorem foldl_send_pos {m : Map} (is : List (Nat × D)) {ps : List Nat}
    (h : ∀ p ∈ ps, p < m.board.size) :
    is.foldl (m.send off) (ps.map m.pos)
        = ((is.map fun x => (x.1, code x.2)).foldl (send m.board) ps).map m.pos ∧
      ∀ p ∈ (is.map fun x => (x.1, code x.2)).foldl (send m.board) ps, p < m.board.size := by
  induction is generalizing ps with
  | nil => exact ⟨rfl, h⟩
  | cons x is ih =>
    have s := send_pos hoff h x
    simp only [List.foldl_cons, List.map_cons, s.1]
    exact ih s.2

theorem foldl_broadcast_pos {m : Map} (w : List D) {ps : List Nat}
    (h : ∀ p ∈ ps, p < m.board.size) :
    w.foldl (m.broadcast off) (ps.map m.pos)
        = ((w.map code).foldl (broadcast m.board) ps).map m.pos ∧
      ∀ p ∈ (w.map code).foldl (broadcast m.board) ps, p < m.board.size := by
  induction w generalizing ps with
  | nil => exact ⟨rfl, h⟩
  | cons d w ih =>
    have e : m.broadcast off (ps.map m.pos) d = (broadcast m.board ps (code d)).map m.pos := by
      unfold Map.broadcast broadcast
      rw [List.map_map, List.map_map]
      apply List.map_congr_left
      intro p hp
      simp only [Function.comp_apply, hoff d]
      exact (step_pos (h p hp) (code d)).1
    have lt : ∀ p ∈ broadcast m.board ps (code d), p < m.board.size := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact (step_pos (h q hq) (code d)).2
    simp only [List.foldl_cons, List.map_cons, e]
    exact ih lt

omit hoff in
theorem starts_lt (m : Map) : ∀ p ∈ m.board.starts, p < m.board.size :=
  fun _ hp => (free_of_start hp).1

theorem solvedBy_iff (m : Map) (is : List (Nat × D)) :
    m.SolvedBy off is
      ↔ Solved m.board ((is.map fun x => (x.1, code x.2)).foldl (send m.board) m.board.starts) := by
  have := foldl_send_pos hoff is (starts_lt m)
  unfold Map.SolvedBy
  rw [robots_eq, this.1, allSheltered_iff this.2]

theorem solvedByBroadcast_iff (m : Map) (w : List D) :
    m.SolvedByBroadcast off w
      ↔ Solved m.board ((w.map code).foldl (broadcast m.board) m.board.starts) := by
  have := foldl_broadcast_pos hoff w (starts_lt m)
  unfold Map.SolvedByBroadcast
  rw [robots_eq, this.1, allSheltered_iff this.2]

theorem fine_of_isolated {dec : Fin 4 → D} (hcd : ∀ i, code (dec i) = i) {m : Map}
    (I : m.Isolated off) : Fine m.board := by
  have robot : ∀ s ∈ m.board.starts, m.pos s ∈ m.robots := by
    intro s hs
    rw [robots_eq]
    exact List.mem_map.2 ⟨s, hs, rfl⟩
  have reach : ∀ i j, i < m.board.size →
      Reach m.board i j → m.Reachable off (m.pos i) (m.pos j) := by
    rintro i j hi ⟨w, rfl⟩
    refine ⟨w.map dec, ?_⟩
    rw [(walk_pos hoff _ hi).1, List.map_map]
    have : code ∘ dec = id := funext hcd
    rw [this, List.map_id]
  have back : ∀ i j, i < m.board.size → m.Reachable off (m.pos i) (m.pos j) →
      Reach m.board i j := by
    rintro i j hi ⟨w, e⟩
    rw [(walk_pos hoff _ hi).1] at e
    exact ⟨w.map code, pos_inj e⟩
  refine ⟨?_, ?_, ?_⟩
  · intro s hs t ht r
    have hs' := (free_of_start hs).1
    exact pos_inj (I.alone _ (robot s hs) _ (robot t ht) (reach _ _ hs' r))
  · intro s hs
    have hs' := (free_of_start hs).1
    obtain ⟨q, hq, r⟩ := I.has_shelter _ (robot s hs)
    obtain ⟨t, ht, hS, rfl⟩ := (mem_shelters m q).1 hq
    exact ⟨t, ht, hS, back _ _ hs' r⟩
  · intro s hs t u ht hu St Su rt ru
    have hs' := (free_of_start hs).1
    exact pos_inj (I.only_one _ (robot s hs) _ ((pos_mem_shelters ht).2 St)
      _ ((pos_mem_shelters hu).2 Su) (reach _ _ hs' rt) (reach _ _ hs' ru))

end Directions

/-! ## The two theorems -/

/-- A shortest word stays shortest when its letters are renamed. -/
theorem Shortest.rename {α β : Type} {works : List β → Prop} {works' : List α → Prop} {n : Nat}
    (h : Shortest works n) (f : α → β) (g : β → α) (fg : ∀ b, f (g b) = b)
    (iff : ∀ w, works' w ↔ works (w.map f)) : Shortest works' n := by
  constructor
  · obtain ⟨w, hw, hl⟩ := h.enough
    refine ⟨w.map g, (iff _).2 ?_, by simpa using hl⟩
    have : f ∘ g = id := funext fg
    rwa [List.map_map, this, List.map_id]
  · intro w hw
    simpa using h.needed _ ((iff w).1 hw)

theorem answer_eq (solve : Board → Nat) (input : String) (maps : List Map)
    (parsed : blocks input = maps.map Map.lines) :
    answer solve input = (maps.map fun m => solve m.board).foldl (· * ·) 1 := by
  unfold answer
  rw [parsed, List.foldl_map, List.foldl_map]
  rfl

theorem part2_eq (input : String) : part2 input = answer solve2 input := by
  unfold part2 answer
  simp only [List.foldl_map]
  rfl

theorem part1_ok {D : Type} (off : D → Pos) (code : D → Fin 4) (dec : Fin 4 → D)
    (hcd : ∀ i, code (dec i) = i) (hoff : ∀ d, off d = offsets (code d))
    (input : String) (maps : List Map) (parsed : blocks input = maps.map Map.lines)
    (isolated : ∀ m ∈ maps, m.Isolated off) :
    ∃ fewest : Map → Nat, (∀ m ∈ maps, Shortest (m.SolvedBy off) (fewest m)) ∧
      part1 input = (maps.map fewest).foldl (· * ·) 1 := by
  refine ⟨fun m => solve1 m.board, fun m hm => ?_, answer_eq _ _ _ parsed⟩
  have F := fine_of_isolated hoff hcd (isolated m hm)
  refine (solve1_spec F).rename (fun x => (x.1, code x.2)) (fun x => (x.1, dec x.2)) ?_
    (solvedBy_iff hoff m)
  intro x
  simp [hcd]

theorem part2_ok {D : Type} (off : D → Pos) (code : D → Fin 4) (dec : Fin 4 → D)
    (hcd : ∀ i, code (dec i) = i) (hoff : ∀ d, off d = offsets (code d))
    (input : String) (maps : List Map) (parsed : blocks input = maps.map Map.lines)
    (isolated : ∀ m ∈ maps, m.Isolated off)
    (solvable : ∀ m ∈ maps, ∃ w, m.SolvedByBroadcast off w) :
    ∃ fewest : Map → Nat, (∀ m ∈ maps, Shortest (m.SolvedByBroadcast off) (fewest m)) ∧
      part2 input = (maps.map fewest).foldl (· * ·) 1 := by
  refine ⟨fun m => solve2 m.board, fun m hm => ?_, by rw [part2_eq]; exact answer_eq _ _ _ parsed⟩
  have F := fine_of_isolated hoff hcd (isolated m hm)
  have s : ∃ w : List (Fin 4), Solved m.board (w.foldl (broadcast m.board) m.board.starts) := by
    obtain ⟨w, hw⟩ := solvable m hm
    exact ⟨w.map code, (solvedByBroadcast_iff hoff m w).1 hw⟩
  exact (solve2_spec F s).rename code dec hcd (solvedByBroadcast_iff hoff m)

end Aoc.Y2026.Day10.Proofs

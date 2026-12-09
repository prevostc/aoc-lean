import Aoc.Y2026.Day09.Proofs.SpecCopy

/-! # Reading the input

`parse` gives the board of `GParsed`, row by row: cell `i` is the tile at `posOf w i`. -/

namespace Aoc.Y2026.Day09.Proofs
open Aoc.Y2026.Day09

theorem flatMap_range_eq {α : Type} (f : Nat → Nat → α) (W : Nat) :
    ∀ H, (List.range H).flatMap (fun y => (List.range W).map (fun x => f x y)) =
      (List.range (W * H)).map (fun i => f (i % W) (i / W)) := by
  intro H
  induction H with
  | zero => simp
  | succ H ih =>
    rw [List.range_succ, List.flatMap_append, ih, Nat.mul_succ, List.range_add, List.map_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map]
    congr 1
    apply List.map_congr_left
    intro x hx
    have hx : x < W := List.mem_range.mp hx
    simp only [Function.comp]
    congr 1
    · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    · rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hx, Nat.zero_add]

theorem gcells_eq (W H : Nat) : gcells W H = (List.range (W * H)).map (posOf W) := by
  unfold gcells
  rw [flatMap_range_eq (fun x y => (⟨(x : Int), (y : Int)⟩ : Pos))]
  rfl

/-- What `parse` reads from a `GParsed` input with at least one row. -/
theorem parse_spec {input : String} {W H : Nat} {tile : Pos → Char}
    (hp : GParsed input W H tile) (hH : 0 < H) :
    (parse input).w = W ∧ (parse input).h = H ∧ (parse input).base.size = W * H ∧
      ∀ i < W * H, (parse input).base[i]! = tile (posOf W i) := by
  unfold GParsed at hp
  have hrows : (parse input).base.toList =
      (List.range (W * H)).map (fun i => tile (posOf W i)) := by
    simp only [parse, hp, List.toList_toArray, List.flatMap_map, String.toList_ofList]
    rw [flatMap_range_eq (fun x y => tile ⟨(x : Int), (y : Int)⟩)]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [parse, hp]
    obtain ⟨H', rfl⟩ : ∃ H', H = H' + 1 := ⟨H - 1, by omega⟩
    simp [List.range_succ_eq_map, String.length_ofList]
  · show ((input.splitOn "\n").filter (· ≠ "")).length = H
    rw [hp]; simp
  · rw [← Array.length_toList, hrows]; simp
  · intro i hi
    have hsz : i < (parse input).base.size := by
      rw [← Array.length_toList, hrows]; simpa using hi
    rw [getElem!_pos _ i hsz, ← Array.getElem_toList, List.getElem_of_eq hrows, List.getElem_map,
      List.getElem_range]

end Aoc.Y2026.Day09.Proofs

import Aoc.Y2026.Day09.Proofs.Tables
import Aoc.Lib.Pos

/-! Cells `i < w * h` and positions `⟨i % w, i / w⟩`. -/

namespace Aoc.Y2026.Day09.Proofs
open Aoc.Y2026.Day09

def posOf (w i : Nat) : Pos := ⟨(i % w : Nat), (i / w : Nat)⟩
def idxOf (w : Nat) (p : Pos) : Nat := p.y.toNat * w + p.x.toNat
def Inside (w h : Nat) (p : Pos) : Prop := 0 ≤ p.x ∧ p.x < w ∧ 0 ≤ p.y ∧ p.y < h

instance (w h : Nat) (p : Pos) : Decidable (Inside w h p) := by unfold Inside; infer_instance

/-- The tile next to `p` in direction `k` (0 above, 1 below, 2 left, 3 right). -/
def moveN (p : Pos) : Nat → Pos
  | 0 => ⟨p.x, p.y - 1⟩
  | 1 => ⟨p.x, p.y + 1⟩
  | 2 => ⟨p.x - 1, p.y⟩
  | _ => ⟨p.x + 1, p.y⟩

theorem inside_posOf {w h i : Nat} (hi : i < w * h) : Inside w h (posOf w i) := by
  have hw : 0 < w := Nat.pos_of_ne_zero (by rintro rfl; simp at hi)
  have h1 : i % w < w := Nat.mod_lt _ hw
  have h2 : i / w < h := Nat.div_lt_of_lt_mul hi
  simp only [Inside, posOf]
  generalize i % w = a at *
  generalize i / w = b at *
  omega

theorem idxOf_posOf {w i : Nat} : idxOf w (posOf w i) = i := by
  simp only [idxOf, posOf, Int.toNat_natCast]
  rw [Nat.mul_comm]; exact Nat.div_add_mod i w

theorem idxOf_lt {w h : Nat} {p : Pos} (hp : Inside w h p) : idxOf w p < w * h := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  simp only [idxOf]
  have : p.y.toNat < h := by omega
  have : p.x.toNat < w := by omega
  calc p.y.toNat * w + p.x.toNat < p.y.toNat * w + w := by omega
    _ = (p.y.toNat + 1) * w := by rw [Nat.succ_mul]
    _ ≤ h * w := Nat.mul_le_mul_right _ (by omega)
    _ = w * h := Nat.mul_comm _ _

theorem posOf_idxOf {w h : Nat} {p : Pos} (hp : Inside w h p) : posOf w (idxOf w p) = p := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  have hx : p.x.toNat < w := by omega
  have e1 : (p.y.toNat * w + p.x.toNat) % w = p.x.toNat := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
  have e2 : (p.y.toNat * w + p.x.toNat) / w = p.y.toNat := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hx, Nat.add_zero]
  cases p with
  | mk x y =>
    simp only [posOf, idxOf] at *
    rw [e1, e2]
    congr 1 <;> omega

theorem idxOf_inj {w h : Nat} {p q : Pos} (hp : Inside w h p) (hq : Inside w h q)
    (e : idxOf w p = idxOf w q) : p = q := by
  rw [← posOf_idxOf hp, ← posOf_idxOf hq, e]

/-- `nbr` finds the tile next to `i`, if it is on the board. -/
theorem nbr_spec {w h i k : Nat} (hi : i < w * h) (hk : k < 4) :
    nbr w h i k = (if Inside w h (moveN (posOf w i) k) then some (idxOf w (moveN (posOf w i) k))
      else none) := by
  have hw : 0 < w := Nat.pos_of_ne_zero (by rintro rfl; simp at hi)
  have h1 : i % w < w := Nat.mod_lt _ hw
  have h2 : i / w < h := Nat.div_lt_of_lt_mul hi
  have hdm : w * (i / w) + i % w = i := Nat.div_add_mod i w
  have hmul : ∀ b, w * b = b * w := fun b => Nat.mul_comm _ _
  obtain _ | _ | _ | _ | k := k
  all_goals simp only [nbr, moveN, posOf, Inside, idxOf]
  rotate_left 4
  · omega
  all_goals
    generalize ha : i % w = a at *
    generalize hb : i / w = b at *
    subst hdm
  · by_cases hy : b = 0
    · subst hy; simp
    · rw [if_neg hy, if_pos (by omega)]
      have : (((b : Int) - 1).toNat) = b - 1 := by omega
      rw [this, Int.toNat_natCast, Nat.sub_mul, Nat.one_mul]
      have : w ≤ b * w := Nat.le_mul_of_pos_left w (by omega)
      congr 1; rw [hmul]; omega
  · by_cases hy : b + 1 < h
    · rw [if_pos hy, if_pos (by omega)]
      have : (((b : Int) + 1).toNat) = b + 1 := by omega
      rw [this, Int.toNat_natCast, Nat.succ_mul]
      congr 1; rw [hmul]; omega
    · rw [if_neg hy, if_neg (by omega)]
  · by_cases hx : a = 0
    · subst hx; simp
    · rw [if_neg hx, if_pos (by omega)]
      have : (((a : Int) - 1).toNat) = a - 1 := by omega
      rw [this, Int.toNat_natCast]
      congr 1; rw [hmul]; omega
  · by_cases hx : a + 1 < w
    · rw [if_pos hx, if_pos (by omega)]
      have : (((a : Int) + 1).toNat) = a + 1 := by omega
      rw [this, Int.toNat_natCast]
      congr 1; rw [hmul]; omega
    · rw [if_neg hx, if_neg (by omega)]

end Aoc.Y2026.Day09.Proofs

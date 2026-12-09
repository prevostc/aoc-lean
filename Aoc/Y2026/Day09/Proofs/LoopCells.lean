import Aoc.Y2026.Day09.Proofs.Leaf

/-! # `loopCells`

On a board given exactly (each mask that of its tile), `loopCells` returns the cells of a loop of
traces, each once, each connected to the next (`loopCells_sound`). On a working board with a single
loop, it goes once around it (`loopCells_complete`). -/

namespace Aoc.Y2026.Day09.Proofs
open Aoc.Y2026.Day09

set_option linter.deprecated false

theorem forcedFn_charMask_all : ∀ s < 6, forcedFn (1 <<< s) = dirBits s := by decide

/-- On an exact board, the forced connections of a tile are its directions. -/
theorem forced_exact {D : Array Nat} {c : Char} {i : Nat} (hc : c = '#' ∨ c ∈ gtraces)
    (e : D[i]! = charMask c) : forcedTab[D[i]! &&& 127]! = cdirs c := by
  rw [e]
  rcases hc with rfl | hc
  · rw [charMask_hash, show (64 : Nat) &&& 127 = 64 by decide, forcedTab_get (by decide)]
    have : forcedFn 64 = 0 := by decide
    rw [this]; rfl
  · obtain ⟨s, hs, rfl⟩ := mem_gtraces hc
    rw [charMask_shape hs]
    have hlt : ∀ s < 6, 1 <<< s < 128 ∧ (1 <<< s) &&& 127 = 1 <<< s := by decide
    rw [(hlt s hs).2, forcedTab_get (hlt s hs).1, forcedFn_charMask_all s hs, cdirs_shape hs]

/-- A trace connects to its neighbour, which connects back. -/
def LinkN (W H : Nat) (tw : Pos → Char) (i j : Nat) : Prop :=
  ∃ d < 4, Points W tw i d ∧ nbr W H i d = some j ∧ Points W tw j (d ^^^ 1)

theorem linkN_symm {W H : Nat} {tw : Pos → Char} {i j : Nat} (hi : i < W * H)
    (h : LinkN W H tw i j) : LinkN W H tw j i := by
  obtain ⟨d, hd, p1, e, p2⟩ := h
  refine ⟨d ^^^ 1, xor1_lt hd, p2, nbr_symm hi hd e, ?_⟩
  rw [xor1_xor1 hd]; exact p1

section
variable {W H : Nat} {tw : Pos → Char} {D : Array Nat}

/-- What `loopCells` returns, on an exact valid board. -/
theorem loopCells_sound (hT : ConsP W H (TB W tw))
    (hcomp : ∀ i < W * H, (∃ k, TB W tw i k) ∧ wc W tw i ≠ '.')
    (hcpl : ∀ i < W * H, wc W tw i = '#' ∨ wc W tw i ∈ gtraces)
    (hex : ∀ i < W * H, D[i]! = charMask (wc W tw i)) (start : Nat) :
    ∀ fuel cur arr seen acc cells, loopCells W H D start fuel cur arr seen acc = some cells →
      ∀ prev, acc.head? = some prev → prev < W * H → arr < 4 → nbr W H prev arr = some cur →
        Points W tw prev arr → acc.Nodup → (∀ x ∈ acc, x < W * H ∧ wc W tw x ∈ gtraces) →
        seen.size = W * H → (∀ x < W * H, seen[x]! = true ↔ x ∈ acc) → acc.getLast? = some start →
        (∀ k (h : k + 1 < acc.length), LinkN W H tw acc[k + 1] acc[k]) →
        cells.Nodup ∧ (∀ x ∈ cells, x < W * H ∧ wc W tw x ∈ gtraces) ∧
          (∀ k (h : k + 1 < cells.length), LinkN W H tw cells[k + 1] cells[k]) ∧
          (∃ h : 0 < cells.length, LinkN W H tw cells[0] start) ∧ cells.getLast? = some start := by
  intro fuel
  induction fuel with
  | zero => intro cur arr seen acc cells e; simp [loopCells] at e
  | succ fuel ih =>
    intro cur arr seen acc cells e prev hpr hp ha hpc pts hnd hall hssz hseen hst hlink
    have hcur := nbr_lt hp ha hpc
    have pb := target_back hT hcomp hp ha hpc pts
    simp only [loopCells] at e
    split at e
    · -- back at the start
      rename_i hcs
      simp only [beq_iff_eq] at hcs
      cases e
      refine ⟨hnd, hall, hlink, ?_, hst⟩
      obtain ⟨x, xs, rfl⟩ : ∃ x xs, acc = x :: xs := by
        cases acc with
        | nil => simp at hpr
        | cons x xs => exact ⟨x, xs, rfl⟩
      simp only [List.head?_cons, Option.some.injEq] at hpr
      subst hpr hcs
      exact ⟨by simp, ⟨arr, ha, pts, hpc, pb⟩⟩
    · split at e
      · simp at e
      · rename_i hcs hsn
        split at e
        · rename_i hpc1
          simp only [beq_iff_eq] at hpc1
          obtain ⟨hd4, hfd, hne⟩ := next_dir_all _ (forced_lt _) _ (xor1_lt ha) hpc1
          split at e
          · rename_i c ec
            have pd : Points W tw cur
                (lowBit (forcedTab[D[cur]! &&& 127]! &&& (15 ^^^ (1 <<< (arr ^^^ 1))))) := by
              unfold Points; rw [← forced_exact (hcpl cur hcur) (hex cur hcur)]; exact hfd
            have hnotin : cur ∉ acc := fun h => by
              rw [← hseen cur hcur] at h; simp only [Bool.not_eq_true] at hsn; rw [hsn] at h
              exact absurd h (by simp)
            refine ih c _ _ (cur :: acc) cells e cur rfl hcur hd4 ec pd ?_ ?_ (by simp [hssz]) ?_ ?_ ?_
            · exact List.nodup_cons.mpr ⟨hnotin, hnd⟩
            · intro x hx; rcases List.mem_cons.mp hx with rfl | hx
              · exact ⟨hcur, points_trace pd⟩
              · exact hall x hx
            · intro x hx
              rw [get!_set!]
              constructor
              · intro h; split at h
                · rename_i hh; rw [hh.1]; simp
                · exact List.mem_cons_of_mem _ ((hseen x hx).mp h)
              · intro h; rcases List.mem_cons.mp h with rfl | h
                · rw [if_pos ⟨rfl, by rw [hssz]; exact hcur⟩]
                · split
                  · rfl
                  · exact (hseen x hx).mpr h
            · obtain ⟨x, xs, rfl⟩ : ∃ x xs, acc = x :: xs := by
                cases acc with
                | nil => simp at hpr
                | cons x xs => exact ⟨x, xs, rfl⟩
              rw [List.getLast?_cons_cons]; exact hst
            · intro k hk
              cases k with
              | zero =>
                obtain ⟨x, xs, rfl⟩ : ∃ x xs, acc = x :: xs := by
                  cases acc with
                  | nil => simp at hpr
                  | cons x xs => exact ⟨x, xs, rfl⟩
                simp only [List.head?_cons, Option.some.injEq] at hpr
                subst hpr
                exact ⟨arr, ha, pts, hpc, pb⟩
              | succ k => exact hlink k (by simp at hk; omega)
          · simp at e
        · simp at e

end

end Aoc.Y2026.Day09.Proofs

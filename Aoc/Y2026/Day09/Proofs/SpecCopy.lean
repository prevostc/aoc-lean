import Aoc.Y2026.Day09.Proofs.Fix

/-! # The definitions of `Spec.lean`, again

`Spec.lean` imports the proofs, so they can't come from there. These are the same definitions,
written for any type of directions `Dir` (with its `opp`, `mv` and `dirs`), and with the board as its
three fields. `from_proofs` instantiates them with those of `Spec.lean`: it would fail to build if
the two disagreed. -/

namespace Aoc.Y2026.Day09.Proofs
open Aoc.Y2026.Day09

section
variable {Dir : Type} (opp : Dir → Dir) (mv : Pos → Dir → Pos) (dirs : Char → List Dir)

def gtraces : List Char := ['|', '-', 'F', '7', 'L', 'J']

def GInside (W H : Nat) (p : Pos) : Prop := 0 ≤ p.x ∧ p.x < W ∧ 0 ≤ p.y ∧ p.y < H

abbrev GCell (W H : Nat) := { p : Pos // GInside W H p }

def gcells (W H : Nat) : List Pos :=
  (List.range H).flatMap fun (y : Nat)
    => (List.range W).map fun (x : Nat) => ⟨x, y⟩

def GCompatible (c : Char) (d : Dir) (c' : Char) : Prop :=
  d ∈ dirs c ↔ opp d ∈ dirs c'

def GComplete (W H : Nat) (tile : Pos → Char) : Prop :=
  ∀ p : GCell W H, tile p = '#' ∨ tile p ∈ gtraces

def GConnected (W H : Nat) (tile : Pos → Char) : Prop :=
  (∀ (p q : GCell W H) (d : Dir), mv p d = q → GCompatible opp dirs (tile p) d (tile q)) ∧
  (∀ (p : GCell W H), ∀ d ∈ dirs (tile p), GInside W H (mv p d))

def GValid (W H : Nat) (tile : Pos → Char) : Prop :=
  GComplete W H tile ∧ GConnected opp mv dirs W H tile

def GDamaged (Ww Hw : Nat) (tw : Pos → Char) (W H : Nat) (tile : Pos → Char) : Prop :=
  (Ww = W ∧ Hw = H) ∧ ∀ p : GCell W H, tile p = tw p ∨ (tile p = '.' ∧ tw p ∈ gtraces)

def gbaseTime : Char → Nat
  | '|' => 2 | '-' => 3 | 'F' => 5 | '7' => 7 | 'L' => 11 | 'J' => 13
  | _ => 0

def gpositionFactor (p : Pos) : Int := 1 + p.y + 1000 * p.x

def gprintTime (W H : Nat) (tile : Pos → Char) : Int :=
  ((gcells W H).map fun p => gbaseTime (tile p) * gpositionFactor p).sum

def GParsed (input : String) (W H : Nat) (tile : Pos → Char) : Prop :=
  (input.splitOn "\n").filter (· ≠ "") =
    (List.range H).map fun (y : Nat) => String.ofList ((List.range W).map fun (x : Nat) => tile ⟨x, y⟩)

def ginitial (tile : Pos → Char) : Pos → List Char :=
  fun p => if tile p = '.' then gtraces else [tile p]

def GFits (W H : Nat) (o : Pos → List Char) (p : Pos) (c : Char) : Prop :=
  ∀ d : Dir,
    let q := mv p d
    (¬GInside W H q → d ∉ dirs c) ∧
    (GInside W H q → ∃ c' ∈ o q, GCompatible opp dirs c d c')

def GDeduced (W H : Nat) (tile : Pos → Char) (o : Pos → List Char) : Prop :=
  (∀ p : GCell W H, o p ⊆ ginitial tile p) ∧
  (∀ p : GCell W H, (o p).Nodup) ∧
  (∀ p : GCell W H, ∀ c ∈ o p, GFits opp mv dirs W H o p c) ∧
  (∀ o' : Pos → List Char, (∀ p : GCell W H, o' p ⊆ ginitial tile p) →
    (∀ p : GCell W H, ∀ c ∈ o' p, GFits opp mv dirs W H o' p c) → ∀ p : GCell W H, o' p ⊆ o p)

def GLinked (tile : Pos → Char) (p q : Pos) : Prop :=
  ∃ d ∈ dirs (tile p), mv p d = q ∧ opp d ∈ dirs (tile q)

def GSingleLoop (W H : Nat) (tile : Pos → Char) : Prop :=
  ∃ loop : List Pos,
    loop.Nodup ∧
    (∀ p : GCell W H, tile p ∈ gtraces ↔ p.val ∈ loop) ∧
    ∀ i (h : i < loop.length), GLinked opp mv dirs tile loop[i] loop[(i + 1) % loop.length]!

/-- The directions of each tile, as bits (0 above, 1 below, 2 left, 3 right). -/
def cdirs : Char → Nat
  | '|' => 3 | '-' => 12 | 'F' => 10 | '7' => 6 | 'L' => 9 | 'J' => 5
  | _ => 0

/-- What `Spec.lean` says about its directions, through a numbering `code`. -/
structure DirOK (code : Dir → Nat) : Prop where
  code_lt : ∀ d, code d < 4
  code_inj : ∀ d d', code d = code d' → d = d'
  code_surj : ∀ k < 4, ∃ d, code d = k
  mv_eq : ∀ p d, mv p d = moveN p (code d)
  opp_eq : ∀ d, code (opp d) = code d ^^^ 1
  dirs_eq : ∀ c d, d ∈ dirs c ↔ (cdirs c).testBit (code d) = true

end

end Aoc.Y2026.Day09.Proofs

import Aoc.Y2026.Day06.Solution

/-! The definitions of `Spec.lean` the proofs need, restated (the spec imports the proofs, so
the proofs cannot import the spec): identical bodies, so the two are definitionally equal. -/

namespace Aoc.Y2026.Day06.Proofs

abbrev Line := Nat × List Nat

def Line.label (l : Line) : String := toString l.1 ++ "-" ++ ",".intercalate (l.2.map toString)

def Light (lines : List Line) (i : Nat) : Prop :=
  ∃ a bs, (a, bs) ∈ lines ∧ (i = a ∨ i ∈ bs)

def Linked (lines : List Line) (i j : Nat) : Prop :=
  ∃ a bs, (a, bs) ∈ lines ∧ (a = i ∧ j ∈ bs ∨ a = j ∧ i ∈ bs)

/-- What `parse` guarantees: `adj[i]` lists the lights linked to `i`, once each, and every light
is an index of `adj`. -/
structure Adj (lines : List Line) (adj : Array (Array Nat)) : Prop where
  size : ∀ i, Light lines i → i < adj.size
  mem : ∀ i j : Nat, j ∈ (adj[i]! : Array Nat).toList ↔ Linked lines i j
  nodup : ∀ i : Nat, (adj[i]! : Array Nat).toList.Nodup

end Aoc.Y2026.Day06.Proofs

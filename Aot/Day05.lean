-- https://x.com/typememetics/status/2129035025316553023
-- Advent of Types - day 5

-- Given the following type:

-- type Puzzle a b = forall r. ((a -> r) -> r) -> (b -> r) -> r

-- Is "Puzzle a b" isomorphic to "a -> b"?

-- Prove the isomorphism or disprove it with the smallest possible counterexample.

-- Any sufficiently typed language is welcome.

-- No unsafe operations, no partial functions, no fucking golang I am fucking serious, no cheating.

-- Truth in Types, Safety in Thought


def Puzzle (a b : Type) : Type 1 := ∀ r : Type, ((a → r) → r) → (b → r) → r

structure Iso (α : Sort u) (β : Sort v) where
  to : α → β
  inv : β → α
  left_inv : Function.LeftInverse inv to
  right_inv : Function.RightInverse inv to

def inv {a b : Type} (f : a → b) : Puzzle a b := fun _ k g => k (g ∘ f)
def to {a b : Type} (p : Puzzle a b) : a → b := fun x => p b (· x) id
theorem right_inv {a b : Type} (f : a → b) : to (inv f) = f := rfl

def counterexample : Puzzle Empty Unit := fun _ _ g => g ()

theorem not_left_inv : ¬ ∀ p : Puzzle Empty Unit, inv (to p) = p :=
  fun h =>
    ne_of_apply_ne (fun p : Puzzle Empty Unit => p Bool (fun _ => false) (fun _ => true))
      Bool.false_ne_true (h counterexample)

theorem puzzle_not_iso (iso : Iso (Puzzle Empty Unit) (Empty → Unit)) : False :=
  ne_of_apply_ne (fun p : Puzzle Empty Unit => p Bool (fun _ => false) (fun _ => true))
    Bool.false_ne_true
    (iso.left_inv.injective (funext nofun) : inv (to counterexample) = counterexample)

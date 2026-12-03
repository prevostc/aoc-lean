

-- https://x.com/typememetics/status/2128309243451244549
-- 🎄 Advent of Types - day 3

-- Type theory puzzle every day!

-- Given the following signature in Haskell:

-- puzzle :: (Either a b -> c) -> (a -> c, b -> c)

-- Your challenge:

-- 1. Implement the function.
-- 2. Implement its inverse.
-- 3. Prove that both compositions yield the identity.
-- 4. Identify the mathematical law behind this isomorphism.

-- Any sufficiently typed language is welcome.
-- No unsafe operations, no partial functions, no golang, no cheating.

-- Truth in Types, Safety in Thought. Happy Advent of Types!

def puzzle {a b c : Type} : (a ⊕ b → c) → (a → c) × (b → c) :=
  fun f => (f ∘ .inl, f ∘ .inr)

def puzzle' {a b c : Type} : (a → c) × (b → c) → (a ⊕ b → c) :=
  fun (ac, bc) => Sum.elim ac bc

theorem compose_l {a b c : Type} : ∀ x : (a → c) × (b → c), puzzle (puzzle' x) = x
  | (_, _) => rfl

theorem compose_r {a b c : Type} : ∀ x : (a ⊕ b → c), puzzle' (puzzle x) = x :=
  fun _ => funext fun
    | .inl _ => rfl
    | .inr _ => rfl

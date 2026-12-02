
-- https://x.com/typememetics/status/2127593050553942284
-- 🎄 Advent of Types - day 1

-- Type theory puzzle every day!

-- Given the following signature:

-- distribute :: (a, Either b c) -> Either (a, b) (a, c)

-- Your challenge:
-- 1. Implement the function.
-- 2. Implement its inverse.
-- 3. Prove that both compositions yield the identity.
-- 4. Identify the mathematical law behind this isomorphism.

-- Any sufficiently typed language is welcome.

-- No unsafe operations, no partial functions, no golang, no cheating.

-- Truth in Types, Safety in Thought. Happy Advent of Types!


def distribute : a × (b ⊕ c) → (a × b) ⊕ (a × c) :=
  fun
    | (u, .inl y) => .inl (u, y)
    | (u, .inr z) => .inr (u, z)

def distribute' : (a × b) ⊕ (a × c) → a × (b ⊕ c) :=
  fun
    | .inl (u, v) => (u, .inl v)
    | .inr (u, v) => (u, .inr v)

theorem compose_l {a b c : Type} : ∀ x : (a × b) ⊕ (a × c), distribute (distribute' x) = x
  | .inl (_, _) => rfl
  | .inr (_, _) => rfl

theorem compose_r {a b c : Type} : ∀ x : a × (b ⊕ c), distribute' (distribute x) = x
  | (_, .inl _) => rfl
  | (_, .inr _) => rfl

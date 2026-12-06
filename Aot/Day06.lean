-- 🎄 Advent of Types - day 6

-- data Puzzle = forall s. Puzzle s (s -> s) (s -> Bool)

-- Challenge:

-- 1. Find a type without existential quantification that is observationally equivalent to `Puzzle`.

-- 2. Implement conversions in both directions.

-- 3. Prove that both round trips preserve observable behavior.

-- 4. Explain why observational equivalence matters here more than structural equality.

-- Any sufficiently typed language is allowed. No unsafe operations, partial functions, classical axioms, golang or cheating.

-- Truth in Types, Safety in Thought.

structure Puzzle : Type 1 where
  s : Type
  init : s
  step : s → s
  obs : s → Bool

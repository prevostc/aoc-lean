
-- https://x.com/typememetics/status/2128008187215323260?s=12
-- Type theory puzzle every day!

-- Given the following definition:

-- type Not a = a -> Void

-- And three function signatures:
-- puzzle1 :: a -> Not (Not a)
-- puzzle2 :: Not (Not a) -> a
-- puzzle3 :: Not (Not (Not a)) -> Not a

-- Your challenge:

-- 1. Determine which functions can be implemented.
-- 2. Implement them wherever possible.
-- 3. Prove why the remaining function cannot be implemented.
-- 4. Explain what this reveals about classical and constructive logic.

-- Any sufficiently typed language is welcome.

-- No unsafe operations, no partial functions, no classical axioms, no golang, no cheating.

-- Truth in Types, Safety in Thought. Happy Advent of Types!

def TNot a := a → Empty

def puzzle1 : a → TNot (TNot a) := fun x => fun y => y x
--def puzzle2 : TNot (TNot a) → a := fun x => Empty.elim (x fun z => Empty.elim (x fun z => Empty.elim (x fun z => ?...)))
def puzzle3 : TNot (TNot (TNot a)) → TNot a := fun x => fun y => x (puzzle1 y)

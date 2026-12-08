import Aoc.Lib.Util
import Aoc.Lib.Runner
import Aoc.Lib.IntAscii

namespace Aoc.Y2026.Day08

/-- `(seed, start, length)`, `start` counted from 0. Reads the three lines as `Spec.InputSpec`
writes them: `Seed: ` is 6 characters, `Password start: ` 16, `Password length: ` 17. -/
def parse (input : String) : Array Char × Nat × Nat :=
  match (input.splitOn "\n").filter (· ≠ "") with
  | [a, b, c] =>
    ((a.toList.drop 6).toArray,
     Nat.ofDigitChars 10 (b.toList.drop 16) 0 - 1,
     Nat.ofDigitChars 10 (c.toList.drop 17) 0)
  | _ => (#[], 0, 0)

/-- `⌊√n⌋`: a `Float` guess, checked exactly (`Nat.sqrt` if the check fails, which it never does
below `2^52`). -/
@[inline] def isqrt (n : Nat) : Nat :=
  let g := (Float.ofNat n).sqrt.toUInt64.toNat
  if g * g ≤ n ∧ n < (g + 1) * (g + 1) then g else n.sqrt

/-- The letter at index `idx` of the extended string, without building it: follow the copies
back to the seed. Step `N` (from 0) appends at `seed.size + N(N+1)/2 + k` (`k ≤ N`) the letter
at `2N - k`. A handful of jumps, even for `idx ≈ 10^14`. -/
def charAt (seed : Array Char) (idx : Nat) : Char :=
  if h : idx < seed.size then seed[idx]
  else
    let i := idx - seed.size
    -- largest N with N(N+1)/2 ≤ i
    -- -> 4N² + 4N + 1 ≤ 8i + 1
    -- -> (2N+1)² ≤ 8i+1
    -- -> 2N+1 ≤ ⌊√(8i+1)⌋          (2N+1 is an integer; Nat.sqrt = ⌊√·⌋)
    -- -> N ≤ (⌊√(8i+1)⌋ - 1) / 2
    let N := (isqrt (8 * i + 1) - 1) / 2
    -- offset of i inside step N: 0 ≤ k ≤ N
    let k := i - N * (N + 1) / 2
    -- block N … 2N appended reversed: the k-th appended letter comes from 2N - k
    let src := 2 * N - k
    if src < idx then charAt seed src else default -- always `src < idx` with 2 seed letters
termination_by idx

/-- The `length` letters from index `start`. -/
def password (seed : Array Char) (start length : Nat) : String :=
  String.ofList ((List.range length).map fun j => charAt seed (start + j))

def part1 (input : String) : String :=
  let (seed, start, length) := parse input
  password seed start length

def part2 (input : String) : String :=
  let (seed, start, length) := parse input
  password seed (start + 100000000000000) length

end Aoc.Y2026.Day08

def main : List String → IO UInt32 := Aoc.run Aoc.Y2026.Day08.part1 Aoc.Y2026.Day08.part2

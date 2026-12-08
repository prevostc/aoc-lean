import Aoc.Lib.Util
import Aoc.Lib.Runner
import Aoc.Lib.IntAscii

namespace Aoc.Y2026.Day08
set_option linter.unusedVariables false

def parse (input: String) : (Array Char × Nat × Nat) := Id.run do
  let [seedLine, startLine, lenLine] := (sliceLines input).toList | default
  let seed := (seedLine.dropPrefix "Seed: ").trimAscii.copy.toList.toArray
  let start := (IntAscii.sliceInts startLine)[0]!.toNat
  let len := (IntAscii.sliceInts lenLine)[0]!.toNat
  return (seed, start - 1, len) -- transform to 0-indexed coordinates

def part1 (input : String) : String := Id.run do
  let (seed, start, len) := parse input
  let mut buffer := Array.emptyWithCapacity (start + len + 1000) ++ seed

  for N in [0:start + len + 2] do
    if buffer.size > start+len then
      return String.ofList buffer[start:start + len].toList

    for i in (List.range (N+1)).reverse do
      let c := buffer[N+i]!
      buffer := buffer.push c

  return ""

def solve_char (seed: Array Char) (idx: Nat): Char := Id.run do
  let mut idx := idx
  while idx ≥ seed.size do
    let i := idx - seed.size
    -- largest N with N(N+1)/2 ≤ i
    -- -> 4N² + 4N + 1 ≤ 8i + 1
    -- -> (2N+1)² ≤ 8i+1
    -- -> 2N+1 ≤ √(8i+1)
    -- -> 2N+1 ≤ ⌊√(8i+1)⌋          (2N+1 is an integer; Nat.sqrt = ⌊√·⌋)
    -- -> N ≤ (⌊√(8i+1)⌋ - 1) / 2
    let N := ((8 * i + 1).sqrt - 1) / 2
    -- k = offset of i inside round N: i is the k-th char (from 0) appended by round N
    -- round N appends N+1 chars, starting at i = N(N+1)/2
    -- -> N(N+1)/2 ≤ i ≤ N(N+1)/2 + N
    -- -> 0 ≤ k ≤ N
    let k := i - N * (N + 1) / 2
    -- block N … 2N appended reversed: the k-th appended char comes from 2N - k
    idx := 2 * N - k
  return seed[idx]!


def part2 (input : String) : String :=
  let (seed, start, len) := parse input
  let start := start + 100000000000000
  String.ofList ((List.range len).map fun i => solve_char seed (start + i))


end Aoc.Y2026.Day08

def main : List String → IO UInt32 := Aoc.run Aoc.Y2026.Day08.part1 Aoc.Y2026.Day08.part2

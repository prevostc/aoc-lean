import Aoc.Lib.Runner

/-! # Day 2, first version

The solution as first written: a 128×128 table of move costs for part 1, and per-colour
counts with a correction for the last colour present for part 2. Same answers as
`Solution.lean`, which is the faster byte-loop rewrite. Run it with `aoc run 2 --manual`. -/

namespace Aoc.Y2026.Day02.Manual

abbrev Grid := Array Nat
def Grid.empty : Grid := Array.replicate (128 * 128) 0
def Grid.idx (a b : Char) : Nat := a.toNat * 128 + b.toNat
def Grid.set (g : Grid) (a b : Char) (v : Nat) : Grid := g.set! (Grid.idx a b) v
def Grid.get (g : Grid) (a b : Char) : Nat := g[Grid.idx a b]!

def colors : Array Char := #['r', 'o', 'y', 'g', 'b', 'v']

def dstTable : Grid := Id.run do
  let mut g := Grid.empty
  for (rc, ri) in colors.zipIdx do
    for (cc, ci) in colors.zipIdx do
      g := g.set rc cc ((ci + 5 - ri) % 6 + 1)
  return g

def part1 (input : String) : Nat :=
  input
    |>.trimAscii
    |>.toString
    |>.toList
    |>.foldl (fun (dst, pos) c => (dst + dstTable.get pos c, c)) (0, 'r')
    |>.1

def part2 (input : String) : Nat :=
  let counts : Array Nat := input
    |>.trimAscii
    |>.toString
    |>.foldl (fun acc c => acc.modify c.toNat (· + 1)) (Array.replicate 128 0)
  let n (c : Char) := counts[c.toNat]!
  let total :=
      n 'r' * 6
    + n 'v' * 6
    + n 'b' * 6
    + n 'g' * 6
    + n 'y' * 6
    + n 'o' * 6
  let fix :=
    if n 'o' > 0 then 5
    else if n 'y' > 0 then 4
    else if n 'g' > 0 then 3
    else if n 'b' > 0 then 2
    else if n 'v' > 0 then 1
    else 0
  total - fix

end Aoc.Y2026.Day02.Manual

def main : List String → IO UInt32 := Aoc.run Aoc.Y2026.Day02.Manual.part1 Aoc.Y2026.Day02.Manual.part2

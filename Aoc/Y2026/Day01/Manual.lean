import Std.Data.HashMap
import Aoc.Lib.Runner

namespace Aoc.Y2026.Day01.Manual
open Std


def lines (s : String) : List String :=
  ((s.replace "\r" "").splitOn "\n").filter (· ≠ "")

def counts {α} [BEq α] [Hashable α] (xs : List α) : HashMap α Nat :=
  xs.foldl (fun m x => m.alter x fun c => some (c.getD 0 + 1)) {}

def part1 (input : String) : Nat :=
  lines input
  |> counts
  |>.toArray
  |>.qsort (fun a b => a.2 > b.2)
  |>.extract 0 3
  |>.map (·.1.toNat!)
  |>.foldl (· * ·) 1

def part2 (input : String) : Nat :=
  lines input
  |> counts
  |>.toArray
  |>.qsort (fun a b => a.2 < b.2)
  |>.extract 0 3
  |>.map (·.1.toNat!)
  |>.foldl (· * ·) 1

end Aoc.Y2026.Day01.Manual

def main : List String → IO UInt32 := Aoc.run Aoc.Y2026.Day01.Manual.part1 Aoc.Y2026.Day01.Manual.part2

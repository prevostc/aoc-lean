import Std.Data.HashSet
import Aoc.Lib.Util
import Aoc.Lib.Runner
import Aoc.Lib.IntAscii
import Aoc.Lib.Grid

namespace Aoc.Y2026.Day10
set_option linter.unusedVariables false

abbrev Region := Grid Char

def parse (input: String) : List Region :=
  (input.splitOn "\n\n").filterMap fun block =>
    match (block.splitOn "\n").filter (· ≠ "") with
    | [] => none
    | lines@(first :: _) =>
      let tiles := lines.flatMap String.toList
      some ⟨first.length, lines.length, tiles.toArray⟩

/-- Distance from each cell to the closest of the `starts`, going around crystals. -/
def min_dst (region : Region) (starts : Array Pos) : Grid Nat := Id.run do
  let mut dist : Grid Nat := region.map fun _ => 1000000000

  let mut stack := starts
  for s in starts do
    dist := dist.set s 0

  while let some g := stack.back? do
    stack := stack.pop
    -- neighbours that are not crystals and can be reached by a shorter path
    let next := Pos.dirs4.map (g + ·)
      |>.filter (fun p => region.get! p != '#')
      |>.filter (fun p => dist.get! g + 1 < dist.get! p)

    for p in next do
      dist := dist.set p (dist.get! g + 1)
      stack := stack.push p

  return dist

def part1 (input : String) : Nat := Id.run do
  let regions := parse input
  let mut total := 1
  for region in regions do
    let robots := region.cells.filter (·.2 == '@') |>.map (·.1)
    let min := min_dst region robots

    let shelters := region.cells.filter (·.2 == 'S') |>.map (·.1)
    let instructions := shelters |>.map min.get! |>.sum
    total := total * instructions

  return total

def part2 (input : String) : Nat := Id.run do
  let regions := parse input
  let mut total := 1
  for region in regions do
    let mut region := region

    let shelters := region.filter (· == 'S') |>.map (·.1)
    let robots := region.cells.filter (·.2 == '@') |>.map (·.1)
    let dist := min_dst region shelters

    let mut visited : Std.HashSet (Array Pos) := {robots}
    -- a state's score is the total distance of its robots to the shelters
    let score (robots : Array Pos) := (robots.map dist.get!).sum
    let mut states := #[(score robots, robots)] -- the states reachable in n instructions
    let mut instructions := 0

    while !states.isEmpty do
      -- BFS: the first solution found is the shortest
      if states.any (·.2.all (region.get! · == 'S')) then
        break

      let mut nextStates := #[]
      for (_, robots) in states do
        for dir in Pos.dirs4 do
          let nextRobots := robots |>.map fun r => if region.get! (r+dir) != '#' then r+dir else r
          -- at least one robot must get closer to a shelter
          let progress := (robots.zip nextRobots).any fun (a, b) => dist.get! b < dist.get! a
          -- maintain visited state
          if progress && !visited.contains nextRobots then
            visited := visited.insert nextRobots
            nextStates := nextStates.push (score nextRobots, nextRobots)

      -- only keep the 100 states closest to the shelters
      states := (nextStates.qsort (·.1 < ·.1)).take 100

      instructions := instructions + 1

    total := total * instructions

  return total


end Aoc.Y2026.Day10

def main : List String → IO UInt32 := Aoc.run Aoc.Y2026.Day10.part1 Aoc.Y2026.Day10.part2

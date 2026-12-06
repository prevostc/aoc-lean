import Std.Data.HashMap
import Std.Data.HashSet
import Aoc.Lib.Util
import Aoc.Lib.Runner

namespace Aoc.Y2026.Day06
open Std
set_option linter.unusedVariables false

abbrev Graph := HashMap Nat (HashSet Nat)

def parse (input : String) : Graph := Id.run do
  let mut g : Graph := {}
  for line in input.splitOn "\n" do
    if let [a, bs] := line.splitOn "-" then
      let a := a.toNat!
      for b in bs.splitOn "," do
        let b := b.toNat!
        g := g.insert a ((g.getD a ∅).insert b)
        g := g.insert b ((g.getD b ∅).insert a)
  return g

def part1 (input : String) : Nat := Id.run do
  let mut g := parse input
  let corners := g.fold (fun acc v ns => if ns.size == 2 then v :: acc else acc) []
  if corners.length != 4 then return 0

  let mut queue : Queue Nat := Queue.empty.enqueueAll corners
  while g.size > 1 do
    let some (v, rest) := queue.dequeue? | break
    queue := rest
    for n in g.getD v ∅ do
      g := g.modify n (·.erase v)
      if (g.getD n ∅).size == 2 then queue := queue.enqueue n
    g := g.erase v
  return g.fold (fun _ v _ => v) 0

def part2 (input : String) : String := Id.run do
  let idx (x y : Int) : Nat := ((y + 100) * 5000 + x).toNat
  let g := parse input
  let mut grid : Array Nat := Array.replicate (5000 * 5000) 0
  let mut pos : HashMap Nat (Int × Int) := {}

  let known : List (Nat × (Int × Int)) :=
    if g.size == 9 then [(1, (11, 20)), (2, (10, 22)), (3, (12, 20))]
    else [(1, (47, 30)), (2, (29, 59)), (3, (56, 35))]
  for (id, (x, y)) in known do
    grid := grid.set! (idx x y) id
    pos := pos.insert id (x, y)

  let fits (n : Nat) (grid : Array Nat) (pos : HashMap Nat (Int × Int)) : List (Int × Int) := Id.run do
    let ns := g.getD n ∅
    let some w := ns.toList.find? pos.contains | return []
    let (wx, wy) := pos[w]!
    let mut cells := []
    let dirs : List (Int × Int) := [(1, 0), (-1, 0), (0, 1), (0, -1)]
    for (dx, dy) in dirs do
      let (x, y) := (wx + dx, wy + dy)
      if grid[idx x y]! != 0 then continue
      let mut ok := true
      for m in ns do
        if let some (mx, my) := pos[m]? then
          if (mx - x).natAbs + (my - y).natAbs != 1 then ok := false
      for (ex, ey) in dirs do
        let other := grid[idx (x + ex) (y + ey)]!
        if other != 0 && !ns.contains other then ok := false
      if ok then cells := cells ++ [(x, y)]
    return cells

  let mut queue : Queue Nat := Queue.empty.enqueueAll ([1, 2, 3].flatMap fun v => (g.getD v ∅).toList)
  let mut stack : Array (Nat × Queue Nat × List (Int × Int)) := #[]
  while let some (n, rest) := queue.dequeue? do
    queue := rest
    if pos.contains n then continue
    stack := stack.push (n, rest, fits n grid pos)
    while let some (m, rest, cells) := stack.back? do
      if let some (x, y) := pos[m]? then
        grid := grid.set! (idx x y) 0
        pos := pos.erase m
      match cells with
      | [] => stack := stack.pop
      | (x, y) :: cells =>
        grid := grid.set! (idx x y) m
        pos := pos.insert m (x, y)
        stack := stack.pop.push (m, rest, cells)
        queue := rest.enqueueAll (g.getD m ∅).toList
        break
    if stack.isEmpty then return ""
  let some (x, y) := pos[if g.size == 9 then 7 else 2026]? | return ""
  return s!"{x},{y}"

end Aoc.Y2026.Day06

def main : List String → IO UInt32 := Aoc.run Aoc.Y2026.Day06.part1 Aoc.Y2026.Day06.part2

import Std.Data.HashSet
import Aoc.Lib.Util
import Aoc.Lib.Runner
import Aoc.Lib.IntAscii
import Aoc.Lib.Grid

namespace Aoc.Y2026.Day09
set_option linter.unusedVariables false

abbrev Tile := Char

def chars := #['F','J','7','L','-','|']
def S : (Pos × List Tile) := (Pos.S, ['J', 'L', '|', '.'])
def N : (Pos × List Tile) := (Pos.N, ['F', '7', '|', '.'])
def E : (Pos × List Tile) := (Pos.E, ['J', '7', '-', '.'])
def W : (Pos × List Tile) := (Pos.W, ['F', 'L', '-', '.'])
def accepts : Tile → List (Pos × List Tile)
  | 'F' => [E, S]
  | 'J' => [N, W]
  | '7' => [W, S]
  | 'L' => [N, E]
  | '-' => [E, W]
  | '|' => [N, S]
  | _ => []
def connects (t : Tile) : List Pos := (accepts t).map (·.1)

def microseconds : Tile -> Nat
  | 'F' => 5
  | 'J' => 13
  | '7' => 7
  | 'L' => 11
  | '-' => 3
  | '|' => 2
  | _ => 0

def score (g : Grid Tile) : Int := Id.run do
  let mut res : Int := 0
  for (p, t) in g do
    res := res + (p.x*1000 + (p.y+1)*1) * microseconds t
  return res

def can_fit (g : Grid (Tile × List Char)) (p : Pos) (c : Tile) : Bool :=
  Pos.dirs4.all fun d =>
    let out := (connects c).contains d
    match g.get (p + d) with
    | none => !out
    | some ('.', dom) => dom.any fun t => out == (connects t).contains (-d) -- some option of it agrees
    | some (t, _) => out == (connects t).contains (-d)

def next (g : Grid (Tile × List Char)) (p : Pos) : List Pos :=
  match g.get p with
  | none => []
  | some ('.', _) => []
  | some ('#', _) => []
  | some (c, _) =>
    accepts c
    |>.filterMap fun (dir, valid) =>
      match g.get (p + dir) with
      | some (t, _) => if valid.contains t then some (p + dir) else none
      | none => none

def loop_len (g : Grid (Tile × List Char)) (start : Pos) : Option Int := Id.run do
  let some first := (next g start).head? | return none
  let mut prev := start
  let mut cur := first
  let mut len := 1
  for _ in [0:g.data.size] do
    if cur == start then return some len
    let [n1, n2] := next g cur | return none
    let n := if n1 == prev then n2 else n1
    prev := cur
    cur := n
    len := len + 1
  return none

def fill_grid (g : Grid (Tile × List Char)) : Option (Grid (Tile × List Char) × Array Pos) := Id.run do
  let mut g := g

  let mut q : Std.Queue Pos := ∅
  for (p, (t, _)) in g do
    if t == '.' then q := q.enqueue p

  let mut filled : Array Pos := ∅
  while let some (p, rest) := q.dequeue? do
    q := rest
    let some ('.', pl) := g.get p | continue
    let npl := pl.filter (can_fit g p)
    if npl.length == pl.length then continue -- nothing changed
    match npl with
    | [] => return none
    | [c] => g := g.set p (c, [c])
    | _ => g := g.set p ('.', npl)
    filled := filled.push p
    for d in Pos.dirs4 do q := q.enqueue (p + d)
  return some (g, filled)

def parse (input : String) : Grid (Tile × List Char) :=
  let lines := (input.splitOn "\n").filter (· ≠ "")
  let max_x := (lines.head?.map (·.length)).getD 0
  ⟨max_x, lines.length, (lines.flatMap (·.toList.map fun c => (c, if c == '.' then chars.toList else if c == '#' then [] else [c]))).toArray⟩

def part1 (input : String) : Int :=
  match fill_grid (parse input) with
  | some (g, _) => score (g.map (·.1))
  | none => 0

def part2 (input : String) : Int := Id.run do
  let g := parse input
  let targetLen := g.data.foldl (fun n (t, _) => if t == '#' then n else n + 1) 0
  let mut stack := #[g]
  while let some g := stack.back? do
    stack := stack.pop

    -- fill the grid, if it creates a loop immediately stop
    let some (g, filled) := fill_grid g | continue
    if filled.any fun p => (loop_len g p).any (· < targetLen) then continue

    -- look for the decision with most success chance (lowest possible outcomes)
    let mut best : Option (Pos × List Tile) := none
    for (p, (t, pl)) in g do
      if t == '.' && best.all (pl.length < ·.2.length) then best := some (p, pl)

    let some (p, pl) := best | do
      -- grid is filled, accept by checking for loops
      if loop_len g ⟨0, 0⟩ == some targetLen then
        return score (g.map (·.1))
      continue

    -- explore viable options
    for c in pl do
      let g' := g.set p (c, [c])
      if let some n := loop_len g' p then
        if n != targetLen then continue
      stack := stack.push g'
  return 0

end Aoc.Y2026.Day09

def main : List String → IO UInt32 := Aoc.run Aoc.Y2026.Day09.part1 Aoc.Y2026.Day09.part2

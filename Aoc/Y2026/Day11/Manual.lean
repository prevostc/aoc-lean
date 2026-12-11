import Aoc.Lib.Util
import Aoc.Lib.Runner
import Aoc.Lib.IntAscii

namespace Aoc.Y2026.Day11
set_option linter.unusedVariables false

inductive Cond
| always
| gt (n : Int)
| lt (n : Int)

structure Instr where
  sign : Int
  n : Int
  cond : Cond

def parse_line (line : String.Slice) : Instr :=
  let words := (line.split " ").map (·.copy) |>.toArray
  let cond : Cond := match words[7]? with
    | some ">" => .gt words[8]!.toInt!
    | some "<" => .lt words[8]!.toInt!
    | _ => .always
  if words[3]! == "-" then ⟨-1, words[2]!.toInt!, cond⟩
  else ⟨1, words[4]!.toInt!, cond⟩

def Instr.step (acc : Int) (i : Instr) : Int :=
  let holds : Bool := match i.cond with
    | .always => true
    | .gt n => acc > n
    | .lt n => acc < n
  if holds then i.sign * acc + i.n else acc

def part1 (input : String) : Int :=
  Aoc.sliceLines input
    |>.map parse_line
    |>.fold Instr.step 2026

structure Range where
  lo : Int
  hi : Int

def Range.size (r : Range) : Nat := (r.hi - r.lo + 1).toNat
def Range.atLeast (r : Range) (x : Int) : Range := { r with lo := max r.lo x }
def Range.atMost (r : Range) (x : Int) : Range := { r with hi := min r.hi x }

structure RangeSet where
  ranges : Array Range

def RangeSet.size (s : RangeSet) : Nat := s.ranges.foldl (fun total r => total + r.size) 0
def RangeSet.atLeast (s : RangeSet) (x : Int) : RangeSet := ⟨s.ranges.map (·.atLeast x) |>.filter (·.size > 0)⟩
def RangeSet.atMost (s : RangeSet) (x : Int) : RangeSet := ⟨s.ranges.map (·.atMost x) |>.filter (·.size > 0)⟩
def RangeSet.shift (s : RangeSet) (d : Int) : RangeSet := ⟨s.ranges.map fun r => ⟨r.lo + d, r.hi + d⟩⟩
def RangeSet.neg (s : RangeSet) : RangeSet := ⟨s.ranges.reverse.map fun r => ⟨-r.hi, -r.lo⟩⟩

def RangeSet.push (s : RangeSet) (r : Range) : RangeSet :=
  if r.size == 0 then s else
  match s.ranges.back? with
  | some last =>
    if r.lo ≤ last.hi + 1
    then ⟨s.ranges.pop.push ⟨last.lo, max last.hi r.hi⟩⟩
    else ⟨s.ranges.push r⟩
  | none => ⟨#[r]⟩

instance : Append RangeSet := ⟨fun low high => high.ranges.foldl RangeSet.push low⟩

def Instr.undo (s : RangeSet) (i : Instr) : RangeSet :=
  let ran := if i.sign == 1 then s.shift (-i.n) else s.neg.shift i.n
  match i.cond with
  | .always => ran
  | .gt m => s.atMost m ++ ran.atLeast (m + 1)
  | .lt m => ran.atMost (m - 1) ++ s.atLeast m

def part2 (input : String) : Int :=
  Aoc.sliceLines input
    |>.map parse_line
    |>.toList
    |>.reverse
    |>.foldl Instr.undo  ⟨#[⟨2026, 2026⟩]⟩
    |>.size
    |> Int.ofNat

end Aoc.Y2026.Day11

def main : List String → IO UInt32 := Aoc.run Aoc.Y2026.Day11.part1 Aoc.Y2026.Day11.part2

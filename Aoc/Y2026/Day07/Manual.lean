import Std.Data.HashMap
import Aoc.Lib.Util
import Aoc.Lib.Runner
import Aoc.Lib.IntAscii

namespace Aoc.Y2026.Day07
set_option linter.unusedVariables false
open Std

instance : Repr String.Slice := ⟨fun s _ => repr s.copy⟩
abbrev Id := String.Slice
abbrev Pos := Int × Int

inductive Instr : Type
| absolute (n: Id) (xy: Pos)
| relative (n: Id) (to: Id) (dxy: Pos)
| between (n: Id) (a b: Id)
deriving Inhabited, Repr

def Instr.n : Instr → Id
  | .absolute n _ | .relative n _ _ | .between n _ _ => n

def parseLine (line : String.Slice) : Instr := Id.run do
  let [n, rest] := (line.split " is ").toList | default
  match rest.front with
  | 'a' => -- `at x,y`
    let xy := IntAscii.sliceInts rest
    return .absolute n (xy[0]!, xy[1]!)
  | 'b' => -- `between B and C`
    let [a, b] := ((rest.drop 8).split " and ").toList | default
    return .between n a b
  | _ => -- `dx,dy from B`
    let [_, b] := (rest.split " from ").toList | default
    let xy := IntAscii.sliceInts rest
    return .relative n b (xy[0]!, xy[1]!)


def part1 (input : String) : String := Id.run do
  let mut instrs := (sliceLines input).toList.map parseLine
  let mut pos : HashMap Id (Option Pos) := ∅
  let target : String.Slice := "SHOVEL"

  repeat
    for i in instrs do
      match i with
        | .absolute n xy =>
            pos := pos.insert n (.some xy)
        | .relative n to dxy =>
            if let some (some toPos) := pos[to]? then
              pos := pos.insert n (.some (toPos.1 + dxy.1, toPos.2 + dxy.2))
        | .between n a b =>
            if let (some (some ap), some (some bp)) := (pos[a]?, pos[b]?) then
              pos := pos.insert n (.some ((ap.1 + bp.1) / 2, (ap.2 + bp.2) / 2))

    if let some (some xy) := pos[target]? then
      return s!"{xy.1},{xy.2}"


def smtAxis (instrs : List Instr) (ax : String) (c : Pos → Int) : String := Id.run do
  let smtInt (v : Int) : String := if v < 0 then s!"(- {v.natAbs})" else toString v
  let mut s := ""
  let names := instrs.flatMap fun
    | .absolute n _ => [n]
    | .relative n to _ => [n, to]
    | .between n a b => [n, a, b]
  for n in Std.HashSet.ofList names do
    s := s ++ s!"(declare-const {ax}_{n} Real)\n"
  for i in instrs do
    s := s ++ match i with
      | .absolute n p => s!"(assert (= {ax}_{n} {smtInt (c p)}))\n"
      | .relative n to d => s!"(assert (= {ax}_{n} (+ {ax}_{to} {smtInt (c d)})))\n"
      | .between n a b => s!"(assert (= (* 2 {ax}_{n}) (+ {ax}_{a} {ax}_{b})))\n"
  return s

def solveZ3 (input : String) : IO String := do
  let instrs := (sliceLines input).toList.map parseLine
  let script := smtAxis instrs "x" (·.1) ++ smtAxis instrs "y" (·.2) ++
    "(check-sat)\n(get-value (x_X y_X))\n"
  let out ← IO.FS.withTempFile fun h path => do
    h.putStr script
    h.flush
    return (← IO.Process.output { cmd := "z3", args := #[path.toString] }).stdout
  let v := IntAscii.sliceInts ((out.replace ".0" "").replace "(- " "-").toSlice
  return s!"{v[0]!},{v[1]!}"

unsafe def part2Unsafe (input : String) : String :=
  match unsafeIO (solveZ3 input) with
  | .ok s => s
  | .error e => s!"z3 failed: {e}"

@[implemented_by part2Unsafe]
opaque part2 (input : String) : String

end Aoc.Y2026.Day07

def main : List String → IO UInt32 := Aoc.run Aoc.Y2026.Day07.part1 Aoc.Y2026.Day07.part2

import Aoc.Lib.Runner

/-! # Day 3, first version

The solution as first written: for each tree, scan the cells to its right (part 1) or the
whole region to its right and below (part 2) for a second corner, then look up the other two.
Same answers as `Solution.lean`, which is the faster rewrite with proofs. Run it with `aoc run 3 --manual`. -/

namespace Aoc.Y2026.Day03.Manual

def part1 (input : String) : Nat := Id.run do
  let cs := input.toList.toArray
  let w := cs.idxOf '\n'
  let h := (cs.size / w) - 1
  let val (x y : Nat) : Char := cs[y * (w + 1) + x]!

  let mut count := 0
  for y in [0:h-1] do
    let maxh := h-y-1
    for xa in [0:w-1] do
      if val xa y != '#' then continue
      for xb in [xa+1:w] do
        if val xb y != '#' then continue
        let len := xb - xa
        if len > maxh then break -- not enough space below
        if val xa (y + len) != '#' then continue
        if val xb (y + len) != '#' then continue
        count := count + 1
  return count

def part2 (input : String) : Nat := Id.run do
  let cs := input.toList.toArray
  let w := cs.idxOf '\n'
  let h := (cs.size / w) - 1
  let val (x y : Nat) : Char := cs[y * (w + 1) + x]!

  let mut count := 0
  for ya in [0:h-1] do
    for xa in [0:w-1] do
      if val xa ya != '#' then continue

      -- explore right and below
      for yb in [ya:h] do
        for xb in [xa+1:w] do
          if val xb yb != '#' then continue
          let xab := xb - xa
          let yab := yb - ya

          let xc := xb - yab
          if xc < 0 || xc >= w || yab > xb then continue
          let yc := yb + xab
          if yc < 0 || yc >= h then continue
          if val xc yc != '#' then continue
          let xd := xc - xab
          if xd < 0 || xd >= w || xab > xc then continue
          let yd := yc - yab
          if yd < 0 || yd >= h || yab > yc then continue
          if val xd yd != '#' then continue

          count := count + 1

  return count

end Aoc.Y2026.Day03.Manual

def main : List String → IO UInt32 := Aoc.run Aoc.Y2026.Day03.Manual.part1 Aoc.Y2026.Day03.Manual.part2

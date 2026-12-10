/-! # 2D positions and directions

`Pos` is a pair of integers that can be added, subtracted, negated and scaled:
```
open Aoc in
let p : Pos := ⟨3, 4⟩
p + Pos.E          -- ⟨4, 4⟩
p - ⟨1, 1⟩         -- ⟨2, 3⟩
-Pos.N             -- Pos.S
2 * Pos.W          -- ⟨-2, 0⟩
Pos.dirs4.map (p + ·)   -- the 4 neighbours of p
```
`y` grows downwards (row number), as in puzzle inputs: `N` is `⟨0, -1⟩`. -/

namespace Aoc

structure Pos where
  x : Int
  y : Int
  deriving BEq, Hashable, Repr, Inhabited, DecidableEq, Ord

namespace Pos

instance : Add Pos := ⟨fun a b => ⟨a.x + b.x, a.y + b.y⟩⟩
instance : Sub Pos := ⟨fun a b => ⟨a.x - b.x, a.y - b.y⟩⟩
instance : Neg Pos := ⟨fun a => ⟨-a.x, -a.y⟩⟩
instance : HMul Int Pos Pos := ⟨fun k a => ⟨k * a.x, k * a.y⟩⟩
instance : HMul Nat Pos Pos := ⟨fun k a => (k : Int) * a⟩
instance : ToString Pos := ⟨fun a => s!"({a.x}, {a.y})"⟩
instance : Coe (Int × Int) Pos := ⟨fun (x, y) => ⟨x, y⟩⟩

def N : Pos := ⟨0, -1⟩
def S : Pos := ⟨0, 1⟩
def E : Pos := ⟨1, 0⟩
def W : Pos := ⟨-1, 0⟩
def North : Pos := Pos.N
def South : Pos := Pos.S
def East : Pos := Pos.E
def West : Pos := Pos.W
def Above : Pos := Pos.N
def Below : Pos := Pos.S
def Right : Pos := Pos.E
def Left : Pos := Pos.W

def dirs4 : List Pos := [N, E, S, W]
def dirs8 : List Pos := [N, N + E, E, S + E, S, S + W, W, N + W]

/-- Manhattan distance. -/
def manhattan (a b : Pos) : Nat := (a.x - b.x).natAbs + (a.y - b.y).natAbs

/-- Quarter turns, with `y` downwards: `N.cw = E`, `N.ccw = W`. -/
def cw (a : Pos) : Pos := ⟨-a.y, a.x⟩
def ccw (a : Pos) : Pos := ⟨a.y, -a.x⟩

/-- Half turn: `N.opposite = S`, `E.opposite = W`. -/
def opposite (a : Pos) : Pos := -a

end Pos
end Aoc

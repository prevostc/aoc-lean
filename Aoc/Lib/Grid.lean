import Aoc.Lib.Pos

/-! # 2D grids of any size

A `Grid α` is a `x_max × y_max` rectangle of `α`, stored row by row: cell `p` is at index
`p.y * x_max + p.x`.
```
open Aoc in
let g := Grid.empty 10 5 '.'       -- 10 wide, 5 high
let g := g.set ⟨3, 2⟩ '#'           -- out of the grid: does nothing
g.get ⟨3, 2⟩                        -- some '#' (none out of the grid)
for (p, v) in g do …                -- every cell, row by row
g.map (· == '#')                    -- a `Grid Bool`
```
-/

namespace Aoc

structure Grid (α : Type) where
  x_max : Int
  y_max : Int
  data : Array α
def Grid.size (g : Grid α) : Int := g.x_max * g.y_max
def Grid.empty (x y : Nat) (v : α) : Grid α := ⟨x, y, Array.replicate (x * y) v⟩
def Grid.init (x y : Nat) (f : Pos → α) : Grid α := ⟨x, y, Array.ofFn (n := x * y) fun i => f ⟨i % x, i / x⟩⟩
def Grid.idx (g : Grid α) (p : Pos) : Option Nat :=
  if 0 ≤ p.x && p.x < g.x_max && 0 ≤ p.y && p.y < g.y_max then some (p.y * g.x_max + p.x).toNat else none
def Grid.get (g : Grid α) (p : Pos) : Option α := g.idx p >>= (g.data[·]?)
/-- Like `get`, for a `p` known to be in the grid (panics otherwise). -/
def Grid.get! [Inhabited α] (g : Grid α) (p : Pos) : α := (g.get p).get!
def Grid.set (g : Grid α) (p : Pos) (v : α) : Grid α := match g.idx p with
  | some i => { g with data := g.data.set! i v }
  | none => g
def Grid.map (f : α → β) (g : Grid α) : Grid β := ⟨g.x_max, g.y_max, g.data.map f⟩
/-- Every cell with its position, row by row. -/
def Grid.cells (g : Grid α) : Array (Pos × α) :=
  g.data.mapIdx fun i v => (⟨i % g.x_max, i / g.x_max⟩, v)
/-- The cells whose value satisfies `f`, with their position, row by row. -/
def Grid.filter (f : α → Bool) (g : Grid α) : Array (Pos × α) :=
  g.cells.filter (f ·.2)

instance [Monad m] : ForIn m (Grid α) (Pos × α) where
  forIn g init f := do
    let mut acc := init
    for v in g.data, i in [0:g.data.size] do
      match ← f (⟨i % g.x_max, i / g.x_max⟩, v) acc with
      | .done a => return a
      | .yield a => acc := a
    return acc

instance [ToString α] : ToString (Grid α) where toString g := Id.run do
  let mut s := ""
  for (p, t) in g do
    s := s ++ toString t
    if p.x + 1 == g.x_max then s := s.push '\n'
  return s

end Aoc

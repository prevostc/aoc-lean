import Std.Data.HashSet
import Aoc.Lib.Runner

/-! # Day 10: Icy Expanse

Every robot is walled in an area of its own, so it can be numbered inside that area: a robot is
a small graph (`Area`), and the state of a region is one number, the positions of all its robots
written in mixed radix.

* Part 1: robots never get in each other's way, so the answer is the sum of their distances.
* Part 2: A* on the joint state. The estimate is the largest of the exact distances of each
  single robot and of each pair of robots to their shelters.

Both use the same search. The estimate tables are checked before use (a wrong one is dropped),
so how they are computed does not matter for correctness. -/

namespace Aoc.Y2026.Day10

/-! ## The map -/

/-- A region: `w × h` tiles, row by row. -/
structure Board where
  w : Nat
  h : Nat
  tiles : Array Char

def blocks (input : String) : List (List String) :=
  (input.splitOn "\n\n").map fun b => (b.splitOn "\n").filter (· ≠ "")

def Board.ofLines (ls : List String) : Board :=
  ⟨(ls.head?.map String.length).getD 0, ls.length, (ls.flatMap String.toList).toArray⟩

@[inline] def Board.size (b : Board) : Nat := b.w * b.h

@[inline] def Board.tile (b : Board) (i : Nat) : Char := b.tiles.getD i '#'

/-- The cell next to `i` in direction `d` (0 up, 1 down, 2 left, 3 right), or `i` at the edge. -/
@[inline] def Board.nbr (b : Board) (i d : Nat) : Nat :=
  match d with
  | 0 => if b.w ≤ i then i - b.w else i
  | 1 => if i + b.w < b.size then i + b.w else i
  | 2 => if i % b.w ≠ 0 then i - 1 else i
  | _ => if i % b.w + 1 < b.w then i + 1 else i

/-- Where a robot on cell `i` goes when told to move in direction `d`. -/
@[inline] def Board.move (b : Board) (i d : Nat) : Nat :=
  let j := b.nbr i d
  if b.tile j = '#' then i else j

def Board.starts (b : Board) : List Nat := (List.range b.size).filter (b.tile · = '@')

/-! ## The area of a robot -/

/-- Gives cell `j` the next number, unless it has one. `ids` holds numbers plus one. -/
@[inline] def visit (st : Array Nat × Array Nat) (j : Nat) : Array Nat × Array Nat :=
  if st.1.getD j 0 = 0 then (st.1.setIfInBounds j (st.2.size + 1), st.2.push j) else st

/-- Flood fill: `cells` is the queue, `head` the next cell to expand. -/
def fill (b : Board) (st : Array Nat × Array Nat) (head : Nat) : Array Nat × Array Nat :=
  if head < st.2.size ∧ head < b.size then
    let c := st.2.getD head 0
    fill b (visit (visit (visit (visit st (b.move c 0)) (b.move c 1)) (b.move c 2)) (b.move c 3))
      (head + 1)
  else st
termination_by b.size - head

/-- The cells a robot can reach, numbered from 0 (where it starts). -/
structure Area where
  n : Nat
  /-- `moves[4 * a + d]`: where `a` goes in direction `d`. -/
  moves : Array Nat
  /-- The shelter. -/
  goal : Nat

instance : Inhabited Area := ⟨⟨0, #[], 0⟩⟩

@[inline] def Area.step (A : Area) (a d : Nat) : Nat := A.moves.getD (4 * a + d) 0

def Board.area (b : Board) (start : Nat) : Area :=
  let st := fill b ((Array.replicate b.size 0).setIfInBounds start 1, #[start]) 0
  { n := st.2.size
    moves := Array.ofFn (n := 4 * st.2.size) fun k =>
      st.1.getD (b.move (st.2.getD (k.val / 4) 0) (k.val % 4)) 0 - 1
    goal := st.2.findIdx (b.tile · = 'S') }

/-! ## The set of states already expanded -/

/-- A bit set (32 bits a word) when the states are few enough, else a hash set. -/
inductive Seen
  | dense (words : Array Nat)
  | sparse (set : Std.HashSet Nat)

def Seen.empty (n : Nat) : Seen :=
  if n ≤ 4194304 then .dense (Array.replicate (n / 32 + 1) 0) else .sparse ∅

@[inline] def Seen.mem : Seen → Nat → Bool
  | .dense ws, x => ((ws.getD (x / 32) 0).toUInt64 >>> (x % 32).toUInt64) &&& 1 != 0
  | .sparse s, x => s.contains x

@[inline] def Seen.insert : Seen → Nat → Seen
  | .dense ws, x => .dense (ws.modify (x / 32) fun w =>
      (w.toUInt64 ||| ((1 : UInt64) <<< (x % 32).toUInt64)).toNat)
  | .sparse s, x => .sparse (s.insert x)

/-! ## A* -/

/-- Adds `s` to bucket `f`. -/
@[inline] def push (q : Array (Array Nat)) (f s : Nat) : Array (Array Nat) :=
  let q := if f < q.size then q else q ++ Array.replicate (f + 1 - q.size) #[]
  q.modify f (·.push s)

@[inline] def pushNew (est : Nat → Nat) (seen : Seen) (base : Nat) (q : Array (Array Nat))
    (c : Nat) : Array (Array Nat) :=
  if seen.mem c then q else push q (base + est c) c

/-- Pushes the neighbours of `s`, a state of bucket `f`. -/
@[inline] def expandSteps (step : Nat → Nat → Nat) (est : Nat → Nat) (seen : Seen) (f s : Nat)
    (q : Array (Array Nat)) : Array (Array Nat) :=
  let base := f + 1 - est s
  let q := pushNew est seen base q (step s 0)
  let q := pushNew est seen base q (step s 1)
  let q := pushNew est seen base q (step s 2)
  pushNew est seen base q (step s 3)

/-- `q[f]` holds states reached in `f - est s` moves. Buckets are emptied in order, so the
first time `goal` comes out, `f` is its distance. `fuel` bounds the states taken out. -/
@[specialize] def astar (expand : Seen → Nat → Nat → Array (Array Nat) → Array (Array Nat))
    (goal fuel f : Nat) (q : Array (Array Nat)) (seen : Seen) : Option Nat :=
  if h : f < q.size then
    match q[f].back? with
    | none => astar expand goal fuel (f + 1) q seen
    | some s =>
      match fuel with
      | 0 => none
      | fuel + 1 =>
        let q := q.modify f Array.pop
        if seen.mem s then astar expand goal fuel f q seen
        else if s = goal then some f
        else
          let seen := seen.insert s
          astar expand goal fuel f (expand seen f s q) seen
  else none
termination_by (fuel, q.size - f)

/-- The distance from `start` to `goal`, among the states `0 … n - 1`; `h` is the estimate at
`start`. -/
@[inline] def search (expand : Seen → Nat → Nat → Array (Array Nat) → Array (Array Nat))
    (h n start goal : Nat) : Option Nat :=
  astar expand goal (16 * n + 2) h (push #[] h start) (Seen.empty n)

/-! ## Joint states -/

/-- The number of joint states. -/
def total : List Area → Nat
  | [] => 1
  | A :: As => A.n * total As

def encode : List Area → List Nat → Nat
  | A :: As, a :: as => a + A.n * encode As as
  | _, _ => 0

def decode : List Area → Nat → List Nat
  | [], _ => []
  | A :: As, s => (s % A.n) :: decode As (s / A.n)

/-- Every robot gets the instruction `d`. -/
def stepAll (As : List Area) (as : List Nat) (d : Nat) : List Nat :=
  List.zipWith (fun A a => A.step a d) As as

def jointStep (As : List Area) (s d : Nat) : Nat := encode As (stepAll As (decode As s) d)

/-! ## Estimates -/

/-- A lower bound on the moves left, looking at robots `i` and `j` only: `vals[a * nj + b]`
for `i` on `a` and `j` on `b`. A single robot is `i = j` with `nj = 0`. -/
structure Table where
  i : Nat
  j : Nat
  nj : Nat
  vals : Array Nat

@[inline] def Table.value (t : Table) (as : Array Nat) : Nat :=
  t.vals.getD (as.getD t.i 0 * t.nj + as.getD t.j 0) 0

/-- `f i` for every `i < n`. -/
def allBelow (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => f n && allBelow f n

/-- The table is `0` at the shelters and drops by at most one per move: it never overestimates. -/
def Table.ok (As : Array Area) (t : Table) : Bool :=
  let A := As.getD t.i default
  let B := As.getD t.j default
  let na := if t.nj = 0 then 1 else A.n
  let vals := t.vals
  let nj := t.nj
  vals.getD (A.goal * nj + B.goal) 0 == 0 &&
  allBelow (fun a =>
    let row := a * nj
    allBelow (fun b =>
      let v := vals.getD (row + b) 0
      let fine (d : Nat) : Bool := v ≤ vals.getD (A.step a d * nj + B.step b d) 0 + 1
      fine 0 && fine 1 && fine 2 && fine 3) B.n) na

/-- The table if it passes the check, else one that says nothing. -/
def Table.checked (As : Array Area) (t : Table) : Table :=
  if t.ok As then t else { t with vals := #[] }

def estimate (ts : Array Table) (as : Array Nat) : Nat :=
  ts.foldl (fun m t => max m (t.value as)) 0

/-- Sets `p` to `d` and queues it, if that is shorter than what it has. -/
@[inline] def relax (d : Nat) (st : Array Nat × Array Nat) (p : Nat) : Array Nat × Array Nat :=
  let (dist, queue) := st
  if d < dist.getD p 0 then (dist.setIfInBounds p d, queue.push p) else (dist, queue)

/-- Breadth first search from the states of `queue`; `expand s d` relaxes the neighbours of `s`
with distance `d`. -/
@[specialize] def bfs (expand : Nat → Nat → Array Nat × Array Nat → Array Nat × Array Nat) :
    Nat → Nat → Array Nat × Array Nat → Array Nat
  | 0, _, st => st.1
  | fuel + 1, head, (dist, queue) =>
    if head < queue.size then
      let s := queue.getD head 0
      let d := dist.getD s 0 + 1
      bfs expand fuel (head + 1) (expand s d (dist, queue))
    else dist

/-- Distances to the shelter of one robot (moves can be undone, so from the shelter). -/
def distances (A : Area) : Array Nat :=
  bfs (fun s d st =>
      relax d (relax d (relax d (relax d st (A.step s 0)) (A.step s 1)) (A.step s 2)) (A.step s 3))
    A.n 0 ((Array.replicate A.n 1000000).setIfInBounds A.goal 0, #[A.goal])

/-- The states of one robot that lead to `b` by `d`: `b` itself if it is blocked, and the cell
behind `b`. -/
@[inline] def before (A : Area) (b d : Nat) : Array Nat :=
  let c := A.step b (d ^^^ 1)
  let r := if A.step b d = b then #[b] else #[]
  if c ≠ b ∧ A.step c d = b then r.push c else r

/-- `before A b d` for all `b` and `d`, at `4 * b + d`. -/
def befores (A : Area) : Array (Array Nat) :=
  Array.ofFn (n := 4 * A.n) fun k => before A (k.val / 4) (k.val % 4)

/-- Relaxes the joint states `a * m + b`, for `a` in `as` and `b` in `bs`. -/
@[inline] def relaxAll (m dist : Nat) (as bs : Array Nat) (st : Array Nat × Array Nat) :
    Array Nat × Array Nat :=
  as.foldl (fun st a =>
    let row := a * m
    bs.foldl (fun st b => relax dist st (row + b)) st) st

/-- Distances to the shelters of two robots together, backwards from the shelters. -/
def pairDistances (A B : Area) (pa pb : Array (Array Nat)) : Array Nat :=
  let m := B.n
  let start := A.goal * m + B.goal
  bfs (fun s dist st =>
      let a := 4 * (s / m)
      let b := 4 * (s % m)
      let st := relaxAll m dist (pa.getD a #[]) (pb.getD b #[]) st
      let st := relaxAll m dist (pa.getD (a + 1) #[]) (pb.getD (b + 1) #[]) st
      let st := relaxAll m dist (pa.getD (a + 2) #[]) (pb.getD (b + 2) #[]) st
      relaxAll m dist (pa.getD (a + 3) #[]) (pb.getD (b + 3) #[]) st)
    (A.n * m) 0 ((Array.replicate (A.n * m) 1000000).setIfInBounds start 0, #[start])

def singleTable (As : Array Area) (i : Nat) : Table :=
  Table.checked As ⟨i, i, 0, distances (As.getD i default)⟩

def pairTable (As : Array Area) (i j : Nat) : Table :=
  let A := As.getD i default
  let B := As.getD j default
  Table.checked As ⟨i, j, B.n, pairDistances A B (befores A) (befores B)⟩

/-- The pairs of robots whose table is small enough. -/
def smallPairs (As : Array Area) : List (Nat × Nat) :=
  (List.range As.size).flatMap fun j =>
    ((List.range j).filter fun i => (As.getD i default).n * (As.getD j default).n ≤ 131072).map
      fun i => (i, j)

/-- With three robots or more: one table per small pair, which covers each robot of the pair, and
one per robot left alone. Big tables are built in parallel. -/
def tables (As : Array Area) : Array Table :=
  let pairs := if As.size < 3 then [] else smallPairs As
  let alone := (List.range As.size).filter fun i => !pairs.any fun p => p.1 == i || p.2 == i
  let tasks := pairs.map fun (i, j) =>
    if (As.getD i default).n * (As.getD j default).n < 4096 then Task.pure (pairTable As i j)
    else Task.spawn fun _ => pairTable As i j
  (tasks.map Task.get ++ alone.map (singleTable As)).toArray

/-! ## The answers -/

def Board.areas (b : Board) : List Area := b.starts.map b.area

/-- Part 1: each robot walks to its shelter on its own. -/
def solve1 (b : Board) : Nat :=
  b.areas.foldl (fun sum A =>
    sum + (search (expandSteps A.step fun _ => 0) 0 A.n 0 A.goal).getD 0) 0

/-- Pushes the states `a + n * b`, for `a` in `as` and `b` in `bs`, estimated from `da` and
`db`. -/
@[inline] def pushPairs (n base : Nat) (da db : Array Nat) (seen : Seen) (as bs : Array Nat)
    (q : Array (Array Nat)) : Array (Array Nat) :=
  as.foldl (fun q a =>
    bs.foldl (fun q b =>
      let c := a + n * b
      if seen.mem c then q else push q (base + max (da.getD a 0) (db.getD b 0)) c) q) q

/-- Part 2 for two robots: A* backwards, from the shelters to the starts, which visits half as
many states. The estimate is the distance back to the start. -/
def solveTwo (A B : Area) (ta tb : Table) : Option Nat :=
  let n := A.n
  let m := B.n
  let da := ta.vals
  let db := tb.vals
  let pa := befores A
  let pb := befores B
  search (fun seen f s q =>
      let a := s % n
      let b := s / n % m
      let base := f + 1 - max (da.getD a 0) (db.getD b 0)
      let ka := 4 * a
      let kb := 4 * b
      let q := pushPairs n base da db seen (pa.getD ka #[]) (pb.getD kb #[]) q
      let q := pushPairs n base da db seen (pa.getD (ka + 1) #[]) (pb.getD (kb + 1) #[]) q
      let q := pushPairs n base da db seen (pa.getD (ka + 2) #[]) (pb.getD (kb + 2) #[]) q
      pushPairs n base da db seen (pa.getD (ka + 3) #[]) (pb.getD (kb + 3) #[]) q)
    (max (da.getD A.goal 0) (db.getD B.goal 0)) (total [A, B])
    (encode [A, B] [A.goal, B.goal]) 0

/-- Pushes the neighbours of the joint state `s`, decoding it only once. -/
@[inline] def expandMany (As : List Area) (ts : Array Table) (seen : Seen) (f s : Nat)
    (q : Array (Array Nat)) : Array (Array Nat) :=
  let as := decode As s
  let base := f + 1 - estimate ts as.toArray
  let go (q : Array (Array Nat)) (d : Nat) : Array (Array Nat) :=
    let next := stepAll As as d
    let c := encode As next
    if seen.mem c then q else push q (base + estimate ts next.toArray) c
  go (go (go (go q 0) 1) 2) 3

def solveMany (As : List Area) : Option Nat :=
  let ts := tables As.toArray
  search (expandMany As ts) (estimate ts (decode As 0).toArray) (total As) 0
    (encode As (As.map (·.goal)))

def solve2 (b : Board) : Nat :=
  let r := match b.areas with
    | [A, B] =>
      -- the tables for the way back: distances to the starts, state 0 of each area
      let back : Array Area := #[{ A with goal := 0 }, { B with goal := 0 }]
      solveTwo A B (singleTable back 0) (singleTable back 1)
    | As => solveMany As
  r.getD 0

def answer (solve : Board → Nat) (input : String) : Nat :=
  (blocks input).foldl (fun product ls => product * solve (Board.ofLines ls)) 1

def part1 (input : String) : Nat := answer solve1 input

/-- The regions are independent: part 2 solves them in parallel. -/
def part2 (input : String) : Nat :=
  let tasks := (blocks input).map fun ls => Task.spawn fun _ => solve2 (Board.ofLines ls)
  tasks.foldl (fun product t => product * t.get) 1

end Aoc.Y2026.Day10

def main : List String → IO UInt32 := Aoc.run Aoc.Y2026.Day10.part1 Aoc.Y2026.Day10.part2

import Aoc.Y2026.Day02.Proofs

/-! What the solutions guarantee: the only file to read. `aoc check 2` lists its
theorems, ✓ once proved without `sorry`. -/

namespace Aoc.Y2026.Day02.Spec

export Aoc.Y2026.Day02 (part1 part2)

/-- The colours of the waypoints, which repeat forever: `roygbvroygbv…`. -/
def colors : List Char := ['r', 'o', 'y', 'g', 'b', 'v']

/-- `prog` is the robot's program in `input`. -/
structure InputSpec (input : String) (prog : List Char) : Prop where
  /-- Its letters, perhaps followed by a newline. -/
  parsed : input.toList = prog ∨ input.toList = prog ++ ['\n']
  /-- Each one is one of the six colours. -/
  letters : ∀ c ∈ prog, c ∈ colors

/-- The colour of waypoint `k`. The robot starts at waypoint `0`, which is red. -/
def waypoint (k : Nat) : Char := colors[k % 6]!

/-- The very next waypoint of colour `c` after waypoint `cur`: the first of colour `c` among the
six waypoints that follow it (the colours repeat every six waypoints, so one of them is). -/
def move (cur : Nat) (c : Char) : Nat :=
  ((List.range' (cur + 1) 6).find? (waypoint · == c)).getD 0

/-- The distance the robot travels following `prog` from waypoint `cur`: each instruction takes
it to the very next waypoint of that colour. -/
def distance (cur : Nat) : List Char → Nat
  | [] => 0
  | c :: rest =>
    let nxt := move cur c
    (nxt - cur) + distance nxt rest

/-- Starting at the red waypoint `0`, `prog` makes the robot travel the distance `n`. -/
structure Part1Spec (prog : List Char) (n : Nat) : Prop where
  result : n = distance 0 prog

theorem part1_correct (input : String) (prog : List Char) (h : InputSpec input prog) :
    Part1Spec prog (part1 input) := by from_proofs Proofs.part1_ok

/-- Starting at the red waypoint `0`, `n` is the longest distance the robot can travel with the
instructions of `prog` rearranged. -/
structure Part2Spec (prog : List Char) (n : Nat) : Prop where
  /-- Some rearrangement of `prog` travels `n`... -/
  reached : ∃ prog', prog'.Perm prog ∧ distance 0 prog' = n
  /-- ...and none travels further. -/
  maximal : ∀ prog', prog'.Perm prog → distance 0 prog' ≤ n

theorem part2_correct (input : String) (prog : List Char) (h : InputSpec input prog) :
    Part2Spec prog (part2 input) := by from_proofs Proofs.part2_ok

end Aoc.Y2026.Day02.Spec

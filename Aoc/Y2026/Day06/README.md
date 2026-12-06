# Day 6: how `Solution.lean` works, and why it is correct

The puzzle gives the wires of a square grid of lights, with the ids scrambled. Part 1 asks for the
id of the middle light. Part 2 asks where light 2026 sits, in a frame fixed by the positions of
lights 1, 2 and 3. Nothing says where any light is, nor how the grid is turned or flipped.

| | `Manual.lean` | `Solution.lean` |
|---|---|---|
| Idea | peel the corners off layer by layer (part 1); paint the full grid (part 2) | two breadth-first searches, then arithmetic |
| Part 1 | 1.3 ms | 186 µs |
| Part 2 | 129 ms (a 5000-wide painted grid) | 187 µs |
| Proved against `Spec.lean` | no | yes, both parts, no `sorry` |

Timings are medians from `aoc bench 6` (native, `-O3`).

## The idea in one picture

On a grid, the length of the shortest wire path between two lights is their Manhattan distance.
So distances to two well-chosen corners are enough to recover coordinates.

```
 a ─────── side ─────── b          a = a corner (degree 2)
 │                      │          b = the nearest other corner
 │          ·           │          side = N - 1 = dist(a, b)
 │       middle         │
 │    dA = dB = side    │          for a light v at column s, row t (in a's frame):
 │                      │            dA = s + t
 c                      d            dB = (side - s) + t
```

Solving these two equations for `s` and `t`:

```
s = (dA - dB + side) / 2
t = (dA + dB - side) / 2
```

The middle light is the only one with `dA = dB = side`: `s = side / 2` and `t = side / 2`.

## Pipeline

```mermaid
flowchart LR
  A["input text<br/>(bytes)"] --> B["readEdges<br/>flat edge array"]
  B --> C["ofEdges<br/>adjacency arrays,<br/>no duplicates"]
  C --> D["firstCorner<br/>nearestCorner<br/>(degree = 2)"]
  D --> E["bfs from a<br/>bfs from b<br/>(dA, dB)"]
  E --> F1["firstMiddle<br/>dA = dB = side"]
  E --> F2["Frame.s, Frame.t<br/>coordinates"]
  F2 --> G["locate<br/>try the 8 turns"]
  F1 --> P1(["part1"])
  G --> P2(["part2"])
```

| Function | Role |
|---|---|
| `readEdges` | One pass over the bytes (`IntAscii.foldTokens2`). A number ended by `-` is the key of its line; every other number is pushed with the key. A line `5-7,6,2` gives `5,7  5,6  5,2`. |
| `ofEdges` (`link`, `buildFrom`) | Inserts each edge both ways into `Array (Array Nat)`, skipping duplicates. |
| `parse` | `adj[i]` is the neighbours of light `i`; ids that never appear get `#[]`. |
| `bfs adj s` | Level-by-level search. `scanNbrs` and `scanLevel` are its two inner loops. Unreached lights keep `adj.size` as "infinity". |
| `firstCorner`, `nearestCorner` | A corner is a light with exactly two neighbours. `b` is the corner of least `dA`, other than `a`. |
| `Frame` | `a`, `b`, `dA`, `dB`. This is all part 2 needs. |
| `firstMiddle` | First light with `dA = dB = side`. |
| `Frame.s`, `Frame.t` | The two formulas above. |
| `turns` | The 8 ways to rotate or flip the frame. |
| `locate` | Finds the one turn that sends lights 1, 2, 3 to their given positions, then places light `q`. |

## Part 2: from the frame of `a` to the puzzle's frame

`Frame.s` and `Frame.t` put `a` at `0,0` and `b` at `side,0`. The puzzle's frame is some rotation
or reflection of that, plus a shift. There are 8 rotations and reflections (`turns`). For each one,
light `k` lands at

```
place k = p1 + (s k - s 1) * u + (t k - t 1) * w
```

where `p1` is where light 1 must be, and `(u, w)` is the turn. `locate` keeps the first turn for
which lights 2 and 3 also land on their anchors, and returns the position of the wanted light.

Two facts make this safe:

- `orient` (in `Parts.lean`) proves that the true layout is one of the 8 turns of the frame of
  `a` and `b`. It splits on which side of the grid each corner is on and lets `omega` close each
  case.
- `locate_spec` (in `Locate.lean`) proves that the turn `find?` picks gives the same place for
  every light as the true turn. For the real anchors (47,30), (29,59), (56,35) the check reduces
  to a determinant of ±351, which is non-zero, so two different turns can never both match.
  Lean proves it by `omega` over the 64 pairs of turns.

## What is proved

`Spec.lean` states two theorems (`part1_correct`, `part2_correct`). Their statements are frozen;
the only edit was replacing `by sorry` by `by from_proofs1` / `by from_proofs2`, two macros that
call the proofs below. `aoc check 6` shows both as proved, and `#print axioms` lists only
`propext`, `Classical.choice` and `Quot.sound`.

```mermaid
flowchart TD
  Spec["Spec.lean<br/>part1_correct, part2_correct"] --> Proofs["Proofs.lean<br/>part1_ok, part2_ok, macros"]
  Proofs --> Locate["Locate.lean<br/>locate returns the right place"]
  Proofs --> Parse["Parse.lean<br/>parse gives the adjacency"]
  Parse --> IntAscii["Aoc/Lib/IntAscii<br/>the number reader"]
  Locate --> Parts["Parts.lean<br/>middle_spec, orient"]
  Parts --> Frame["Frame.lean<br/>frame_spec, dA and dB are Manhattan"]
  Frame --> Degree["Degree.lean<br/>corners are exactly degree 2"]
  Frame --> Bfs["Bfs.lean<br/>bfs_get: bfs equals any valid D"]
  Frame --> Scans["Scans.lean<br/>firstCorner, nearestCorner, firstMiddle"]
  Degree --> Model["Model.lean<br/>Layout gives a coordinate model"]
  Model --> Defs["Defs.lean<br/>Line, Light, Linked, Adj"]
  Parse --> Defs
  Bfs --> Sol["Solution.lean"]
  Scans --> Sol
  Defs --> Sol
```

An arrow means "imports".

The proof is built around three ideas.

1. A `Model` is the grid seen as a function `g c r` (the light at column `c`, row `r`) with three
   facts: it hits every light, it is injective, and two lights are linked exactly when their cells
   are one step apart. Any `Layout` from the Spec gives a `Model` (`Layout.model`).
2. `bfs_get` is a generic theorem. If a function `D` satisfies a few local properties (zero at the
   source, each neighbour differs by at most one, each non-source light has a neighbour one
   closer), then `bfs adj s` equals `D` everywhere. It is applied with `D` being the Manhattan
   distance in the model.
3. With `dA` and `dB` known to be Manhattan distances, everything else is arithmetic: a light has
   two neighbours exactly when its cell is a corner (`size_two_iff`), the middle is the cell with
   `dA = dB = side` (`middle_spec`), and `s`, `t` recover the cell (`frame_spec`). All of these are
   closed by `omega`, after a case split on the literal values.

Parsing is proved separately (`parse_adj`): `IntAscii.foldTokens2_eq` shows the byte loop is a
fold over the plain list of tokens, the text printed from the lines is shown to give the tokens
`a-`, `b,`, `c` and so on, and `ofEdges_spec` turns the pairs into `Adj lines (parse input)`,
meaning the right size, the right neighbours and no duplicates.

Two facts about any layout of the same input are also proved, so the odd-side assumption of the
Spec is enough: all layouts have the same side `N`, and `N` is odd and at least 3.

## What is not proved, or only tested

- The Spec is the trusted base. If `Spec.lean` mis-states the puzzle, the proof is of the wrong
  thing. Example tests (`tests/cases.tsv`) check the Spec against the puzzle's own example.
- `Part2Spec` only speaks about inputs that contain light 2026. The example has none, so
  `part2` has a second branch for it, with the example's anchors (`(11,20)`, `(10,22)`, `(12,20)`
  for lights 1, 2, 3, asking for light 7). That branch is covered by the example test only, not by
  a proof.
- When the input is not a valid grid, `part1` returns `0` and `part2` returns `""`. The Spec's
  hypotheses exclude those cases, and the proof shows that `frame` then succeeds.
- Speed is measured, not proved. The whole project builds with no warning.

## The number reader

`Aoc/Lib/IntAscii.lean` (used by Days 1 to 4 too) folds over the numbers of a text, each with
the byte that ends it (the end of the text counts as `\n`), with one or two accumulators. Its
theorems `foldTokens_eq` and `foldTokens2_eq` say the fold is `List.foldl` over the plain list
`tokens`; `tokens_number_sep` and `string_bytes` help to prove a reader against printed text.
The two-accumulator version exists for speed: a fold with one pair as state, or a step function
returning a pair, allocates a pair per number and was about 30% slower here. Splitting the step in
two functions that each return one value lets the compiler inline them, and the speed is the
same as a hand-written loop.

## Running it

```bash
aoc test 6    # the example: part 1 gives 6, part 2 gives 12,22
aoc check 6   # the two Spec theorems
aoc bench 6   # timings; also updates the top-level README
```

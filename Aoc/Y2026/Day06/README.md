# Day 6: how `Solution.lean` works, and why it is correct

The puzzle gives the wires of a square grid of lights, with the ids scrambled. Nothing says where
any light is, nor how the grid is turned or flipped.

- **Part 1:** the id of the middle light.
- **Part 2:** the puzzle gives the positions of lights 1, 2 and 3 on the plane; where is light 2026?

| | `Manual.lean` | `Solution.lean` |
|---|---|---|
| Idea | peel the corners off layer by layer (part 1); paint the full grid (part 2) | two breadth-first searches, then arithmetic |
| Part 1 | 1.3 ms | 186 µs |
| Part 2 | 129 ms (a 5000-wide painted grid) | 187 µs |
| Proved against `Spec.lean` | no | yes, both parts, no `sorry` |

Timings are medians from `aoc bench 6` (native, `-O3`).

# The algorithm

```mermaid
flowchart LR
  A["input text<br/>(bytes)"] --> B["parse<br/>adjacency arrays"]
  B --> C["frame<br/>corners a, b<br/>BFS dA, dB"]
  C --> P1["part 1<br/>firstMiddle"]
  C --> P2["part 2<br/>Frame.s, Frame.t<br/>then locate"]
```

## Common steps: parse, corners, distances

1. **Parse.** `readEdges` reads the numbers in one pass over the bytes (`IntAscii.foldTokens2`): a
   number ended by `-` is the key of its line, every other number is pushed with the key, so a
   line `5-7,6,2` gives the edges `5-7`, `5-6`, `5-2`. `ofEdges` inserts each edge both ways into
   `adj : Array (Array Nat)`, without duplicates.
2. **Corners.** A corner is a light with exactly two neighbours. `a` is the first corner (by id).
   `b` is the corner other than `a` with the smallest distance to `a`, found with a first BFS.
3. **Distances.** `dA` and `dB` are the BFS distances from `a` and from `b`. `bfs` works level by
   level; an unreached light keeps `adj.size` as its distance.

On a grid the shortest wire path between two lights is their Manhattan distance, so `dA` and `dB`
give coordinates in a frame of our own (`a` at `(0, 0)`, `b` at `(side, 0)`, `side = N - 1`):

```
 a ─────── side ─────── b          light v at column s, row t:
 │                      │            dA = s + t
 │       middle         │            dB = (side - s) + t
 │    dA = dB = side    │
 c                      d          hence
                                     s = (dA - dB + side) / 2      (Frame.s)
                                     t = (dA + dB - side) / 2      (Frame.t)
```

## Part 1: the middle light

The middle is at `s = t = side / 2`, which is the only light with `dA = dB = side`.
`firstMiddle` scans the lights by id and returns the first one that has neighbours and
`dA = dB = side`.

## Part 2: where is light 2026?

The puzzle's plane differs from our frame `(s, t)` by a shift and by one of 8 symmetries of the
square (4 rotations, 4 mirrors). Part 2 finds both from the known lights 1, 2, 3.

1. **The shift.** Measure from light 1, which the puzzle puts at `p1`:

   ```
   place k = p1 + (s k - s 1) * u + (t k - t 1) * w        (Frame.place)
   ```

   `(u, w)` says where one step of `s` and one step of `t` go. It is one of the 8 `turns`:
   `u` and `w` are two perpendicular unit steps, `(±1,0)` with `(0,±1)`, or `(0,±1)` with `(±1,0)`.

2. **The symmetry.** `locate` tries the 8 turns in order and keeps the first for which
   `place 2 = p2` and `place 3 = p3`; it returns `place q` for the wanted light. Light 2 alone can
   fit two turns when it sits on a mirror axis of the frame; light 3 breaks the tie. For the real
   anchors `(47,30)`, `(29,59)`, `(56,35)`, the vectors `p2 - p1 = (-18,29)` and
   `p3 - p1 = (9,5)` have cross product `-18 * 5 - 29 * 9 = -351`, which is not zero, so they are
   not in line and exactly one turn matches.

**Example** (the puzzle's 3×3). The corners are 2, 3, 4, 7. `a = 2`; the corners 4 and 7 are both at
distance 2 and the first is kept, so `b = 4`, `side = 2`. Our frame:

```
          s=0  s=1  s=2
   t=0     2    9    4
   t=1     5    6    1          part 1: light 6 is the middle
   t=2     7    8    3
```

The example gives lights 1, 2, 3 at `(11,20)`, `(10,22)`, `(12,20)` and asks for light 7. Light 1
is at `(2,1)` in our frame, so lights 2 and 3 are at `(-2,-1)` and `(0,1)` from it, and must land at
`(-1,2)` and `(1,0)` from `p1`. Only `u = (0,-1)`, `w = (1,0)` does it: a light at `(s, t)` from
light 1 lands at `(t, -s)` from `p1`. Light 7 is at `(-2,1)` from light 1, so it lands at
`(11,20) + (1,2) = (12,22)`, the answer of the example test.

# The proof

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

An arrow means "imports". The proof is built around three ideas.

1. **A model of the grid** (`Model.lean`). A `Model` is the grid seen as a function `g c r` (the
   light at column `c`, row `r`) with three facts: it hits every light, it is injective, and two
   lights are linked exactly when their cells are one step apart. Any `Layout` from the Spec gives
   a `Model` (`Layout.model`).
2. **The BFS is the Manhattan distance** (`Bfs.lean`, `Frame.lean`). `bfs_get` is a generic theorem:
   if a function `D` satisfies a few local properties (zero at the source, each neighbour differs
   by at most one, each non-source light has a neighbour one closer), then `bfs adj s` equals `D`
   everywhere. It is applied with `D` the Manhattan distance in the model.
3. **The rest is arithmetic.** With `dA` and `dB` known, a light has two neighbours exactly when its
   cell is a corner (`size_two_iff`), and `s`, `t` recover the cell (`frame_spec`). All of these
   are closed by `omega` after a case split on the literal values.

**Part 1.** `middle_spec`: the cell `(N/2, N/2)` has `dA = dB = side`, and no other cell does, so
`firstMiddle` returns it.

**Part 2.** Two facts make `locate` safe:

- `orient` (`Parts.lean`): whatever the real layout is, it is one of the 8 turns of our frame. The
  proof splits on which side of the grid each of the corners `a` and `b` is on (their column and
  row are in `{0, N-1}`: 16 cases, 8 of them impossible) and gives the turn for each.
- `locate_spec` (`Locate.lean`): if the true turn puts lights 2 and 3 on the anchors, the turn
  `find?` picks gives the same place to every light. This is the uniqueness argument above, done
  by `omega` over the 64 pairs of turns.

**Parsing.** `parse_adj`: `IntAscii.foldTokens2_eq` shows the byte loop is a fold over the plain
list of tokens, the text printed from the lines is shown to give the tokens `a-`, `b,`, `c` and so
on, and `ofEdges_spec` turns the pairs into `Adj lines (parse input)`: the right size, the right
neighbours, no duplicates.

**Layouts.** All layouts of the same input have the same side `N`, and `N` is odd and at least 3,
so the odd-side assumption of the Spec is enough.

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

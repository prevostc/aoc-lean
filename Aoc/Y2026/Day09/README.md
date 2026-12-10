# Day 9

Traces `| - F 7 L J`, obstructions `#`, damaged traces `.`. Part 1 deduces what can be deduced;
part 2 repairs every `.` so that all the traces form **one** closed loop.

```
input             part 1            part 2
...#..            F-7#F7            F-7#F7
......            L.....            L7|FJ|
F...F.     →      F..JF.     →      FJLJFJ
L..7..            L..7..            L7F7L7
......            F.....            FJ|L7|
...#..            L-J#LJ            L-J#LJ
```

## 1. Each tile is the set of what it may still be

A tile is a 7-bit mask: one bit per trace, plus bit 6 for an obstruction.

```
bit   0   1   2   3   4   5   6
      |   -   F   7   L   J   #

 .  = 0111111   (any trace)
 F  = 0000100
 #  = 1000000
```

The four directions are numbered so that the opposite of `d` is `d xor 1`:

```
          0
          ↑
    2  ←  ·  →  3
          ↓
          1
```

Two tables, computed once, say everything about the shapes:

- **`suppTab[d][m]`**: the tiles that *agree*, in direction `d`, with at least one option of a
  neighbour whose mask is `m`. Two tiles agree when one connects towards the other exactly when
  the other connects back.

  ```
  F next to 7 (F on the left)   F →  ← 7   agree: both connect
  F next to |                   F →    |   no: F connects, | does not
  | next to |                   |      |   agree: neither connects
  ```

- **`forcedTab[m]`**: the directions that *every* option of `m` goes to.

  ```
  {L, |}   both go up      → forced: ↑
  {F, 7}   both go down    → forced: ↓
  {F, J}   nothing common  → forced: none
  ```

## 2. Part 1: remove what has no support

Off the board counts as an obstruction. A trace stays on a tile only if, in each of the four
directions, *something still possible* next to it agrees with it. Removing an option can leave a
neighbour without support, so it goes back to the queue, and so on until nothing moves
(arc consistency).

The top-left corner of the example:

```
   #####          off the board above and on the left:
   # . . .        the tile can't go ↑ nor ←
   # . . .
                  | - F 7 L J
                  ✗ ✗ ✓ ✗ ✗ ✗      → only F is left
```

Then, the tile just left of the top obstruction can't go ↑ nor → (into `#`): only `7`. And the
one between them gets an `F` coming from the left and a `7` coming from the right: only `-`.

```
F..#..       F.7#..       F-7#..
......   →   ......   →   ......   →  …  until nothing changes
F...F.       F...F.       F...F.
```

The answer counts the tiles left with a single option. This is exactly the spec's `Deduced`: the
largest possibilities where everything fits.

## 3. Part 2: a single loop

After part 1, almost every tile left has two options that **share a direction**: `{L, |}` goes up
whatever happens. Those forced directions draw **chains** on the board:

```
   ┌──┐
   │  │       ── │ ┌ ┐ └ ┘   forced connections
   │  └──┐
   a     b    a and b: the two ends of a chain
```

### Cutting chains

If the two ends of a chain are **next to each other**, connecting them would close the chain into
a loop. That loop is too small (it doesn't hold every trace), so it is not *the* loop: the options
of `a` that point at `b`, and those of `b` that point at `a`, are dropped.

```
 ┌─────┐            ┌─────┐
 │     │            │     │
 a     │     →      a     │      a ↓ b would close the loop: a can't go ↓,
 b ────┘            b ────┘      b can't go ↑
```

Each drop can decide tiles and lengthen other chains, so propagation runs again, then cutting
again, until nothing changes (6 rounds on the input).

### Rings

A chain that already closes on itself, but doesn't go through every trace, means this board has
no solution:

```
 ┌──┐
 │  │     a closed ring of 4 tiles, while the loop has 19 000: dead end
 └──┘
```

### Search

On the input, these rules decide almost everything. What's left is a depth-first search: take the
tile with the fewest options, try each one, propagate and cut again around it, go on. A dead end
(a tile with no option, a small ring) goes back to the last choice.

```
            tile with {L, |}
             /          \
        try L           try |
          │               │
     propagate+cut   propagate+cut
          │               │
        ✗ ring          next tile …
```

When every tile has a single option, two checks accept the board:

- **`valid`**: each tile is a trace or `#`, agrees with the input (a `.` became a trace, the rest
  stayed) and with its neighbours.
- **`oneLoop`**: from the first trace, following the connections comes back to it after going
  through **every** trace, each once.

```
  start → → → → ┐
  ↑             ↓        every trace visited once, back at the start:
  ↑  ← ← ← ← ← ┘        a single loop
```

## 4. Why it is right

The proofs (`Proofs/`) all rest on one picture:

```
   a set of tiles, closed under the connections   ┌──────────┐
   (every connection of a tile in it leads        │  ┌──┐    │
   inside it), holding one trace of the loop …    │  │  │    │
                                                  │  └──┘    │
   … holds the whole loop.                        └──────────┘
```

A cut chain closed into a loop, or a small ring, would be such a set with fewer tiles than the
loop: impossible on the working board. So the loop rules never remove anything from it,
propagation neither, the search always finds a board when the spec promises one, and what
`valid` and `oneLoop` accept is a repair with a single loop.

```bash
aoc test 9 && aoc check 9
```

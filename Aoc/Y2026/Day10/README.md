# Day 10: Icy Expanse

Robots `@` in mazes of crystals `#` must all reach a shelter `S`. The answer is the product,
over all regions, of the fewest instructions needed.

```
        Part 1: one robot at a time            Part 2: broadcast to all robots

              "robot 2, go right"                        "everyone, go right"

        #######  #######  #######              #######  #######  #######
        #@#...#  #.@...#  #@....#              #@#...#  #.@...#  #.@...#
        #.#.#.#  #.###.#  #.#####              #.#.#.#  #.###.#  #.#####
                                               ↑ blocked: stays
```

## The one thing to notice

Crystals cut each region into separate **areas**, with exactly one robot and one shelter each.
The puzzle text never says so, but every input does (`Region.Isolated` in the spec).

```
   one region               =       area A    +     area B    +     area C

   ###################              #######         #######         #######
   #@#...#@....#@....#              #@#...#         #@....#         #@....#
   #.#.#.#.###.#.#####              #.#.#.#         #.###.#         #.#####
   #...#.#.#.#.#.#...#              #...#.#         #.#.#.#         #.#...#
   #.#####.#.#.#.#.#.#              #.#####         #.#.#.#         #.#.#.#
   #....S#...#S#...#S#              #....S#         #...#S#         #...#S#
   ###################              #######         #######         #######
```

So two robots can never meet, and each one can be described on its own: its cells are numbered
`0, 1, 2, …` by a flood fill, with a small table of where each move leads.

## Part 1: add up the distances

Nobody is ever in the way, so each robot just walks its shortest path:

```
   robot A: DDDDRRRR        8
   robot B: RRRRDDDD        8
   robot C: DDDDRRUURRDD   12
                          ───
                           28
```

## Part 2: search all robots at once

Now one instruction moves everybody. A **state** is where all the robots are, packed into a
single number:

```
   (a, b, c)    →    a  +  nA·b  +  nA·nB·c          nA = number of cells of area A
```

We want the shortest path from the start state to the "all in shelters" state. The catch is the
number of states:

```
    1 robot    ▏                                   31
    2 robots   ▏                                  961
    4 robots   ▎                              923 521
   12 robots   ████████████████████  582 622 237 229 761
```

### A*: look at the promising states first

Each state gets a **score**: moves made so far, plus an optimistic guess of the moves left.
States wait in one bucket per score, and the lowest bucket is emptied first.

```
   score       27        28        29        30
             ┌────┐    ┌────┐    ┌────┐    ┌────┐
             │ ●● │    │ ●●●│    │ ●  │    │    │
             │ ●●●│    │ ●● │    │    │    │    │
             └────┘    └────┘    └────┘    └────┘
               ↑
           take from here; neighbours go into this bucket or a later one
```

As long as the guess is never too high, the first time the goal comes out, its path is a
shortest one.

### Why a better guess means a faster search

A* has to explore every state whose score is below the true answer. If the guess is far too
low, lots of useless states look promising. The closer the guess, the fewer states.

The obvious guess is *"look at the farthest robot"*. Here are two robots in two corridors:

```
   A:  # @ . S #            A alone needs  → →     2 moves
   B:  # . . S @ . #        B alone needs  ←       1 move

   guess: max(2, 1) = 2
```

But they receive the **same** instructions, so what helps one undoes the other. The real
answer is 5:

```
                  start      ←          ←          ←          →          →
   A:             @ . S      @ . S      @ . S      @ . S      . @ S      . . @
   B:             . . S @ .  . . @ . .  . @ S . .  @ . S . .  . @ S . .  . . @ . .
                             A is blocked by its wall, waiting    both on S ✓
```

Solving **A and B together** finds that 5. The guess based on one robot at a time can't: it
never sees the conflict.

### The guess: solve every pair first

With 12 robots, solving them all together is the hard problem. But solving them **two at a
time** is easy: two areas of 17 cells make only 289 states. So we solve all 66 pairs first and
write down the answers.

Then, for any state, each pair says *"we need at least this many moves"*. All of them must be
satisfied, so we take the largest:

```
   pair A+B  says  at least 14
   pair A+C  says  at least 18   ◀── the guess
   pair B+C  says  at least  9
```

On the input, states explored with each guess:

| Region | Robots | Answer | Farthest robot | Worst pair |
|:---:|:---:|:---:|---:|---:|
| 1 | 4 | 27 | ~4 000 | **~80** |
| 2 | 12 | 23 | ~21 000 | **~500** |
| 3 | 5 | 29 | ~24 000 | **~600** |
| 4 | 3 | 79 | ~58 000 | **~800** |

### Two robots: walk backwards

With two robots, the pair table *is* the whole puzzle, so it can't help. But searching from the
shelters back to the start visits half as many states:

```
   forwards    start ●━━━━━━━━━━━━━━━━━━━▶ ◎ shelters     ~113 000 states
   backwards   start ◎ ◀━━━━━━━━━━━━━━━━━━━● shelters      ~61 000 states
```

### Regions in parallel

Regions don't depend on each other, so each gets its own thread. The total is about as long as
the slowest one:

```
   region 1   ██                        0.5 ms     (4 robots)
   region 2   ██████████                2.4 ms    (12 robots)
   region 3   █████                     1.1 ms     (5 robots)
   region 4   █████████████             3.1 ms     (3 robots)
   region 5   ███████████████████       4.6 ms     (2 robots)
              ─────────────────────
   total      ████████████████████      4.8 ms
```

## Speed

Median on my input:

| | `Manual.lean` | `Solution.lean` | |
|---|---:|---:|---:|
| Part 1 | 0.98 ms | 0.65 ms | 1.5× |
| Part 2 | 43.8 ms | 4.8 ms | 9× |

`Manual.lean` only keeps the 100 best states at each step. That finds the right answer on this
input, but nothing guarantees it on another. `Solution.lean` is **proved** to return the minimum.

## Why it is right

[`Spec.lean`](Spec.lean) states what the answers mean, and is the only file you need to trust.
The proofs build up to it:

```
   Spec.lean          "the product of the fewest instructions for each region"
       ▲
   Final.lean         positions (x, y) in the spec  =  cell numbers in the code
       ▲
   Solve.lean         part 1: robots never block each other, so distances add up
       ▲              part 2: the joint state is exactly what broadcast does
   Joint.lean         the searches for 1 robot, 2 robots (backwards), and more
       ▲        ▲
 Search.lean    Area.lean
 A* returns a   the flood fill finds every cell a robot can reach,
 shortest path  and every move can be undone
```

One trick keeps this short: **the pair tables are never proved correct**. A guess is safe if it
is 0 at the goal and drops by at most 1 per move, and that is quick to check:

```
   build a table  ──▶  check it  ──▶  ok: use it
   (any way we like)       │
                           └──────▶  not ok: ignore it (slower, still right)
```

So the code that builds them can be optimised freely without touching a proof.

The spec assumes two things about the input: each robot is isolated with one shelter, and in
part 2 every region can be solved.

## Try it

```bash
aoc test 10      # the examples
aoc check 10     # the theorems
aoc bench 10     # the timings
```

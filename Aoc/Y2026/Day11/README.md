# Day 11: Sprawling Warehouse

```
acc = acc + 723409056
acc = acc + -72503181259470 if acc > 13221657700962          × 178 lines
acc = -45836345550970 - acc
```

```
Part 1      2026  ──▶ program ──▶    ?
Part 2        ?   ──▶ program ──▶  2026        how many "?" among all integers
                                               (on my input: 131 253 307 259 968)
```

Far too many to list. We count them without writing them down.

## 1. Go backwards, with sets

Start from `{2026}`, undo the instructions one by one.

```
undo:  acc = acc + 10 if acc < 100          want:  [100, 106)

                           90     96   100    106
  runs     (acc < 100)     ███████
  skipped  (acc ≥ 100)                 ████████
                           ───────────────────────
  before                   ███████     ████████
```

## 2. Only store the boundaries

`acc + X` slides an interval, `X - acc` mirrors it. Intervals stay intervals.

```
  ███████     ████████                 #[90, 96, 100, 106]
  90     96   100    106       →       odd number of boundaries ≤ v  ⇔  v is in
```

Undoing an instruction = cut two sorted arrays at `t`, glue them:

```
  unchanged        ▪ ▪ ▪ ▪ ▪│▫ ▫ ▫
  slid / mirrored  ▫ ▫ ▫│▪ ▪ ▪ ▪ ▪          2 binary searches + 1 copy
                            t
  result           ▪ ▪ ▪ ▪ ▪ ▪ ▪ ▪ ▪
```

## 3. Meet in the middle

Going backwards, the set explodes on the very first instructions:

```
instructions left     intervals
      150             ▏                                1
       60             ▏                                1
       32             ▏                              104
       19             ▏                              648   ◀── stop here
       10             █                            4 332
        5             █████                       16 842
        2             ████████████████████        67 368
        0             ████████████████████████████████████████  134 736
```

So run those 19 instructions **forwards**, on whole ranges of starting values:

```
  all integers                                                    {2026}
       │              instructions 1…19      instructions 20…178     │
       │                 forwards ──▶            ◀── backwards       │
       ▼                                                             ▼
  [───────────────]          ╱ [───]  ─┐
        split at each  ─────┼  [──]   ─┼──▶   S = 648 intervals
        condition            ╲ [────] ─┘
                              ~300 pieces
```

Then count how much of each piece falls in `S`:

```
  S        ███      ██████        ████     ███████
  total   0   3            9            13          20       ◀── computed once

  piece            ├───────────────────┤
                   3                  13        →  13 − 3 = 10
```

### Why nothing is missed or counted twice

```
  x is an answer       ⇔   after 19 instructions, x is in S
  splitting ranges     →   every x is in exactly one piece
  slide / mirror       →   two different x stay different
```

### Why 19

Any cut is correct. This one is fastest:

```
cut at     part 2
   0       ████████████████████████████████████████  2.5 ms     all backwards
   8       ████                                      264 µs
  16       █▎                                         80 µs
  19       █                                          66 µs  ◀──
  24       █▌                                        100 µs
  32       ███▎                                      209 µs
```

## 4. Why it is so fast

```
  Manual.lean      ████████████████████████████████████████  95.6 ms
                                         │  no bignums, boundaries, byte parser   ÷ 38
  all backwards    █                         2.5 ms
                                         │  meet in the middle                    ÷ 38
  Solution.lean    ▏                          65 µs
```

**No bignums.** An `Int` over 32 bits is heap-allocated in Lean; a `Nat` is a machine word up to
2⁶³. So shift everything to be positive:

```
        -3R              0              +3R          R = 2026 + Σ|X|
  acc    ├───────────────┼───────────────┤
                      + 4R
  stored      0   ├───────────────┼───────────────┤
                  R              4R              7R      never negative, never overflows
```

**Parse bytes, skip the filler.** Only four spots matter:

```
  acc = acc + -72503181259470 if acc > 13221657700962
        ▲     └──── number ──┘       ▲ └─── number ──┘
        'a' = add, else sub          < or >
```

**Tight loops.** Flat arrays allocated at the right size, `@[specialize]`d search and copy.

| | `Manual.lean` | `Solution.lean` | |
|---|---:|---:|---:|
| Part 1 | 109 µs | 11.5 µs | 9.5× |
| Part 2 | 95.6 ms | 65 µs | 1 480× |

## Proved correct

[`Spec.lean`](Spec.lean) restates the puzzle, with no intervals or tricks. It's the only file to
trust.

```
                 Spec.lean            what the puzzle asks
                     ▲
                Proofs.lean           glue
                     ▲
             Proofs/Solve.lean        backwards + forwards = the right count
              ▲             ▲
  Proofs/Parse.lean     Proofs/Sets.lean
  bytes → instructions  boundaries, binary search
```

```bash
aoc test 11      # the examples
aoc check 11     # the theorems
aoc bench 11     # the timings
```

# Advent of Code in Lean 4

## Getting started

1. Put your adventofcode.com `session` cookie in `~/.adventofcode.session` on the host.
2. Open the folder in VS Code → **Reopen in Container**.

To use `aoc` on the host too: `ln -s "$PWD/bin/aoc" ~/.local/bin/aoc`

## Benchmarks

Median time on my input, native build. FSDD (formal spec driven development) is
`Solution.lean`.

<!-- bench:begin (written by `aoc bench`) -->
<table>
<thead>
<tr><th rowspan="2">Year</th><th rowspan="2">Day</th><th colspan="2" style="border-left:1px solid gray">Manual</th><th colspan="2" style="border-left:1px solid gray">FSDD</th><th colspan="2" style="border-left:1px solid gray">Speedup</th></tr>
<tr><th style="border-left:1px solid gray">Part 1</th><th>Part 2</th><th style="border-left:1px solid gray">Part 1</th><th>Part 2</th><th style="border-left:1px solid gray">Part 1</th><th>Part 2</th></tr>
</thead>
<tbody>
<tr><td align="right">2026</td><td align="right">1</td><td align="right" style="border-left:1px solid gray">375.5 µs</td><td align="right">368.7 µs</td><td align="right" style="border-left:1px solid gray">11.1 µs</td><td align="right">11.4 µs</td><td align="right" style="border-left:1px solid gray">33.8×</td><td align="right">32.3×</td></tr>
<tr><td align="right">2026</td><td align="right">2</td><td align="right" style="border-left:1px solid gray">11.1 µs</td><td align="right">2.3 µs</td><td align="right" style="border-left:1px solid gray">1.6 µs</td><td align="right">1.3 µs</td><td align="right" style="border-left:1px solid gray">6.9×</td><td align="right">1.8×</td></tr>
<tr><td align="right">2026</td><td align="right">3</td><td align="right" style="border-left:1px solid gray">494.2 µs</td><td align="right">22.0 ms</td><td align="right" style="border-left:1px solid gray">123.7 µs</td><td align="right">1.1 ms</td><td align="right" style="border-left:1px solid gray">4.0×</td><td align="right">20.0×</td></tr>
<tr><td align="right">2026</td><td align="right">4</td><td align="right" style="border-left:1px solid gray">796.6 µs</td><td align="right">3.9 ms</td><td align="right" style="border-left:1px solid gray">119.5 µs</td><td align="right">101.1 µs</td><td align="right" style="border-left:1px solid gray">6.7×</td><td align="right">38.6×</td></tr>
<tr><td align="right">2026</td><td align="right">5</td><td align="right" style="border-left:1px solid gray">9.0 µs</td><td align="right">1.9 ms</td><td align="right" style="border-left:1px solid gray">1.4 µs</td><td align="right">115.8 µs</td><td align="right" style="border-left:1px solid gray">6.4×</td><td align="right">16.4×</td></tr>
<tr><td align="right">2026</td><td align="right">6</td><td align="right" style="border-left:1px solid gray">1.3 ms</td><td align="right">129.2 ms</td><td align="right" style="border-left:1px solid gray">186.4 µs</td><td align="right">186.5 µs</td><td align="right" style="border-left:1px solid gray">7.0×</td><td align="right">692.8×</td></tr>
<tr><td align="right">2026</td><td align="right">7</td><td align="right" style="border-left:1px solid gray">662.7 µs</td><td align="right">50.4 ms</td><td align="right" style="border-left:1px solid gray">218.2 µs</td><td align="right">812.7 µs</td><td align="right" style="border-left:1px solid gray">3.0×</td><td align="right">62.0×</td></tr>
<tr><td align="right">2026</td><td align="right">8</td><td align="right" style="border-left:1px solid gray">15.2 µs</td><td align="right">7.0 µs</td><td align="right" style="border-left:1px solid gray">2.7 µs</td><td align="right">4.3 µs</td><td align="right" style="border-left:1px solid gray">5.6×</td><td align="right">1.6×</td></tr>
<tr><td align="right">2026</td><td align="right">9</td><td align="right" style="border-left:1px solid gray">44.1 ms</td><td align="right">1.8 s</td><td align="right" style="border-left:1px solid gray">1.9 ms</td><td align="right">9.2 ms</td><td align="right" style="border-left:1px solid gray">23.2×</td><td align="right">195.7×</td></tr>
<tr><td align="right">2026</td><td align="right">10</td><td align="right" style="border-left:1px solid gray">782.7 µs</td><td align="right">38.5 ms</td><td align="right" style="border-left:1px solid gray">547.0 µs</td><td align="right">4.6 ms</td><td align="right" style="border-left:1px solid gray">1.4×</td><td align="right">8.4×</td></tr>
<tr><td align="right">2026</td><td align="right">11</td><td align="right" style="border-left:1px solid gray">112.9 µs</td><td align="right">95.4 ms</td><td align="right" style="border-left:1px solid gray">12.5 µs</td><td align="right">65.9 µs</td><td align="right" style="border-left:1px solid gray">9.0×</td><td align="right">1447.6×</td></tr>
</tbody>
</table>
<!-- bench:end -->

## Commands

```bash
aoc new             # scaffold today's Aoc/Y2026/DayDD/, download its input and examples
aoc test 3          # run day 3's example tests
aoc run 3           # day 3: example tests, then both parts on your input, with timings
aoc run 3.2         # the same, part 2 only
aoc test 3 -m       # the same tests on the manual version (Manual.lean); also aoc run 3 -m
aoc submit 3.1      # submit day 3 part 1, if the tests pass (asks for confirmation)
aoc submit 3        # submit the parts of day 3 not solved yet, in order
aoc bench 3.2       # optimized native build, benchmark day 3 part 2 on your input (both versions)
aoc check           # build every day, and show which theorems of each Spec.lean hold
aoc open 3.2        # open the puzzle page, at part 2
aoc list            # every day, with its input, tests and stars
```

`3` is day 3, `3.2` its part 2, nothing means every day. See `aoc help` for the rest.

## Dependencies

[Batteries](https://github.com/leanprover-community/batteries). To upgrade, change
`lean-toolchain` and the tag in `lakefile.lean`, then run `lake update`.

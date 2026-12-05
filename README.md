# Advent of Code in Lean 4

## Getting started

1. Open the folder in VS Code → **Reopen in Container** (*Dev Containers* extension).
   On first start, `scripts/post-create.sh` installs the Lean toolchain (pinned in
   `lean-toolchain`), fetches Batteries and builds the project.
2. Put your adventofcode.com `session` cookie (browser devtools → Cookies) in
   `~/.adventofcode.session` **on the host**: it is mounted read-only in the container.
   Optionally export `AOC_USER_AGENT` on the host (AoC asks automated tools to give a
   way to contact you); it is passed to the container.

The `aoc` command (`bin/aoc`) is on the PATH inside the container. To use it on the host
too, symlink it into a directory on your PATH:

```bash
ln -s "$PWD/bin/aoc" ~/.local/bin/aoc
```

## Daily workflow

```bash
aoc new             # scaffold today's Aoc/Y2026/DayDD/, download its input and examples
aoc test 3          # run day 3's example tests
aoc run 3           # day 3: example tests, then both parts on your input, with timings
aoc run 3.2         # the same, part 2 only
aoc submit 3.1      # submit day 3 part 1, if the tests pass (asks for confirmation)
aoc submit 3        # submit the parts of day 3 not solved yet, in order
aoc bench 3.2       # optimized native build, benchmark day 3 part 2 on your input
aoc check           # build every day, and show which theorems of each Spec.lean hold
aoc open 3.2        # open the puzzle page, at part 2
aoc list            # every day, with its input, tests and stars
```

Every command takes a selection: `5` is day 5 (both parts), `5.2` day 5 part 2, and
nothing means every day (`aoc test` runs every day's tests, `aoc run` every day…), except
`aoc new`, which then scaffolds today's puzzle. Several can be given (`aoc run 3 5.2`).
With every day selected, a day that can't be done yet (no input, no tests…) is skipped;
a day that fails never stops the others, and the command fails at the end.
`new`, `fetch`, `examples` and `list` work on whole days: `5.2` is day 5 there.

Days are in the latest year that has some, or `--year YEAR` (`aoc new 5 --year 2025`;
`aoc run --year 2025` runs every day of 2025). `aoc run 3 --input example.txt` runs on
another file, `aoc submit 3.1 --answer 42` submits a given answer. Commands have
one-letter aliases (`aoc r 3`, `aoc s 3.1`…). See `aoc help`.

`aoc new` creates three files per day, from `templates/day/` (edit them to change what
new days start with): `Solution.lean` (`part1`, `part2` returning `0`, and `main`),
`Spec.lean` (an `InputSpec`, a `Part1Spec` and a `Part2Spec` to fill in, and the theorems
`part1_correct` / `part2_correct`) and `Proofs.lean` (their proofs, `sorry` for now, and
the `from_proofs` glue). Existing files are never overwritten. Until the proofs are done,
`aoc check` shows the theorems ✗.

Every day is independent: it only imports `Aoc.Lib`, and it is built and run as its own
executable. Nothing lists the days, and a day that doesn't compile never
stops another from building or running (`aoc check` still builds all the others and
reports the broken ones).

### Checking

`aoc check` builds each selected day, then lists the theorems of its `Spec.lean` (if it
has one), each marked ✓ when its proof holds: it builds and doesn't use `sorry`. A day is
`ok` when everything is ✓. With a part (`aoc check 3.2`), only the theorems about it are
listed (named `part2…`) along with those about neither part. When `Spec.lean` has errors,
the other theorems are still checked one by one; when the solution or `Proofs.lean`
doesn't build, its errors are shown and every theorem is ✗. (`aoc proofs` is an alias.)

```
2026 day 1           ok
    ✓ part1_correct
    ✓ part2_correct
2026 day 2           ko
    ✓ part1_correct
    ✗ part2_correct (sorry)
```

### Example tests

`aoc new` reads the puzzle page and turns its example into a test: the example input is
the first code block introduced by "example", the expected answer the last emphasized
`<code>` value of the part's text. Part 2 only shows once part 1 is solved, so a right
answer to part 1 with `aoc submit` adds part 2's test (`aoc examples` does it by hand,
`aoc examples --force` regenerates everything). It's a heuristic: check what it prints.

Tests live next to the day's code, in `Aoc/YYEAR/DayDD/tests/cases.tsv`, one per line,
`PART<TAB>EXAMPLE_FILE<TAB>EXPECTED`, the example files (`1.ex1.txt`, `2.ex1.txt`…)
being relative to it. Edit them freely, for instance to add the other examples of a
puzzle. The tests are committed; your input and the rest of the puzzle text are not
(AoC forbids publishing them): those stay in `inputs/`, which git ignores.

### Benchmarks

Lean compiles to C; normal builds are already `-O3`. `aoc bench` builds the day with
`-O3 -march=native` too, in its own directory (`.lake/build-bench`, so switching never
rebuilds), then runs each selected part on your input as many times as fit in 2 seconds and
prints min / median / mean / p99 (`-n N` for exactly N runs). It then records the
median of each part in the table below (one row per day, the parts benchmarked replace
the old timings). Only timings: answers, like inputs, aren't published.

<!-- bench:begin (written by `aoc bench`) -->
| Year | Day | Part 1 | Part 2 | Date | Machine |
| ---: | ---: | ---: | ---: | --- | --- |
| 2026 | 1 | 10.7 µs | 11.0 µs | 2026-12-02 | - |
| 2026 | 2 | 1.8 µs | 1.1 µs | 2026-12-02 | - |
| 2026 | 3 | 122.3 µs | 1.2 ms | 2026-12-03 | - |
| 2026 | 4 | 125.1 µs | 92.9 µs | 2026-12-04 | - |
| 2026 | 5 | 1.3 µs | 114.2 µs | 2026-12-05 | - |
<!-- bench:end -->

`aoc submit` prints the site's reply and logs every verdict in
`inputs/YEAR/DD/submissions`. It refuses to resend an answer already judged, to submit
for a part already solved, to submit `0` (the template's value), or a number already
ruled out by an earlier "too high" / "too low": every wrong answer makes you wait longer
before the next try.

## Layout

| Path | Purpose |
| --- | --- |
| `Aoc/Lib/Util.lean` | puzzle helpers: `lines`, `paragraphs`, `ints`, `nats`, `natArray`, `parseLines`, `grid` |
| `Aoc/Lib/Runner.lean` | command-line side: `run` (each day's `main`), example tests, timing and benchmarks |
| `Aoc/Lib/IntAscii.lean` | fast reading of the numbers of a text from its bytes (`foldNats`, `natArray`), with theorems saying what it reads |
| `Aoc/Y2026/DayDD/Solution.lean` | one self-contained solution per day (`part1`, `part2`, `main`) |
| `Aoc/Y2026/DayDD/tests/` | the day's example tests: `cases.tsv` and the example files it lists |
| `Aoc/Y2026/DayDD/Spec.lean`, `Proofs.lean` | `Spec.lean` is the only file to read (what "correct" means and the theorems that the solution is); `Proofs.lean` holds the proofs |
| `lakefile.lean` | builds every day as its own module; `lean_exe day` builds one day's executable |
| `bin/aoc` | the command-line helper |
| `templates/day/` | what `aoc new` creates for a day: `Solution`, `Spec` and `Proofs` skeletons, laid out like day 1 |
| `scripts/examples.py` | extracts the examples of a puzzle page into tests |
| `inputs/YEAR/DD/` | your input (`input.txt`) and submission log (`submissions`), ignored by git (AoC policy) |

Dependency: [Batteries](https://github.com/leanprover-community/batteries)
(`BinaryHeap`, `RBMap`, etc.). `Std.HashMap` / `Std.HashSet` are in Lean core.
To upgrade, change `lean-toolchain` and the Batteries tag in `lakefile.lean` (same
tag), then run `lake update`.

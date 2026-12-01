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
aoc new             # scaffold today's Aoc/Y2026/DayDD.lean, download its input and examples
aoc test            # run the example tests
aoc run             # example tests, then both parts on your input, with timings
aoc submit 1        # submit part 1, if the tests pass (asks for confirmation)
aoc submit 2        # same for part 2 (its example tests were added when part 1 was right)
aoc bench           # optimized native build, benchmark both parts on your input
aoc check           # build every day
aoc open            # open the puzzle page
aoc list            # every day, with its input, tests and stars
```

Every command takes an optional `DAY` and `--year YEAR` (`aoc run 3`,
`aoc new 5 --year 2025`); without them it uses the last day `aoc new` set up.
`aoc run --input example.txt` runs on another file, `aoc submit 1 --answer 42` submits
a given answer. Commands have one-letter aliases (`aoc r`, `aoc s 1`…). See `aoc help`.

Every day is independent: its file only imports `Aoc.Util`, and it is built and run
as its own executable. Nothing lists the days, and a day that doesn't compile never
stops another from building or running (`aoc check` still builds all the others and
reports the broken ones).

### Example tests

`aoc new` reads the puzzle page and turns its example into a test: the example input is
the first code block introduced by "example", the expected answer the last emphasized
`<code>` value of the part's text. Part 2 only shows once part 1 is solved, so a right
answer to part 1 with `aoc submit` adds part 2's test (`aoc examples` does it by hand,
`aoc examples --force` regenerates everything). It's a heuristic: check what it prints.

Tests live in `inputs/YEAR/DD.tests`, one per line, `PART<TAB>EXAMPLE_FILE<TAB>EXPECTED`,
next to the example files (`DD.ex1.txt`…). Edit them freely, for instance to add the
other examples of a puzzle. Like inputs, examples are part of the puzzle text that AoC
forbids publishing: nothing from the puzzle is ever written outside `inputs/`, which
git ignores.

### Benchmarks

Lean compiles to C; normal builds are already `-O3`. `aoc bench` builds the day with
`-O3 -march=native` too, in its own directory (`.lake/build-bench`, so switching never
rebuilds), then runs each part on your input as many times as fit in 2 seconds and
prints min / median / mean / max (`-n N` for exactly N runs).

`aoc submit` prints the site's reply and logs every verdict in
`inputs/YEAR/DD.submissions`. It refuses to resend an answer already judged, to submit
for a part already solved, to submit `0` (the template's value), or a number already
ruled out by an earlier "too high" / "too low": every wrong answer makes you wait longer
before the next try.

## Layout

| Path | Purpose |
| --- | --- |
| `Aoc/Util.lean` | shared helpers: `lines`, `paragraphs`, `ints`, `nats`, `grid`, and `run`, each day's `main` |
| `Aoc/Y2026/DayDD.lean` | one self-contained solution per day (`part1`, `part2`, `main`) |
| `lakefile.lean` | builds every day as its own module; `lean_exe day` builds one day's executable |
| `bin/aoc` | the command-line helper |
| `scripts/examples.py` | extracts the examples of a puzzle page into tests |
| `inputs/` | inputs, examples, tests and submission logs, ignored by git (AoC policy) |

Dependency: [Batteries](https://github.com/leanprover-community/batteries)
(`BinaryHeap`, `RBMap`, etc.). `Std.HashMap` / `Std.HashSet` are in Lean core.
To upgrade, change `lean-toolchain` and the Batteries tag in `lakefile.lean` (same
tag), then run `lake update`.

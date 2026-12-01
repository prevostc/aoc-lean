#!/usr/bin/env python3
"""Records benchmark results in the README's table, for `aoc bench`.

usage: bench_readme.py README YEAR DAY MACHINE PART=MEDIAN [PART=MEDIAN]

The table lives between the BEGIN and END markers below (a section is appended to the
README if they are missing). One row per day; the parts given replace that day's
timings, the others are kept. Only timings are written, never answers: they come from
the input, which AoC forbids publishing.
"""

import datetime
import re
import sys

BEGIN = "<!-- bench:begin (written by `aoc bench`) -->"
END = "<!-- bench:end -->"
HEADER = ["| Year | Day | Part 1 | Part 2 | Date | Machine |",
          "| ---: | ---: | ---: | ---: | --- | --- |"]
SECTION = """
## Benchmark results

Median time of each part on my input, native build (`-O3 -march=native`), from
`aoc bench`.

{BEGIN}
{END}
"""


def main():
    if len(sys.argv) < 6:
        sys.exit(__doc__)
    path, year, day, machine = sys.argv[1:5]
    parts = dict(a.split("=", 1) for a in sys.argv[5:])
    text = open(path).read()
    if BEGIN not in text or END not in text:
        text = text.rstrip("\n") + "\n" + SECTION.format(BEGIN=BEGIN, END=END)
    head, rest = text.split(BEGIN, 1)
    body, tail = rest.split(END, 1)

    rows = {}
    for line in body.splitlines():
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) == 6 and re.fullmatch(r"\d{4}", cells[0]) and cells[1].isdigit():
            rows[(int(cells[0]), int(cells[1]))] = cells[2:]

    key = (int(year), int(day))
    row = rows.get(key, ["", "", "", ""])
    for part, median in parts.items():
        row[int(part) - 1] = median
    row[2] = datetime.date.today().isoformat()
    row[3] = machine
    rows[key] = row

    lines = HEADER + [f"| {y} | {d} | " + " | ".join(c or "—" for c in r) + " |"
                      for (y, d), r in sorted(rows.items())]
    open(path, "w").write(head + BEGIN + "\n" + "\n".join(lines) + "\n" + END + tail)


if __name__ == "__main__":
    main()

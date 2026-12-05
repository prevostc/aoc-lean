#!/usr/bin/env python3
"""Records benchmark results in the README's table, for `aoc bench`.

usage: bench_readme.py README YEAR DAY PART=MEDIAN [PART=MEDIAN]
       PART: m1 or m2 for the manual version, 1 or 2 for the solution (FSDD)

The table lives between the BEGIN and END markers below (a section is appended to the
README if they are missing). One row per day; the parts given replace that day's
timings, the others are kept. Columns are grouped: the manual version, the solution (FSDD,
formal spec driven development), and how many times faster the solution is, each with both
parts. Markdown tables have a single header row, so the table is written in HTML, with a
line on the left of each group (GitHub drops that style, but borders every cell). Only
timings are written, never answers: they come from the input, which AoC forbids publishing.
"""

import re
import sys

BEGIN = "<!-- bench:begin (written by `aoc bench`) -->"
END = "<!-- bench:end -->"
# The line between groups of columns, on the first cell of each group.
LINE = ' style="border-left:1px solid gray"'
HEADER = [
    "<table>",
    "<thead>",
    '<tr><th rowspan="2">Year</th><th rowspan="2">Day</th>'
    + "".join(f'<th colspan="2"{LINE}>{g}</th>' for g in ("Manual", "FSDD", "Speedup"))
    + "</tr>",
    "<tr>" + f"<th{LINE}>Part 1</th><th>Part 2</th>" * 3 + "</tr>",
    "</thead>",
    "<tbody>",
]
FOOTER = ["</tbody>", "</table>"]
# Where each timing sits among a row's cells, after the year and day.
COLUMNS = {"m1": 0, "m2": 1, "1": 2, "2": 3}
SPEEDUPS = {4: (0, 2), 5: (1, 3)}  # column: (manual, solution)
GROUP_STARTS = (2, 4, 6)  # cells of a whole row, year and day included
UNITS = {"ns": 1, "µs": 1e3, "ms": 1e6, "s": 1e9}
SECTION = """
## Benchmark results

Median time of each part on my input, native build (`-O3 -march=native`), from
`aoc bench`.

{BEGIN}
{END}
"""


def speedup(manual, solution):
    """How many times faster the solution is, from two printed durations ("1.4 µs")."""
    ns = []
    for duration in (manual, solution):
        m = re.fullmatch(r"([\d.]+) (ns|µs|ms|s)", duration)
        if not m:
            return ""
        ns.append(float(m[1]) * UNITS[m[2]])
    return f"{ns[0] / ns[1]:.1f}×" if ns[1] else ""


def table_row(cells):
    return "<tr>" + "".join(
        f'<td align="right"{LINE if i in GROUP_STARTS else ""}>{c or "—"}</td>'
        for i, c in enumerate(cells)) + "</tr>"


def main():
    if len(sys.argv) < 5:
        sys.exit(__doc__)
    path, year, day = sys.argv[1:4]
    parts = dict(a.split("=", 1) for a in sys.argv[4:])
    text = open(path).read()
    if BEGIN not in text or END not in text:
        text = text.rstrip("\n") + "\n" + SECTION.format(BEGIN=BEGIN, END=END)
    head, rest = text.split(BEGIN, 1)
    body, tail = rest.split(END, 1)

    rows = {}
    for line in body.splitlines():
        cells = re.findall(r"<td[^>]*>(.*?)</td>", line)
        if len(cells) == 8 and re.fullmatch(r"\d{4}", cells[0]) and cells[1].isdigit():
            rows[(int(cells[0]), int(cells[1]))] = cells[2:]

    key = (int(year), int(day))
    row = rows.get(key, [""] * 6)
    for part, median in parts.items():
        row[COLUMNS[part]] = median
    rows[key] = row
    for r in rows.values():
        for column, (manual, solution) in SPEEDUPS.items():
            r[column] = speedup(r[manual], r[solution])

    lines = HEADER + [table_row((y, d, *r)) for (y, d), r in sorted(rows.items())] + FOOTER
    open(path, "w").write(head + BEGIN + "\n" + "\n".join(lines) + "\n" + END + tail)


if __name__ == "__main__":
    main()

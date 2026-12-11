#!/usr/bin/env python3
"""aoc post DAY [-f]: writes the X and Reddit posts for a day to posts/dayDD.md.

Runs `aoc check` and `aoc bench`, and leaves placeholders where your comments go.
Puzzle answers are removed from the output. An existing file is kept unless -f is given.
"""

import re
import subprocess
import sys
from pathlib import Path

REPO = "https://github.com/prevostc/aoc-lean"
ROOT = Path(__file__).resolve().parent.parent
SECONDS = {"ns": 1e-9, "µs": 1e-6, "ms": 1e-3, "s": 1.0}


def aoc(command, day):
    print(f"running aoc {command} {day}…", file=sys.stderr)
    result = subprocess.run(
        [ROOT / "bin" / "aoc", command, str(day)], cwd=ROOT, capture_output=True, text=True
    )
    if result.returncode != 0:
        sys.exit(f"aoc {command} {day} failed:\n{result.stdout}{result.stderr}")
    return result.stdout.rstrip()


def clean_bench(output):
    """Keeps the headers and timings: no answers, no build details."""
    lines = []
    for line in output.splitlines():
        if line.startswith("=="):
            if lines:
                lines.append("")
            lines.append(re.sub(r" \(native build.*\)$", "", line))
        elif part := re.match(r"(Part [12]):", line):
            lines.append(f"{part[1]}:")
        elif line.startswith("  min "):
            lines.append(line)
    return "\n".join(lines)


def medians(bench):
    """{(is_manual, part): (text, seconds)}"""
    found = {}
    manual, part = False, None
    for line in bench.splitlines():
        if line.startswith("=="):
            manual = "(manual)" in line
        elif line.startswith("Part "):
            part = int(line[5])
        elif m := re.search(r"median ([\d.]+) (ns|µs|ms|s)\b", line):
            found[manual, part] = (f"{m[1]} {m[2]}", float(m[1]) * SECONDS[m[2]])
    return found


def main():
    args = [a for a in sys.argv[1:] if a != "-f"]
    if len(args) != 1 or not args[0].isdigit():
        sys.exit("usage: aoc post DAY [-f]")
    day = int(args[0])
    out = ROOT / "posts" / f"day{day:02}.md"
    if out.exists() and "-f" not in sys.argv:
        sys.exit(f"{out} already exists (it may hold your comments): use -f to overwrite")

    check = aoc("check", day)
    bench = clean_bench(aoc("bench", day))
    times = medians(bench)
    year = re.search(r"== (\d{4}) day", bench)[1]
    path = f"Aoc/Y{year}/Day{day:02}"

    parts = []
    for part in (1, 2):
        if (True, part) not in times or (False, part) not in times:
            sys.exit(f"missing benchmark for part {part} (is there a Manual.lean?)")
        (before, slow), (after, fast) = times[True, part], times[False, part]
        parts.append((part, before, after, f"{slow / fast:.1f}×"))

    x_times = "\n".join(f"P{p}: {before} → {after} ({ratio})" for p, before, after, ratio in parts)
    table = "\n".join(
        f"{label:<8}{before:>10}{after:>10}{ratio:>10}"
        for label, before, after, ratio in
        [("", "manual", "FSDD", "speedup")] + [(f"Part {p}", b, a, r) for p, b, a, r in parts]
    )

    x = f"""#AoC lean Day {day} ⭐️⭐️

Manual → Formal spec + AI code & proof
{x_times}

<comment>

{REPO}/tree/main/{path}"""

    reddit = f"""\\[LANGUAGE: Lean\\]

- **Manually**: [manual solution]({REPO}/blob/main/{path}/Manual.lean), TODO how you solved it
- **FSDD**: [spec]({REPO}/blob/main/{path}/Spec.lean), TODO what was interesting to specify

```
$ aoc check {day}
{check}

$ aoc bench {day}
{table}
```"""

    # X takes plain text: it sits in a code block, with its copy button. The Reddit post is left
    # to be rendered, so that copying it from the preview keeps its links and code block.
    out.parent.mkdir(exist_ok=True)
    out.write_text(f"## X\n\n````text\n{x}\n````\n\n## Reddit\n\n{reddit}\n")
    print(out.relative_to(ROOT))


if __name__ == "__main__":
    main()

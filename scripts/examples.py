#!/usr/bin/env python3
"""Extracts the examples of a puzzle page into tests for `aoc test`.

usage: examples.py PAGE_HTML TESTS_DIR [--force]

For each part shown on the page (part 2 only appears once part 1 is solved):
  - the example input is the first <pre><code> block introduced by "example"
    (else the first block; part 2 reuses part 1's example when it has none),
  - the expected answer is the last <code><em>…</em></code> of that part's text.
Writes TESTS_DIR/1.ex1.txt (and 2.ex1.txt when part 2 has its own example) and adds
to TESTS_DIR/cases.tsv the parts it has no test for yet (--force: regenerate them all).
The tests are committed with the day's code (the rest of the puzzle text never is).
This is a heuristic: check the tests it prints.
"""

import html
import os
import re
import sys


HEADER = """\
# PART<TAB>EXAMPLE_FILE<TAB>EXPECTED, the file relative to this one. Started by `aoc new` /
# `aoc examples` from the puzzle text (heuristic: check it). Edit freely."""


def text(fragment):
    return html.unescape(re.sub(r"<[^>]+>", "", fragment))


def ending_newline(t):
    return t if t.endswith("\n") else t + "\n"


def example(article):
    blocks = list(re.finditer(r"<pre><code>(.*?)</code></pre>", article, re.S))
    for m in blocks:
        if "example" in text(article[max(0, m.start() - 200):m.start()]).lower():
            return ending_newline(text(m.group(1))), True
    return (ending_newline(text(blocks[0].group(1))), False) if blocks else (None, False)


def answer(article):
    found = re.findall(r"<code><em>(.*?)</em></code>|<em><code>(.*?)</code></em>", article, re.S)
    return text(found[-1][0] or found[-1][1]).strip() if found else None


def main():
    args = [a for a in sys.argv[1:] if a != "--force"]
    force = "--force" in sys.argv
    if len(args) != 2:
        sys.exit(__doc__)
    page, out = args
    articles = re.findall(r'<article class="day-desc">(.*?)</article>', open(page).read(), re.S)
    if not articles:
        sys.exit("no puzzle text found in the page")

    os.makedirs(out, exist_ok=True)
    tests_path = os.path.join(out, "cases.tsv")
    kept = []
    if os.path.exists(tests_path) and not force:
        kept = [l for l in open(tests_path).read().splitlines() if l.strip()]
    has_test = {l.lstrip("# ").split("\t")[0] for l in kept if "\t" in l}

    new = []
    ex1 = None
    for part, article in enumerate(articles[:2], start=1):
        ex, introduced = example(article)
        if part == 1:
            ex1 = ex
        elif ex is None or not introduced:
            ex = ex1  # part 2 usually reuses part 1's example
        if str(part) in has_test:
            continue
        if ex is None:
            print(f"part {part}: no example found")
            continue
        if part == 2 and ex == ex1:
            name = "1.ex1.txt"
        else:
            name = f"{part}.ex1.txt"
            with open(os.path.join(out, name), "w") as f:
                f.write(ex)
        expected = answer(article)
        lines = ex.count("\n")
        if expected:
            new.append(f"{part}\t{name}\t{expected}")
            print(f"part {part}: {name} ({lines} lines) -> expected {expected}")
        else:
            new.append(f"# {part}\t{name}\t?")
            print(f"part {part}: {name} ({lines} lines), expected answer not found: "
                  f"fill it in {tests_path}")

    if not new:
        print("tests already up to date" if kept else "nothing extracted")
        return
    body = [l for l in kept if l not in HEADER.splitlines()] + new
    with open(tests_path, "w") as f:
        f.write(HEADER + "\n" + "\n".join(body) + "\n")


if __name__ == "__main__":
    main()

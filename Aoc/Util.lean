/-! Shared helpers for all puzzles. Add yours here. -/

namespace Aoc

/-- Non-empty lines of the input (`\r` stripped). -/
def lines (s : String) : List String :=
  ((s.replace "\r" "").splitOn "\n").filter (· ≠ "")

/-- Blocks separated by blank lines. -/
def paragraphs (s : String) : List String :=
  ((s.replace "\r" "").splitOn "\n\n").filter (· ≠ "")

/-- Every integer appearing in `s`, in order (a `-` right before digits makes it negative). -/
def ints (s : String) : List Int := Id.run do
  let mut out : Array Int := #[]
  let mut cur : Option Nat := none
  let mut neg := false
  let mut prev := ' '
  for c in s.toList do
    if c.isDigit then
      if cur.isNone then neg := prev == '-'
      cur := some ((cur.getD 0) * 10 + (c.toNat - '0'.toNat))
    else
      if let some n := cur then
        out := out.push (if neg then -(n : Int) else n)
      cur := none
    prev := c
  if let some n := cur then
    out := out.push (if neg then -(n : Int) else n)
  return out.toList

/-- Every non-negative integer appearing in `s` (ignores `-` signs). -/
def nats (s : String) : List Nat :=
  (ints s).map Int.natAbs

/-- Input as a 2D char grid, indexed `grid[row]![col]!`. -/
def grid (s : String) : Array (Array Char) :=
  ((lines s).map (·.toList.toArray)).toArray

/-! ## Runner: every day's `main` is `Aoc.run part1 part2` -/

/-- `ns` nanoseconds, human-readable. -/
def fmtNs (ns : Nat) : String :=
  let dec1 (d : Nat) := let x := ns * 10 / d; s!"{x / 10}.{x % 10}"
  if ns < 1000 then s!"{ns} ns"
  else if ns < 1000000 then s!"{dec1 1000} µs"
  else if ns < 1000000000 then s!"{dec1 1000000} ms"
  else s!"{dec1 1000000000} s"

/-- Runs `f input` once: its printed answer and how long it took, in nanoseconds. -/
def timeOnce {α : Type} [ToString α] (f : String → α) (input : String) : IO (String × Nat) := do
  let t0 ← IO.monoNanosNow
  -- `lazyPure` keeps the computation inside the timed span.
  let r ← IO.lazyPure fun _ => toString (f input)
  let t1 ← IO.monoNanosNow
  return (r, t1 - t0)

/-- Times `f input` until `runs` runs are done, or 2 s are spent when `runs` is `none`.
(A tail-recursive loop: it keeps `times` unshared, so `push` never copies it.) -/
partial def benchLoop {α : Type} [ToString α] (f : String → α) (input : String)
    (runs : Option Nat) (times : Array Nat) (total : Nat) : IO (String × Array Nat × Nat) := do
  let (r, t) ← timeOnce f input
  let times := times.push t
  let total := total + t
  let done : Bool := match runs with
    | some n => times.size ≥ n
    | none => total ≥ 2000000000 || times.size ≥ 1000000
  if done then return (r, times, total) else benchLoop f input runs times total

/-- Runs a part repeatedly: `runs` times, or as many times as fit in 2 s (at least once). -/
def benchPart {α : Type} [ToString α] (label : String) (f : String → α) (input : String)
    (runs : Option Nat) : IO Unit := do
  let (answer, times, total) ← benchLoop f input runs (Array.mkEmpty 1024) 0
  -- Merge sort: `qsort` goes quadratic on the many equal timings of fast parts.
  let sorted := (times.toList.mergeSort (· ≤ ·)).toArray
  IO.println s!"{label}: {answer}"
  IO.println s!"  min {fmtNs sorted[0]!} · median {fmtNs sorted[sorted.size / 2]!} · \
    mean {fmtNs (total / sorted.size)} · max {fmtNs sorted[sorted.size - 1]!}  ({sorted.size} runs)"

/-- Checks both parts against the examples listed in a tests file: one test per line,
`PART<TAB>EXAMPLE_FILE<TAB>EXPECTED`, the file being relative to the tests file;
blank lines and lines starting with `#` are ignored. Returns whether all passed. -/
def runTests {α β : Type} [ToString α] [ToString β]
    (part1 : String → α) (part2 : String → β) (file : System.FilePath) : IO Bool := do
  let dir := file.parent.getD "."
  let mut ok := true
  let mut count := 0
  for line in (← IO.FS.readFile file).splitOn "\n" do
    let line := line.replace "\r" ""
    if line.isEmpty || line.startsWith "#" then continue
    match line.splitOn "\t" with
    | [part, ex, expected] =>
      count := count + 1
      let path := dir / ex
      unless ← path.pathExists do
        IO.println s!"✗ part {part} on {ex}: missing file"
        ok := false
        continue
      let input ← IO.FS.readFile path
      let (got, t) ← if part == "2" then timeOnce part2 input else timeOnce part1 input
      if got == expected then
        IO.println s!"✓ part {part} on {ex}: {got}  ({fmtNs t})"
      else
        IO.println s!"✗ part {part} on {ex}: expected {expected}, got {got}"
        ok := false
    | _ =>
      IO.println s!"✗ bad line in {file}: {line}"
      ok := false
  if count == 0 then IO.println s!"(no tests in {file})"
  return ok

/-- A day's `main`. Arguments: `[--tests FILE] [--bench RUNS|auto] [INPUT]`.
Runs the example tests if given, then both parts on `INPUT` (benchmarked with `--bench`).
Exits with 1 when a test fails. -/
def run {α β : Type} [ToString α] [ToString β]
    (part1 : String → α) (part2 : String → β) (args : List String) : IO UInt32 := do
  let usage := "usage: <day executable> [--tests FILE] [--bench RUNS|auto] [INPUT]  \
    (or simply: aoc run / aoc test / aoc bench)"
  let mut tests : Option String := none
  let mut bench : Option String := none
  let mut input : Option String := none
  let mut rest := args
  repeat
    match rest with
    | [] => break
    | "--tests" :: f :: r => tests := some f; rest := r
    | "--bench" :: n :: r => bench := some n; rest := r
    | f :: r =>
      if f.startsWith "-" || input.isSome then
        IO.eprintln usage
        return 2
      input := some f; rest := r
  if tests.isNone && input.isNone then
    IO.eprintln usage
    return 2
  let mut code : UInt32 := 0
  if let some f := tests then
    unless ← runTests part1 part2 f do code := 1
  if let some path := input then
    unless ← System.FilePath.pathExists path do
      IO.eprintln s!"missing input {path}"
      return 1
    let text ← IO.FS.readFile path
    if tests.isSome then IO.println ""
    match bench with
    | none =>
      for (label, f) in [("Part 1", fun s => toString (part1 s)), ("Part 2", fun s => toString (part2 s))] do
        let (r, t) ← timeOnce f text
        IO.println s!"{label}: {r}  ({fmtNs t})"
    | some n =>
      let runs := if n == "auto" then none else n.toNat?
      benchPart "Part 1" part1 text runs
      benchPart "Part 2" part2 text runs
  return code

end Aoc

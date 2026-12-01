import Lake
open Lake DSL

/-- `-K bench=1`: optimized native build for benchmarks (`aoc bench`), kept in its own
build directory so that switching between normal and bench builds never rebuilds. -/
def bench : Bool := (get_config? bench).isSome

package aoc where
  buildType := .release
  buildDir := if bench then ".lake/build-bench" else ".lake/build"
  -- Lean compiles to C; release already means `-O3`. Bench builds also target this CPU.
  moreLeancArgs := if bench then #["-O3", "-march=native"] else #[]

require batteries from git
  "https://github.com/leanprover-community/batteries" @ "v4.36.0"

/-- Every day is its own module under `Aoc/`, built independently:
a broken day never stops the others from building. -/
@[default_target]
lean_lib Aoc where
  globs := #[.submodules `Aoc]

/-- The day to run, e.g. `Aoc.Y2026.Day01`. Each day gets its own executable,
which only imports that day. The `aoc` command runs this for you:
`lake -R -K day=Aoc.Y2026.Day01 exe day INPUT` (`-R` makes Lake pick up the new `-K`). -/
def dayModule : String := (get_config? day).getD "Aoc.Lib.Util"

lean_exe day where
  root := dayModule.toName
  exeName := dayModule.replace "." "-"

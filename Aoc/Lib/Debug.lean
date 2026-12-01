/-! Debugging helpers, meant to be dropped inside a `|>` pipeline. Output goes to stderr. -/

namespace Aoc

/-- Prints `label: value` (via `Repr`) and returns the value unchanged.
`lines input |> peek "lines" |>.map f` -/
def peek {α : Type} [Repr α] (label : String) (x : α) : α :=
  dbgTrace s!"{label}: {repr x}" fun _ => x

/-- Like `peek`, but shows `f x` instead of `x`, e.g. `peek' "size" List.length`. -/
def peek' {α β : Type} [Repr β] (label : String) (f : α → β) (x : α) : α :=
  dbgTrace s!"{label}: {repr (f x)}" fun _ => x

end Aoc

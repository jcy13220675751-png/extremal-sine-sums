import SinSum.SymbolicSolution

/-! Run with `lake env lean --run Run.lean 1`. Coefficients are printed in
increasing powers. Each line after the systems header is one alternative. -/
private def formatList {α : Type} (item : α → String) (xs : List α) : String :=
  "[" ++ String.intercalate ", " (xs.map item) ++ "]"

def main (args : List String) : IO UInt32 := do
  let [arg] := args | IO.eprintln "Supply one positive integer n."; return 2
  let some n := arg.toNat? | IO.eprintln "Supply one positive integer n."; return 2
  if hn : 0 < n then
    let s := SinSum.SymbolicSolution.solve n hn
    IO.println s!"Optimal integer frequencies  {formatList toString (List.ofFn s.optimum.frequencies)}"
    IO.println s!"Polynomial coefficients, constant term first  {formatList toString s.optimum.coefficients}"
    IO.println s!"Open isolating interval  ({s.optimum.lower}, {s.optimum.upper})"
    IO.println "Alternative homogeneous equation systems, one list of rows per line"
    for rows in s.equations do
      IO.println (formatList (fun row => formatList toString (List.ofFn row)) rows)
    return 0
  else
    IO.eprintln "The problem requires n to be positive."
    return 2

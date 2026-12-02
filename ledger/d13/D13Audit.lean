import D13Bounds
import D13Endpoint
import D13Pin
import D13Reduction
import D13Incidence
import D13EndToEnd
import D13NAE
import D13Score

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules : List Name := [`D13Bounds, `D13Endpoint, `D13Pin, `D13Reduction, `D13Incidence, `D13EndToEnd, `D13NAE, `D13Score]
  let allowed : List Name := [``propext,``Classical.choice,``Quot.sound]
  let mut counts : Std.HashMap Name Nat := {}
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let moduleName := env.header.moduleNames[idx.toNat]!
    if !modules.contains moduleName then continue
    if ci matches .thmInfo _ then
      counts := counts.insert moduleName ((counts.getD moduleName 0)+1)
      for a in ← collectAxioms n do
        unless allowed.contains a do throwError m!"Unexpected axiom {a} at {n}"
  for m in modules do
    let some k := counts[m]? | throwError m!"Missing module {m}"
    logInfo m!"Companion audit {m}: {k} theorems, standard axioms only"

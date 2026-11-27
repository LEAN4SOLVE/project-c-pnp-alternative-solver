import Mathlib
theorem foo1 : 1 + 1 = 2 := rfl
theorem foo2 (a b : ℕ) : a + b = b + a := by omega
theorem foo3 (a : ℝ) (h : 0 < a) : 0 < a ^ 2 := by positivity

open Lean Elab Command in
elab "#audit_axioms2" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut n := 0
  let mut st : CollectAxioms.State := {}
  for (name, ci) in env.constants.map₂.toList do
    if ci matches .thmInfo _ then
      n := n + 1
      let (_, st') := ((CollectAxioms.collect name).run env).run st
      st := st'
  let bad := st.axioms.filter (fun ax => !(allowed.contains ax))
  if bad.isEmpty then
    logInfo m!"AXIOM AUDIT PASSED: {n} theorems in this file use only propext/Classical.choice/Quot.sound. No sorryAx or custom axioms."
  else
    throwError m!"AXIOM AUDIT FAILED: {bad}"

#audit_axioms2
theorem bad1 : False := sorry
#audit_axioms2

import Mathlib
import PCPrefix
open Real
theorem xorGadget_energy_formula (x : Fin 3 → ℝ) :
    xorGadget.toSystem.totalEnergy x = 1 / 2 - x 0 * x 1 * x 2 / 2 ∨
    xorGadget.toSystem.totalEnergy x = 1 / 2 + x 0 * x 1 * x 2 / 2 := by
  first
  | (left; simp [xorGadget, Formula3.toSystem, ClauseSystem.totalEnergy, ClauseSystem.clauseEnergy, literalDefect, Fin.sum_univ_succ, Fin.prod_univ_succ]; ring)
  | (right; simp [xorGadget, Formula3.toSystem, ClauseSystem.totalEnergy, ClauseSystem.clauseEnergy, literalDefect, Fin.sum_univ_succ, Fin.prod_univ_succ]; ring)

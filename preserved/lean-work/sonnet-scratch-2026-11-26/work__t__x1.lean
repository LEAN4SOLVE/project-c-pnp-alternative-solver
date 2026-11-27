import PCBase
noncomputable section
open Real
/-- [Sonnet] Sheet 003 claim 095 at the real object `xorGadget`: positive energy `1/2` at the centre, and every mixed second
difference of the total energy at the centre vanishes (the Hessian is zero), though the centre is interior. -/
theorem bset_xorGadget_centre_hessian_zero (i k : Fin 3) (hik : i ≠ k) (s t : ℝ) :
    xorGadget.toSystem.totalEnergy (fun _ => 0) = 1 / 2 ∧
    xorGadget.toSystem.totalEnergy (Function.update (Function.update (fun _ => (0:ℝ)) i s) k t)
      - xorGadget.toSystem.totalEnergy (Function.update (fun _ => (0:ℝ)) i s)
      - xorGadget.toSystem.totalEnergy (Function.update (fun _ => (0:ℝ)) k t)
      + xorGadget.toSystem.totalEnergy (fun _ => (0:ℝ)) = 0 := by
  refine ⟨xorGadget_origin_energy, ?_⟩
  fin_cases i <;> fin_cases k <;> simp at hik <;>
    simp [xorGadget, Formula3.toSystem, ClauseSystem.totalEnergy, ClauseSystem.clauseEnergy, literalDefect,
      Fin.sum_univ_succ, Function.update, Fin.ext_iff] <;> ring

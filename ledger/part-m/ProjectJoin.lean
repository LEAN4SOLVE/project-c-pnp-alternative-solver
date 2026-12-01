import ProjectC
import Port

namespace PartM.ProjectJoin
/-- Each original variable is a single designated edge of a fresh K5 core;
the old clauses read only those edges. The complete violation threshold is preserved. -/
theorem preserves_maxsat {n m : ℕ} (F : Formula3 n m) (d : ℕ) :
    (∃ x, Port.joined (astraB_viol F) x ≤ d) ↔
    ∃ b, astraB_viol F b ≤ d := Port.threshold_iff _ _

theorem preserves_sat {n m : ℕ} (F : Formula3 n m) :
    (∃ x, Port.joined (astraB_viol F) x = 0) ↔ F.satisfiable := by
  have hzero (b : Fin n → Bool) : astraB_viol F b = 0 ↔ F.satBy b := by
    simp [astraB_viol,Formula3.satBy,Finset.sum_eq_zero_iff]
  simpa [Nat.le_zero,hzero,Formula3.satisfiable] using preserves_maxsat F 0

#print axioms preserves_sat
end PartM.ProjectJoin

import ProjectC

noncomputable section

def clippedCap2Audit (S : ℕ) : ℕ :=
  let r := S / 3
  match S % 3 with
  | 0 => 3 * (r ^ 2) + 2 * r + 1
  | 1 => 3 * (r ^ 2) + 4 * r + 1
  | _ => 3 * (r ^ 2) + 6 * r + 3

theorem ah_clipped_capacity_third_increment_counterexample :
    ¬ (clippedCap2Audit (3 * (0 + 1)) =
      clippedCap2Audit (3 * 0 + 2) + 2 * 0 + 2) := by
  norm_num [clippedCap2Audit]

theorem ah_recovered_decider_claim_requires_repair :
    ¬ (∀ r : ℕ, clippedCap2Audit (3 * (r + 1)) =
      clippedCap2Audit (3 * r + 2) + 2 * r + 2) := by
  intro h
  have h0 := h 0
  exact ah_clipped_capacity_third_increment_counterexample h0

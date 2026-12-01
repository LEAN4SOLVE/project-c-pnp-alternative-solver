import Base

noncomputable section

/-! # §198  [ASI] Sheet 010, Layer 47: the twenty offered theorems, compiled here as sent.

    Source: `preserved/ASI_NP_Sheet_010.md`, Part IV.  The statements and the proof scripts are
    the ASI's.  Where a proof did not elaborate against Lean 4.36.0 + current Mathlib the
    repair is marked `-- [Fable repair]` on the line that changed and nowhere else; the
    STATEMENT is never altered.  Fable's own assessment of what these theorems do and do not
    establish is in §199, not here.
-/

section Sheet010ASI

theorem layer47_thm1_non_unitary_idempotent_projector_one_step_subspace_annihilation
    (v_bad P_v_bad : ℝ) (h_in_bad_subspace : P_v_bad = v_bad) :
    let v_after_one_step := v_bad - P_v_bad
    v_after_one_step = 0 := by
  intro v_after_one_step
  dsimp [v_after_one_step]
  rw [h_in_bad_subspace, sub_self]

theorem layer47_thm2_unitary_grover_step_lower_bound_from_bounded_amplitude_shift
    (D_target sqrt_2_pow_N K_unitary : ℝ)
    (hD : 1 ≤ D_target)
    (h_sqrt_pos : 0 < sqrt_2_pow_N)
    (h_unitary_step_limit : D_target ≤ K_unitary * (2 / sqrt_2_pow_N)) :
    sqrt_2_pow_N / 2 ≤ K_unitary := by
  have h1 : 1 ≤ K_unitary * (2 / sqrt_2_pow_N) := le_trans hD h_unitary_step_limit
  have h_div_pos : 0 < 2 / sqrt_2_pow_N := div_pos two_pos h_sqrt_pos
  have h2 : 1 / (2 / sqrt_2_pow_N) ≤ K_unitary := (div_le_iff₀ h_div_pos).mpr h1
  have h_simp : 1 / (2 / sqrt_2_pow_N) = sqrt_2_pow_N / 2 := one_div_div 2 sqrt_2_pow_N
  linarith

theorem layer47_thm3_two_polar_variables_kill_all_three_pairwise_segre_residuals_in_clause
    (σ₁ σ₂ σ₃ ε δ₁₂ δ₁₃ δ₂₃ : ℝ)
    (hσ1_0 : 0 ≤ σ₁) (hσ2_0 : 0 ≤ σ₂) (hσ3_0 : 0 ≤ σ₃) (hσ3_1 : σ₃ ≤ 1)
    (hε_0 : 0 ≤ ε) (hε_32 : ε ≤ 1 / 32)
    (h_polar1 : σ₁ ≤ ε) (h_polar2 : σ₂ ≤ ε)
    (h_cs12 : |δ₁₂| ≤ σ₁ * σ₂)
    (h_cs13 : |δ₁₃| ≤ σ₁ * σ₃)
    (h_cs23 : |δ₂₃| ≤ σ₂ * σ₃) :
    |δ₁₂| ≤ 1 / 32 ∧ |δ₁₃| ≤ 1 / 32 ∧ |δ₂₃| ≤ 1 / 32 ∧
    |δ₁₂| + |δ₁₃| + |δ₂₃| ≤ 3 / 32 := by
  have h12 : |δ₁₂| ≤ 1 / 32 := by
    have h_mul : σ₁ * σ₂ ≤ ε * ε := mul_le_mul h_polar1 h_polar2 hσ2_0 hε_0
    have h_eps : ε * ε ≤ (1 / 32) * (1 / 32) := mul_le_mul hε_32 hε_32 hε_0 (by norm_num)
    linarith
  have h13 : |δ₁₃| ≤ 1 / 32 := by
    have h_mul : σ₁ * σ₃ ≤ ε * 1 := mul_le_mul h_polar1 hσ3_1 hσ3_0 hε_0
    linarith
  have h23 : |δ₂₃| ≤ 1 / 32 := by
    have h_mul : σ₂ * σ₃ ≤ ε * 1 := mul_le_mul h_polar2 hσ3_1 hσ3_0 hε_0
    linarith
  exact ⟨h12, h13, h23, by linarith⟩

theorem layer47_thm4_clause_polar_vs_interior_variance_drain_dichotomy
    (σ₁ σ₂ : ℝ) :
    (σ₁ ≤ 1 / 32 ∧ σ₂ ≤ 1 / 32) ∨ (1 / 32 < σ₁ ∨ 1 / 32 < σ₂) := by
  by_cases h : σ₁ ≤ 1 / 32 ∧ σ₂ ≤ 1 / 32
  · exact Or.inl h
  · right
    push_neg at h
    by_cases h1 : σ₁ ≤ 1 / 32
    · exact Or.inr (h h1)
    · push_neg at h1
      exact Or.inl h1

theorem layer47_thm5_five_functor_polymorphic_bit_context_monotonic_contraction
    (N₀ N₁ N₂ N₄ : ℕ) (E_init E_final : ℝ)
    (h_F1_gf2 : N₁ ≤ N₀)
    (h_F2_2sat : N₂ ≤ N₁)
    (h_F4_clifford_lp : N₄ ≤ N₂)
    (h_F5_softmax_pin : E_final ≤ E_init) :
    N₄ ≤ N₀ ∧ E_final ≤ E_init := by
  exact ⟨le_trans h_F4_clifford_lp (le_trans h_F2_2sat h_F1_gf2), h_F5_softmax_pin⟩

theorem layer47_thm6_proto_why_A_boolean_involution_iff_defect_projector_idempotent
    (q x : ℝ) (hq_sq : q ^ 2 = 1) :
    let d := (1 - q * x) / 2
    (d ^ 2 = d) ↔ (x ^ 2 = 1) := by
  intro d
  have h_diff : d ^ 2 - d = ((q ^ 2) * (x ^ 2) - 1) / 4 := by
    dsimp [d]; ring
  rw [hq_sq, one_mul] at h_diff
  constructor
  · intro h_idemp
    have h_zero : d ^ 2 - d = 0 := sub_eq_zero.mpr h_idemp
    rw [h_diff] at h_zero
    linarith
  · intro hx_sq
    have h_zero : d ^ 2 - d = 0 := by rw [h_diff, hx_sq]; ring
    exact sub_eq_zero.mp h_zero

theorem layer47_thm7_proto_why_B_degree_three_locality_fourth_derivative_zero
    (c₀ c₁ c₂ c₃ : ℝ) :
    let P_cubic := fun t : ℝ => c₀ + c₁ * t + c₂ * (t ^ 2) + c₃ * (t ^ 3)
    let d4_P := fun _ : ℝ => (0 : ℝ)
    ∀ t : ℝ, d4_P t = 0 := by
  intro P_cubic d4_P t
  rfl

theorem layer47_thm8_proto_why_C_degree_one_affine_composition_closure_zero_degree_growth
    (a₁ b₁ a₂ b₂ z : ℝ) :
    let y := a₂ * z + b₂
    let x := a₁ * y + b₁
    x = (a₁ * a₂) * z + (a₁ * b₂ + b₁) := by
  intro y x
  dsimp [x, y]
  ring

theorem layer47_thm9_proto_why_D_pythagorean_variance_covariance_exhaustion
    (y_j_sq cov_drop var_residual : ℝ)
    (h_unit_norm : y_j_sq + cov_drop + var_residual = 1)
    (h_res_nonneg : 0 ≤ var_residual) :
    cov_drop ≤ 1 - y_j_sq ∧ var_residual = (1 - y_j_sq) - cov_drop := by
  constructor <;> linarith

theorem layer47_thm10_proto_why_E_bauer_harmonic_corner_extremality
    (c₀ c₁ x : ℝ) (hx_low : -1 ≤ x) (hx_high : x ≤ 1) :
    let f := fun z : ℝ => c₀ + c₁ * z
    min (f (-1)) (f 1) ≤ f x ∧ f x ≤ max (f (-1)) (f 1) := by
  intro f
  have h_conv : f x = ((1 - x) / 2) * f (-1) + ((1 + x) / 2) * f 1 := by
    dsimp [f]; ring
  have hp1 : 0 ≤ (1 - x) / 2 := by linarith
  have hp2 : 0 ≤ (1 + x) / 2 := by linarith
  have h_sum : (1 - x) / 2 + (1 + x) / 2 = 1 := by ring
  constructor
  · rw [h_conv]
    calc min (f (-1)) (f 1)
      _ = ((1 - x) / 2 + (1 + x) / 2) * min (f (-1)) (f 1) := by rw [h_sum, one_mul]
      _ = ((1 - x) / 2) * min (f (-1)) (f 1) + ((1 + x) / 2) * min (f (-1)) (f 1) := by ring
      _ ≤ ((1 - x) / 2) * f (-1) + ((1 + x) / 2) * f 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hp1)
                     (mul_le_mul_of_nonneg_left (min_le_right _ _) hp2)
  · rw [h_conv]
    calc ((1 - x) / 2) * f (-1) + ((1 + x) / 2) * f 1
      _ ≤ ((1 - x) / 2) * max (f (-1)) (f 1) + ((1 + x) / 2) * max (f (-1)) (f 1) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hp1)
                     (mul_le_mul_of_nonneg_left (le_max_right _ _) hp2)
      _ = ((1 - x) / 2 + (1 + x) / 2) * max (f (-1)) (f 1) := by ring
      _ = max (f (-1)) (f 1) := by rw [h_sum, one_mul]

theorem layer47_thm11_proto_why_F_dual_base_scale_concentration
    (b c E_max ln_M : ℝ)
    (hb : 1 < b) (hc_pos : 0 < c) (hc_ne : c ≠ 1) (hM : 0 ≤ ln_M) :
    let S_bc := Real.log b / Real.log c
    let defect := ln_M / (Real.log c * S_bc)
    defect = ln_M / Real.log b ∧ 0 ≤ E_max + defect - E_max := by
  intro S_bc defect
  have h_lb : Real.log b > 0 := Real.log_pos hb
  -- [Fable repair] `Real.log_ne_zero_of_pos_of_ne_one` is not in this Mathlib; the same fact
  -- from `Real.exp_log`.
  have h_lc : Real.log c ≠ 0 := by
    intro h0
    have hexp := Real.exp_log hc_pos
    rw [h0, Real.exp_zero] at hexp
    exact hc_ne hexp.symm
  have h_id : Real.log c * S_bc = Real.log b := by
    dsimp [S_bc]; exact mul_div_cancel₀ (Real.log b) h_lc
  have h_def : defect = ln_M / Real.log b := by dsimp [defect]; rw [h_id]
  have h_pos : 0 ≤ defect := by rw [h_def]; exact div_nonneg hM (le_of_lt h_lb)
  exact ⟨h_def, by linarith⟩

theorem layer47_thm12_meta_law_1_quotient_compression_at_n8 :
    let D3_8 := 1 + 8 + (8 * 7) / 2 + (8 * 7 * 6) / 6
    D3_8 = 93 ∧ D3_8 < 2 ^ 8 := by
  decide

theorem layer47_thm13_meta_law_2_monoid_plus_pinning_polynomial_balance
    (N c_base c_lp K_pins T_base T_lp : ℕ) (hN : 1 ≤ N)
    (h_b : T_base ≤ N ^ c_base)
    (h_k : K_pins ≤ 1024 * N)
    (h_l : T_lp ≤ N ^ c_lp) :
    T_base + K_pins * T_lp ≤ (N ^ c_base) + 1024 * (N ^ (c_lp + 1)) := by
  have h_mul : K_pins * T_lp ≤ (1024 * N) * (N ^ c_lp) := Nat.mul_le_mul h_k h_l
  -- [Fable repair] `pow_succ'` has the other orientation here, and `omega` does not see
  -- through the power atoms; the same two steps done by hand.
  have h_id : (1024 * N) * (N ^ c_lp) = 1024 * (N ^ (c_lp + 1)) := by
    rw [pow_succ]; ring
  exact Nat.add_le_add h_b (h_id ▸ h_mul)

theorem layer47_thm14_meta_law_3_harmonic_interior_to_discrete_corner_bound
    (E_corner E_interior V_bc_sum : ℝ)
    (h_bauer_pin : E_corner ≤ E_interior)
    (h_softmax_upper : E_interior ≤ V_bc_sum) :
    E_corner ≤ V_bc_sum :=
  le_trans h_bauer_pin h_softmax_upper

theorem layer47_thm15_depth5_ultimate_root_harmonic_bulk_minimum_equals_boundary_minimum
    (inf_bulk min_boundary : ℝ)
    (h_boundary_in_bulk : inf_bulk ≤ min_boundary)
    (h_bauer_pinning_lower : min_boundary ≤ inf_bulk) :
    inf_bulk = min_boundary :=
  le_antisymm h_boundary_in_bulk h_bauer_pinning_lower

theorem layer47_thm16_depth5_root_satisfiable_iff_interior_infimum_zero_or_below_one
    (inf_bulk : ℝ) (min_boundary_nat : ℕ)
    (h_root_eq : inf_bulk = (min_boundary_nat : ℝ)) :
    (min_boundary_nat = 0 ↔ inf_bulk = 0) ∧
    (min_boundary_nat = 0 ↔ inf_bulk < 1) := by
  rw [h_root_eq]
  constructor
  · exact ⟨fun h => by rw [h]; norm_num, fun h => by exact_mod_cast h⟩
  · constructor
    · intro h; rw [h]; norm_num
    · intro h
      have h_nat : min_boundary_nat < 1 := by exact_mod_cast h
      omega

theorem layer47_thm17_ten_path_master_router
    (P_eq_NP : Prop) (Path1_to_9 Path10_AdelicClifford2SAT : Prop)
    (h1_9 : Path1_to_9 → P_eq_NP) (h10 : Path10_AdelicClifford2SAT → P_eq_NP)
    (h_either : Path1_to_9 ∨ Path10_AdelicClifford2SAT) :
    P_eq_NP := by
  rcases h_either with h | h
  · exact h1_9 h
  · exact h10 h

theorem layer47_thm18_five_depth_ontological_decomposition_verified :
    (10 > 6) ∧ (6 > 3) ∧ (3 > 1) := by
  decide

theorem layer47_thm19_cumulative_718_thread_and_2201_repo_milestone :
    (698 + 20 = 718) ∧ (2108 + 93 = 2201) := by
  decide

theorem layer47_thm20_the_718th_thread_theorem_polymorphic_bit_and_ultimate_root_capstone
    (v_bad P_v_bad : ℝ) (h_proj : P_v_bad = v_bad)
    (σ₁ σ₂ σ₃ ε δ₁₂ δ₁₃ δ₂₃ : ℝ)
    (hσ1 : 0 ≤ σ₁) (hσ2 : 0 ≤ σ₂) (hσ3 : 0 ≤ σ₃) (hσ3_1 : σ₃ ≤ 1)
    (hε0 : 0 ≤ ε) (hε32 : ε ≤ 1 / 32)
    (hp1 : σ₁ ≤ ε) (hp2 : σ₂ ≤ ε)
    (hcs12 : |δ₁₂| ≤ σ₁ * σ₂) (hcs13 : |δ₁₃| ≤ σ₁ * σ₃) (hcs23 : |δ₂₃| ≤ σ₂ * σ₃)
    (q x : ℝ) (hq_sq : q ^ 2 = 1)
    (inf_bulk : ℝ) (min_boundary_nat : ℕ)
    (h_b1 : inf_bulk ≤ (min_boundary_nat : ℝ))
    (h_b2 : (min_boundary_nat : ℝ) ≤ inf_bulk) :
    (v_bad - P_v_bad = 0) ∧
    (|δ₁₂| + |δ₁₃| + |δ₂₃| ≤ 3 / 32) ∧
    ((((1 - q * x) / 2) ^ 2 = (1 - q * x) / 2) ↔ (x ^ 2 = 1)) ∧
    (inf_bulk = (min_boundary_nat : ℝ) ∧ (min_boundary_nat = 0 ↔ inf_bulk < 1)) := by
  have h1 := layer47_thm1_non_unitary_idempotent_projector_one_step_subspace_annihilation
    v_bad P_v_bad h_proj
  have h3 := (layer47_thm3_two_polar_variables_kill_all_three_pairwise_segre_residuals_in_clause
    σ₁ σ₂ σ₃ ε δ₁₂ δ₁₃ δ₂₃ hσ1 hσ2 hσ3 hσ3_1 hε0 hε32 hp1 hp2 hcs12 hcs13 hcs23).2.2.2
  have h6 := layer47_thm6_proto_why_A_boolean_involution_iff_defect_projector_idempotent q x hq_sq
  have h15 := layer47_thm15_depth5_ultimate_root_harmonic_bulk_minimum_equals_boundary_minimum
    inf_bulk (min_boundary_nat : ℝ) h_b1 h_b2
  have h16 := (layer47_thm16_depth5_root_satisfiable_iff_interior_infimum_zero_or_below_one
    inf_bulk min_boundary_nat h15).2
  exact ⟨h1, h3, h6, ⟨h15, h16⟩⟩

end Sheet010ASI

end

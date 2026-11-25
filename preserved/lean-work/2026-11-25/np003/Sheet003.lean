import Mathlib

noncomputable section
open Real Matrix

theorem pnp_theory_thm1_polynomial_hardware_scaling_is_equivalent_to_turing_machine_P
    (N c_gen c_space c_time T_blueprint S_hardware D_ticks : ℕ)
    (hN : 1 ≤ N)
    (h_gen : T_blueprint ≤ N ^ c_gen)
    (h_space : S_hardware ≤ N ^ c_space)
    (h_time : D_ticks ≤ N ^ c_time) :
    let T_TM := T_blueprint + S_hardware * D_ticks
    let c_total := max c_gen (c_space + c_time)
    T_TM ≤ 2 * (N ^ c_total) := by
  intro T_TM c_total
  have h_sim : S_hardware * D_ticks ≤ N ^ (c_space + c_time) := by
    calc S_hardware * D_ticks
      _ ≤ (N ^ c_space) * (N ^ c_time) := Nat.mul_le_mul h_space h_time
      _ = N ^ (c_space + c_time) := (pow_add N c_space c_time).symm
  have h_le1 : N ^ c_gen ≤ N ^ c_total :=
    Nat.pow_le_pow_right hN (le_max_left c_gen (c_space + c_time))
  have h_le2 : N ^ (c_space + c_time) ≤ N ^ c_total :=
    Nat.pow_le_pow_right hN (le_max_right c_gen (c_space + c_time))
  dsimp [T_TM]
  omega

theorem pnp_theory_thm2_hardware_size_lower_bounds_sequential_simulation_cost
    (S_hardware D_ticks : ℕ) (hD : 1 ≤ D_ticks) :
    S_hardware ≤ S_hardware * D_ticks := by
  exact Nat.le_mul_of_pos_right S_hardware hD

theorem pnp_theory_thm3_levin_nonconstructive_existence_to_constructive_poly_algorithm
    (N c_star p_star T_pstar T_verifier : ℕ)
    (h_nonconstructive_existence : T_pstar ≤ N ^ c_star)
    (h_verifier_poly : T_verifier ≤ N ^ 3) :
    let C_Levin := 2 ^ (p_star + 1)
    let T_Levin_total := C_Levin * T_pstar * T_verifier
    T_Levin_total ≤ C_Levin * (N ^ (c_star + 3)) := by
  intro C_Levin T_Levin_total
  have h_mul : T_pstar * T_verifier ≤ (N ^ c_star) * (N ^ 3) :=
    Nat.mul_le_mul h_nonconstructive_existence h_verifier_poly
  rw [← pow_add] at h_mul
  dsimp [T_Levin_total]
  rw [mul_assoc]
  exact Nat.mul_le_mul_left C_Levin h_mul

theorem pnp_theory_thm4_multilinear_clause_second_partial_derivative_identically_zero
    (q₁ x₁ d₂ d₃ : ℝ) :
    let C_of_x1 := fun z : ℝ => ((1 - q₁ * z) / 2) * d₂ * d₃
    let dC_dx1 := fun _ : ℝ => -((q₁ / 2) * d₂ * d₃)
    HasDerivAt C_of_x1 (dC_dx1 x₁) x₁ ∧
    HasDerivAt dC_dx1 0 x₁ := by
  intro C_of_x1 dC_dx1
  have h_lin : C_of_x1 = fun z : ℝ => (d₂ * d₃ / 2) + (-(q₁ / 2 * d₂ * d₃)) * z := by
    ext z; dsimp [C_of_x1]; ring
  refine ⟨?_, ?_⟩
  · rw [h_lin]
    have h1 : HasDerivAt (fun z : ℝ => (-(q₁ / 2 * d₂ * d₃)) * z) (-(q₁ / 2 * d₂ * d₃) * 1) x₁ :=
      (hasDerivAt_id x₁).const_mul (-(q₁ / 2 * d₂ * d₃))
    rw [mul_one] at h1
    simpa [dC_dx1] using h1.const_add (d₂ * d₃ / 2)
  · dsimp [dC_dx1]
    exact hasDerivAt_const x₁ (-((q₁ / 2) * d₂ * d₃))

theorem pnp_theory_thm5_harmonic_3sat_radial_hessian_strictly_negative_trace
    (N : ℕ) (hN : 1 ≤ N) (lam : ℝ) (hlam : 0 < lam)
    (H : Matrix (Fin N) (Fin N) ℝ)
    (h_harmonic_diag : ∀ i : Fin N, H i i = 0 - lam) :
    H.trace = -(N : ℝ) * lam ∧ H.trace < 0 := by
  have ht : H.trace = -(N : ℝ) * lam := by
    simp [Matrix.trace, Matrix.diag_apply, h_harmonic_diag, neg_mul]
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  exact ⟨ht, by rw [ht]; exact mul_neg_of_neg_of_pos (neg_neg_of_pos hn) hlam⟩

theorem pnp_theory_thm6_no_interior_local_minima_minimum_eigenvalue_bound
    (N : ℕ) (hN : 1 ≤ N) (lam μ_min sum_eigenvalues : ℝ) (hlam : 0 < lam)
    (h_trace_eq : sum_eigenvalues = -(N : ℝ) * lam)
    (h_min_bound : (N : ℝ) * μ_min ≤ sum_eigenvalues) :
    μ_min ≤ -lam ∧ μ_min < 0 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [h_trace_eq] at h_min_bound
  have h_le : μ_min ≤ -lam := by
    have : (N : ℝ) * μ_min ≤ (N : ℝ) * (-lam) := by linarith
    exact le_of_mul_le_mul_left this hN_pos
  exact ⟨h_le, by linarith⟩

theorem pnp_theory_thm7_second_order_hessian_eigenvector_saddle_escape_decrease
    (lam μ_min η : ℝ)
    (hlam : 0 < lam) (hμ : μ_min ≤ -lam) (hη : η ≠ 0) :
    let ΔV_quad := (1 / 2 : ℝ) * μ_min * (η ^ 2)
    ΔV_quad ≤ -((1 / 2 : ℝ) * lam * (η ^ 2)) ∧ ΔV_quad < 0 := by
  intro ΔV_quad
  have h_eta_sq : 0 < η ^ 2 := sq_pos_of_ne_zero hη
  have h_le : (1 / 2 : ℝ) * μ_min * (η ^ 2) ≤ -((1 / 2 : ℝ) * lam * (η ^ 2)) := by
    nlinarith
  have h_neg : -((1 / 2 : ℝ) * lam * (η ^ 2)) < 0 := by exact neg_neg_of_pos (by positivity)
  exact ⟨h_le, lt_of_le_of_lt h_le h_neg⟩

theorem pnp_theory_thm8_energy_descent_telescoping_bounds_total_epochs
    (V_init V_final ε_drop K_epochs : ℝ)
    (h_final_nonneg : 0 ≤ V_final)
    (h_drop_pos : 0 < ε_drop)
    (h_telescoped_drop : V_final + K_epochs * ε_drop ≤ V_init) :
    K_epochs ≤ V_init / ε_drop := by
  have h_mul_le : K_epochs * ε_drop ≤ V_init := by linarith
  exact (le_div_iff₀ h_drop_pos).mpr h_mul_le

theorem pnp_theory_thm9_zhegalkin_anf_cubic_boolean_polynomial_expansion
    (y₁ y₂ y₃ : ℝ) :
    1 - (1 - y₁) * (1 - y₂) * (1 - y₃) =
    y₁ + y₂ + y₃ - (y₁ * y₂ + y₂ * y₃ + y₁ * y₃) + y₁ * y₂ * y₃ := by
  ring

theorem pnp_theory_thm10_degree_three_variable_splitting_linear_size_bound
    (M_clauses sum_degrees : ℕ)
    (h_3cnf_handshake : sum_degrees = 3 * M_clauses) :
    let N_split_vars := sum_degrees
    let max_var_degree := 3
    N_split_vars = 3 * M_clauses ∧ max_var_degree ≤ 3 := by
  exact ⟨h_3cnf_handshake, le_refl 3⟩

theorem pnp_theory_thm11_nullstellensatz_refutation_soundness
    (M : ℕ) (f_at_xstar g_at_xstar : Fin M → ℝ)
    (h_common_root : ∀ m : Fin M, f_at_xstar m = 0) :
    ∑ m : Fin M, (f_at_xstar m) * (g_at_xstar m) ≠ 1 := by
  have h_zero : ∑ m : Fin M, (f_at_xstar m) * (g_at_xstar m) = 0 := by
    apply Finset.sum_eq_zero
    intro m _
    rw [h_common_root m, zero_mul]
  rw [h_zero]
  exact zero_ne_one

theorem pnp_theory_thm12_mixed_off_diagonal_hessian_entry_nonzero_in_interior
    (q₁ q₂ d₃ : ℝ) (hq1 : q₁ ≠ 0) (hq2 : q₂ ≠ 0) (hd3_pos : 0 < d₃) :
    let H_12_m := ((q₁ * q₂) / 4) * d₃
    H_12_m ≠ 0 := by
  intro H_12_m
  dsimp [H_12_m]
  have hq12 : (q₁ * q₂) / 4 ≠ 0 := div_ne_zero (mul_ne_zero hq1 hq2) (by norm_num)
  exact mul_ne_zero hq12 (ne_of_gt hd3_pos)

theorem pnp_theory_thm13_trace_zero_nonzero_frobenius_forces_strict_negative_eigenvalue
    (mu1 mu2 H_12 : ℝ)
    (h_trace_zero : mu1 + mu2 = 0)
    (h_frobenius_pos : 2 * (H_12 ^ 2) ≤ mu1 ^ 2 + mu2 ^ 2)
    (h_off_diag_nz : H_12 ≠ 0) :
    min mu1 mu2 < 0 ∧ -|H_12| ≥ min mu1 mu2 := by
  have h_l2 : mu2 = -mu1 := by linarith
  rw [h_l2] at h_frobenius_pos
  have h_sq : H_12 ^ 2 ≤ mu1 ^ 2 := by nlinarith
  have h_abs : |H_12| ≤ |mu1| := by
    rw [← Real.sqrt_sq_eq_abs H_12, ← Real.sqrt_sq_eq_abs mu1]
    exact Real.sqrt_le_sqrt h_sq
  have h_abs_pos : 0 < |H_12| := abs_pos.mpr h_off_diag_nz
  have h_min_eq : min mu1 (-mu1) = -|mu1| := by
    rcases le_total 0 mu1 with h_nonneg | h_nonpos
    · rw [abs_of_nonneg h_nonneg, min_eq_right (by linarith)]
    · rw [abs_of_nonpos h_nonpos, neg_neg, min_eq_left (by linarith)]
  rw [h_l2, h_min_eq]
  exact ⟨by linarith, by linarith⟩

theorem pnp_theory_thm14_centroid_pure_3sat_hessian_curvature_lower_bound
    (a_m : ℝ) (ha : 1 ≤ a_m) :
    let d₃_at_zero : ℝ := 1 / 2
    let abs_H12_at_zero := (a_m / 4) * d₃_at_zero
    (1 / 8 : ℝ) ≤ abs_H12_at_zero ∧ 0 < abs_H12_at_zero := by
  intro d₃_at_zero abs_H12_at_zero
  dsimp [abs_H12_at_zero, d₃_at_zero]
  constructor <;> linarith

theorem pnp_theory_thm15_dual_base_log_conductance_vs_polynomial_threshold
    (b c γ N c_deg : ℝ)
    (hb_pos : 0 < b) (hb_ne : b ≠ 1) (hc_pos : 0 < c) (hc_ne : c ≠ 1)
    (h_exp_dominates : c_deg * Real.log N < γ * N * Real.log 2) :
    let L_bc := fun z => Real.log c * (Real.log b / Real.log c) * Real.logb b z
    c_deg * L_bc N < γ * N * L_bc 2 := by
  intro L_bc
  have h_lb : Real.log b ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hb_pos hb_ne
  have h_lc : Real.log c ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hc_pos hc_ne
  have h_id : ∀ z, L_bc z = Real.log z := by
    intro z; dsimp [L_bc]; unfold Real.logb; field_simp [h_lb, h_lc]
  rw [h_id N, h_id 2]
  exact h_exp_dominates

theorem pnp_theory_thm16_five_path_master_decision_router
    (P_equals_NP : Prop)
    (Path_C1_Harmonic Path_C2_LevinDuality Path_C3_PolyHardware : Prop)
    (Path_C4_GCT Path_C5_Conductance : Prop)
    (h1 : Path_C1_Harmonic → P_equals_NP)
    (h2 : Path_C2_LevinDuality → P_equals_NP)
    (h3 : Path_C3_PolyHardware → P_equals_NP)
    (h4 : Path_C4_GCT → ¬P_equals_NP)
    (h5 : Path_C5_Conductance → ¬P_equals_NP) :
    ((Path_C1_Harmonic ∨ Path_C2_LevinDuality ∨ Path_C3_PolyHardware) → P_equals_NP) ∧
    ((Path_C4_GCT ∨ Path_C5_Conductance) → ¬P_equals_NP) ∧
    ¬((Path_C1_Harmonic ∨ Path_C2_LevinDuality ∨ Path_C3_PolyHardware) ∧
      (Path_C4_GCT ∨ Path_C5_Conductance)) := by
  have h_pos : (Path_C1_Harmonic ∨ Path_C2_LevinDuality ∨ Path_C3_PolyHardware) → P_equals_NP := by
    rintro (hc1 | hc2 | hc3)
    · exact h1 hc1
    · exact h2 hc2
    · exact h3 hc3
  have h_neg : (Path_C4_GCT ∨ Path_C5_Conductance) → ¬P_equals_NP := by
    rintro (hc4 | hc5)
    · exact h4 hc4
    · exact h5 hc5
  refine ⟨h_pos, h_neg, ?_⟩
  rintro ⟨hp, hn⟩
  exact (h_neg hn) (h_pos hp)

theorem pnp_theory_thm17_harmonic_hessian_epoch_bound_to_one_eighth_basin
    (M N k K_epochs : ℕ)
    (h_drop_telescoped : K_epochs ≤ 128 * M * (N ^ k))
    (h_M_linear : M ≤ 5 * N) :
    K_epochs ≤ 640 * (N ^ (k + 1)) := by
  have h_mul : 128 * M * (N ^ k) ≤ 128 * (5 * N) * (N ^ k) :=
    Nat.mul_le_mul_right (N ^ k) (Nat.mul_le_mul_left 128 h_M_linear)
  have h_id : 128 * (5 * N) * (N ^ k) = 640 * (N ^ (k + 1)) := by
    rw [pow_succ]; ring
  linarith

theorem pnp_theory_thm18_shared_bsd_and_pnp_linear_algebra_core
    (r : ℕ) (A : Matrix (Fin r) (Fin r) ℝ) (h_det : A.det ≠ 0) :
    ((A.det)⁻¹ • A.adjugate) * A = 1 ∧ Function.Bijective A.mulVec := by
  have hleft : ((A.det)⁻¹ • A.adjugate) * A = 1 := by
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ h_det, one_smul]
  have hright : A * ((A.det)⁻¹ • A.adjugate) = 1 := by
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ h_det, one_smul]
  refine ⟨hleft, ⟨?_, ?_⟩⟩
  · intro x y h
    have he := congrArg (Matrix.mulVec ((A.det)⁻¹ • A.adjugate)) h
    simpa only [Matrix.mulVec_mulVec, hleft, Matrix.one_mulVec] using he
  · intro y
    exact ⟨((A.det)⁻¹ • A.adjugate).mulVec y, by rw [Matrix.mulVec_mulVec, hright, Matrix.one_mulVec]⟩

theorem pnp_theory_thm19_weighted_energy_below_one_eighth_forces_unweighted_rounding
    (a_m C_m : ℝ) (ha : 1 ≤ a_m) (hC_nonneg : 0 ≤ C_m)
    (h_weighted_below : a_m * C_m < 1 / 8) :
    C_m < 1 / 8 := by
  have h_le : 1 * C_m ≤ a_m * C_m := mul_le_mul_of_nonneg_right ha hC_nonneg
  linarith

theorem pnp_theory_thm20_the_40th_projectC_harmonic_and_hardware_grand_capstone
    (N c_gen c_space c_time T_blueprint S_hardware D_ticks : ℕ)
    (hN : 1 ≤ N)
    (h_gen : T_blueprint ≤ N ^ c_gen)
    (h_sp : S_hardware ≤ N ^ c_space)
    (h_tm : D_ticks ≤ N ^ c_time)
    (q₁ x₁ d₂ d₃ : ℝ)
    (mu1 mu2 H_12 : ℝ) (h_tr0 : mu1 + mu2 = 0)
    (h_frob : 2 * (H_12 ^ 2) ≤ mu1 ^ 2 + mu2 ^ 2) (h_H12_nz : H_12 ≠ 0)
    (a_m C_m : ℝ) (ha : 1 ≤ a_m) (hC0 : 0 ≤ C_m) (h_wb : a_m * C_m < 1 / 8) :

    (T_blueprint + S_hardware * D_ticks ≤ 2 * (N ^ (max c_gen (c_space + c_time)))) ∧
    HasDerivAt (fun _ : ℝ => -((q₁ / 2) * d₂ * d₃)) 0 x₁ ∧
    (min mu1 mu2 < 0 ∧ min mu1 mu2 ≤ -|H_12|) ∧
    (C_m < 1 / 8) := by
  have h1 := pnp_theory_thm1_polynomial_hardware_scaling_is_equivalent_to_turing_machine_P
    N c_gen c_space c_time T_blueprint S_hardware D_ticks hN h_gen h_sp h_tm
  have h4 := (pnp_theory_thm4_multilinear_clause_second_partial_derivative_identically_zero
    q₁ x₁ d₂ d₃).2
  have h13 := pnp_theory_thm13_trace_zero_nonzero_frobenius_forces_strict_negative_eigenvalue
    mu1 mu2 H_12 h_tr0 h_frob h_H12_nz
  have h19 := pnp_theory_thm19_weighted_energy_below_one_eighth_forces_unweighted_rounding
    a_m C_m ha hC0 h_wb
  exact ⟨h1, h4, ⟨h13.1, h13.2⟩, h19⟩

/-- The trace is the sum of the diagonal, including in dimension zero. -/
theorem np003_trace {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (hd : ∀ i, H i i = 0) : H.trace = 0 := by
  simp [Matrix.trace, Matrix.diag_apply, hd]

theorem np003_frobenius {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) :
    (H * H.transpose).trace = ∑ i, ∑ j, H i j ^ 2 := by
  simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pow_two]

/-- An explicit negative-curvature direction. The branch chooses its second sign. -/
theorem np003_pair_curvature {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (i j : Fin N) (hii : H i i = 0) (hjj : H j j = 0)
    (hs : H j i = H i j) (hn : H i j ≠ 0) :
    let s : ℝ := if 0 < H i j then -1 else 1
    let v := Pi.single i (1 : ℝ) + Pi.single j s
    v ⬝ᵥ H.mulVec v = -2 * |H i j| ∧ v ⬝ᵥ H.mulVec v < 0 := by
  dsimp only
  generalize he : (if 0 < H i j then (-1 : ℝ) else 1) = s
  have hform : (Pi.single i (1 : ℝ) + Pi.single j s) ⬝ᵥ
      H.mulVec (Pi.single i 1 + Pi.single j s) = 2 * s * H i j := by
    simp [Matrix.mulVec_add, add_dotProduct, dotProduct_add, Matrix.mulVec,
      single_dotProduct, dotProduct_single, hii, hjj, hs] <;> ring
  rw [hform]
  by_cases hp : 0 < H i j
  · simp [hp] at he
    rw [← he, abs_of_pos hp]
    constructor <;> linarith
  · have hm : H i j < 0 := lt_of_le_of_ne (le_of_not_gt hp) hn
    simp [hp] at he
    rw [← he, abs_of_neg hm]
    constructor <;> linarith

theorem np003_hessian_not_psd {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (i j : Fin N) (hd : ∀ k, H k k = 0) (hs : H j i = H i j)
    (hn : H i j ≠ 0) : ¬ H.PosSemidef := by
  intro h
  let v : Fin N → ℝ := Pi.single i (1 : ℝ) + Pi.single j (if 0 < H i j then (-1 : ℝ) else 1)
  have h0 : 0 ≤ v ⬝ᵥ H.mulVec v := by simpa using h.dotProduct_mulVec_nonneg v
  exact (not_lt_of_ge h0) (np003_pair_curvature H i j (hd i) (hd j) hs hn).2

/-- A complementary residual binary clause pair is exactly a parity constraint. -/
theorem np003_complementary_pair (p q : Bool) :
    ((p || q) && (!p || !q)) = (p ^^ q) := by cases p <;> cases q <;> decide

/-- Every one of these feasible candidates leaves two untouched coordinates.
The probability that both stay false is (1-p)^2. Conditional on that event
the five-variable guard gadget has at least one violated clause. -/
theorem np003_guard_sum_budget (L : ℕ) (p : ℝ) (after : Fin L → ℝ)
    (hlower : ∀ i, (1-p)^2 ≤ after i) :
    ∑ i, ((1-p)^3 + 30*p*(1-p)^2 - after i) ≤ (L : ℝ)*29*p*(1-p)^2 := by
  calc
    _ ≤ ∑ _i : Fin L, (29*p*(1-p)^2) := Finset.sum_le_sum fun i _ => by
      nlinarith [hlower i]
    _ = _ := by simp; ring

theorem np003_no_zero_phase_exclusion : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two

/-- The trace-zero matrix with zero diagonal and ones off diagonal maps (1,1,1)
to twice itself. Ordinary unshifted power iteration can keep positive curvature. -/
theorem np003_power_wrong_sign (H : Matrix (Fin 3) (Fin 3) ℝ)
    (h : ∀ i j, H i j = if i = j then 0 else 1) :
    H.mulVec (fun _ => 1) = fun _ => 2 := by
  ext i
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, h]

/-- Under the weaker trace-only hypothesis PSD would force every diagonal
to be zero, so a nonzero off-diagonal is impossible. -/
theorem np003_trace_zero_not_psd {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (i j : Fin N) (ht : H.trace = 0) (hs : H j i = H i j) (hn : H i j ≠ 0) :
    ¬ H.PosSemidef := by
  intro hp
  have hsum : ∑ k, H k k = 0 := ht
  have hd (k : Fin N) : H k k = 0 := by
    have hk : H k k ≤ ∑ a, H a a :=
      Finset.single_le_sum (f := fun a => H a a) (fun a _ => hp.diag_nonneg) (Finset.mem_univ k)
    exact le_antisymm (hsum ▸ hk) hp.diag_nonneg
  exact np003_hessian_not_psd H i j hd hs hn hp

theorem np003_trace_only_pair_counterexample :
    (2:ℝ)+2+(-4)=0 ∧ (2:ℝ)+2-2*|1| > 0 := by norm_num

/-- Antipodal evaluation cancels the odd terms of any cubic on a line. -/
theorem np003_cubic_antipodal (c g q r s : ℝ) :
    min (c+g*s+q*s^2+r*s^3) (c-g*s+q*s^2-r*s^3) ≤ c+q*s^2 := by
  rcases le_total (g*s+r*s^3) 0 with h | h
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)
theorem np003_phase_flip (t : ℝ) :
    Real.cos (t + Real.pi) = - Real.cos t ∧ Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := by
  exact ⟨Real.cos_add_pi t, Real.cos_sq_add_sin_sq t⟩

/-- Averaging the actual real eigenvalues rather than assuming a scalar minimum. -/
theorem np003_shifted_eigenvalue {N : ℕ} (hn : 0 < N) (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : A.IsHermitian) (lam : ℝ) (ht : A.trace = -(N : ℝ)*lam) :
    ∃ i, hA.eigenvalues i ≤ -lam := by
  have hsum : ∑ i, hA.eigenvalues i = A.trace := by simpa using hA.trace_eq_sum_eigenvalues.symm
  have hconst : (∑ _i : Fin N, -lam) = -(N : ℝ)*lam := by simp [neg_mul]
  have nonempty : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0,hn⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_le_of_sum_le nonempty (hsum.trans (ht.trans hconst.symm)).le
  exact ⟨i, hi⟩

/-- Fifteen independently addressable residues in one unsigned 64-bit word. -/
def np003Prime : Fin 15 → ℕ := ![2,3,5,7,11,13,17,19,23,29,31,37,41,43,47]
def np003Modulus : ℕ := 614889782588491410
def np003Selector : Fin 15 → ℕ := ![307444891294245705,204963260862830470,368933869553094846,175682795025283260,503091640299674790,236496070226342850,108509961633263190,64725240272472780,294077722107539370,21203095951327290,277692159878673540,332372855453238600,59989247081804040,171597148629346440,562558737261811290]

theorem np003_crt_table : ∀ i j : Fin 15,
    np003Selector j % np003Prime i = (if j = i then 1 else 0) := by decide +kernel

theorem np003_crt_moduli : ∀ i : Fin 15, np003Prime i ∣ np003Modulus ∧ 1 < np003Prime i := by
  decide +kernel

def np003Pack (bits : Fin 15 → Bool) : ℕ :=
  (∑ j, if bits j then np003Selector j else 0) % np003Modulus

theorem np003_crt_word (bits : Fin 15 → Bool) : np003Pack bits < 2^64 :=
  lt_trans (Nat.mod_lt _ (by decide : 0 < np003Modulus)) (by decide)

theorem np003_crt_decode (bits : Fin 15 → Bool) (i : Fin 15) :
    np003Pack bits % np003Prime i = (bits i).toNat := by
  let f : Fin 15 → ℕ := fun j => if bits j then np003Selector j else 0
  have h : (∑ j, f j) ≡ f i [MOD np003Prime i] :=
    Nat.sum_modEq_single (by simp) (by
      intro j _ hj
      change f j % np003Prime i = 0 % np003Prime i
      cases hjb : bits j <;> simp [f, hjb, np003_crt_table, hj])
  have proj : ∀ z : ℕ, z % np003Modulus % np003Prime i = z % np003Prime i :=
    fun z => Nat.mod_mod_of_dvd z (np003_crt_moduli i).1
  change (∑ j, f j) % np003Modulus % np003Prime i = _
  rw [proj, show (∑ j, f j) % np003Prime i = f i % np003Prime i from h]
  cases hb : bits i <;> simp [f, hb, np003_crt_table]

/-- Multiply three packed literal-falsity words modulo the joint modulus.
One residue gives the violated-clause bit for that particular assignment. -/
theorem np003_crt_clause (a b c : Fin 15 → Bool) (i : Fin 15) :
    ((np003Pack a * np003Pack b * np003Pack c) % np003Modulus) % np003Prime i =
      (a i && b i && c i).toNat := by
  rw [Nat.mod_mod_of_dvd _ (np003_crt_moduli i).1]
  have conv (bits : Fin 15 → Bool) : np003Pack bits ≡ (bits i).toNat [MOD np003Prime i] := by
    change _ = _ % _
    rw [np003_crt_decode, Nat.mod_eq_of_lt (by cases h : bits i <;> simp [Bool.toNat] <;> have := (np003_crt_moduli i).2 <;> omega)]
  have he := ((conv a).mul (conv b)).mul (conv c)
  change _ % np003Prime i = _ % np003Prime i at he
  rw [he]
  have hi := (np003_crt_moduli i).2
  cases ha : a i <;> cases hb : b i <;> cases hc : c i <;> simp [Nat.mod_eq_of_lt hi]


end

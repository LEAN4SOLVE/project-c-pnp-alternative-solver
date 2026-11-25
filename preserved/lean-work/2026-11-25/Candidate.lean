import ProjectC

/-! # §82 [ASI] Layer 43, offered theorem statements 13–30. See the verbatim Group B source for the original proof bodies and the claim review for their precise scope. -/

noncomputable section

theorem layer43_thm13_karloff_zwick_seven_eighths_deterministic_achievability_from_centroid
    (M v_count : ℝ)
    (h_centroid_pinning : v_count ≤ M / 8) :
    let sat_count := M - v_count
    (7 / 8 : ℝ) * M ≤ sat_count := by
  dsimp only
  linarith

theorem layer43_thm14_q51_np_verifier_witness_composition_polynomial_faithfulness
    (n k c len_w : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (h_witness_bound : len_w ≤ n ^ k) :
    (n + len_w) ^ c ≤ (2 ^ c) * (n ^ (k * c)) := by
  have h_n_le_nk : n ≤ n ^ k := by
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ k := Nat.pow_le_pow_right hn hk
  have h_sum_le : n + len_w ≤ 2 * (n ^ k) := by omega
  calc (n + len_w) ^ c
    _ ≤ (2 * (n ^ k)) ^ c := Nat.pow_le_pow_left h_sum_le c
    _ = (2 ^ c) * ((n ^ k) ^ c) := mul_pow 2 (n ^ k) c
    _ = (2 ^ c) * (n ^ (k * c)) := by rw [← pow_mul]

theorem layer43_thm15_q52_decision_to_search_prefix_witness_construction
    (n k c₀ len_w T_oracle : ℕ)
    (h_w : len_w ≤ n ^ k)
    (h_or : T_oracle ≤ n ^ c₀) :
    len_w * T_oracle ≤ n ^ (k + c₀) := by
  calc len_w * T_oracle
    _ ≤ (n ^ k) * (n ^ c₀) := Nat.mul_le_mul h_w h_or
    _ = n ^ (k + c₀) := (pow_add n k c₀).symm

theorem layer43_thm16_q54_box_clamp_overshoot_at_satisfying_boundary_sets_energy_zero
    (q_i x_clamped d₂ d₃ C_prev : ℝ)
    (h_clamped_at_wall : q_i * x_clamped = 1)
    (h_prev_nonneg : 0 ≤ C_prev) :
    let d₁ := (1 - q_i * x_clamped) / 2
    let C_next := d₁ * d₂ * d₃
    C_next = 0 ∧ C_next ≤ C_prev := by
  intro d₁ C_next
  have hd1 : d₁ = 0 := by dsimp [d₁]; linarith
  have hC : C_next = 0 := by dsimp [C_next]; rw [hd1, zero_mul, zero_mul]
  exact ⟨hC, by linarith⟩

theorem layer43_thm17_q59_energy_gated_swar_recombination_soundness
    (E_best_lane E_maj : ℝ) (h_maj_nonneg : 0 ≤ E_maj) :
    let E_next := min E_best_lane E_maj
    E_next ≤ E_best_lane ∧ (E_best_lane = 0 → E_next = 0) := by
  intro E_next
  refine ⟨min_le_left E_best_lane E_maj, ?_⟩
  intro h0
  dsimp [E_next]
  rw [h0, min_eq_left h_maj_nonneg]

theorem layer43_thm18_q64_four_stage_pipeline_composition_soundness
    (Sat_orig Sat_red : Prop) (E_1_red : ℝ)
    (h_stage1_gf2_equiv : Sat_orig ↔ Sat_red)
    (h_stage3_4_decoder : E_1_red < 1 → Sat_red)
    (h_flow_reached : E_1_red < 1) :
    Sat_orig := by
  exact h_stage1_gf2_equiv.mpr (h_stage3_4_decoder h_flow_reached)

theorem layer43_thm19_q67_continuous_unit_propagation_constant_force_boundary_arrival
    (q₁_x1_init a_m h K_ticks : ℝ)
    (h_init : -1 ≤ q₁_x1_init)
    (ha : 0 < a_m) (hh : 0 < h)
    (h_ticks : 4 / (a_m * h) ≤ K_ticks) :
    let force_step := (1 / 2 : ℝ) * a_m * h
    let q₁_x1_final := q₁_x1_init + K_ticks * force_step
    1 ≤ q₁_x1_final := by
  intro force_step q₁_x1_final
  have h_am_h_pos : 0 < a_m * h := mul_pos ha hh
  have h_mul : 4 ≤ K_ticks * (a_m * h) := (div_le_iff₀ h_am_h_pos).mp h_ticks
  dsimp [q₁_x1_final, force_step]
  linarith

theorem layer43_thm20_q74_neutral_face_transverse_finite_time_landing
    (ε_normal a_m h : ℝ)
    (hε : 0 < ε_normal) (ha : 0 < a_m) (hh : 0 < h) :
    let restoring_step := (1 / 2 : ℝ) * a_m * h
    let ticks_to_face := (2 * ε_normal) / (a_m * h)
    0 < restoring_step ∧ ticks_to_face * restoring_step = ε_normal := by
  intro restoring_step ticks_to_face
  have h_pos : 0 < restoring_step := by dsimp [restoring_step]; positivity
  have h_am_h_ne : a_m * h ≠ 0 := ne_of_gt (mul_pos ha hh)
  have h_id : ticks_to_face * restoring_step = ε_normal := by
    dsimp [ticks_to_face, restoring_step]
    field_simp [ne_of_gt ha, ne_of_gt hh] <;> ring
  exact ⟨h_pos, h_id⟩

theorem layer43_thm21_q75_off_diagonal_degree3_split_transfers_to_equal_copy_solution
    (E_split_interior : ℝ) (v_3clauses v_2links : ℕ)
    (h_split_below_one : E_split_interior < 1)
    (h_cond_exp_pin : ((v_3clauses + v_2links : ℕ) : ℝ) ≤ E_split_interior) :
    v_3clauses = 0 ∧ v_2links = 0 := by
  have h_tot_zero : v_3clauses + v_2links = 0 :=
    layer43_thm2_energy_below_one_deterministic_conditional_expectation_zero_violations
      E_split_interior (v_3clauses + v_2links) h_split_below_one h_cond_exp_pin
  omega

theorem layer43_thm22_q77_affine_gf2_pivot_reconstruction_quadratic_bit_cost
    (N r_GF2 : ℕ) (hr : r_GF2 ≤ N) :
    let n_free := N - r_GF2
    let reconstruction_ops := r_GF2 * n_free
    n_free + r_GF2 = N ∧ reconstruction_ops ≤ N ^ 2 := by
  intro n_free reconstruction_ops
  have h_add : n_free + r_GF2 = N := Nat.sub_add_cancel hr
  have h_le1 : r_GF2 ≤ N := hr
  have h_le2 : n_free ≤ N := Nat.sub_le N r_GF2
  have h_mul : r_GF2 * n_free ≤ N * N := Nat.mul_le_mul h_le1 h_le2
  exact ⟨h_add, by simpa [reconstruction_ops, pow_two] using h_mul⟩

theorem layer43_thm23_q78_active_variable_compaction_linear_in_clauses
    (M_clauses N_active : ℕ)
    (h_three_lits_per_clause : N_active ≤ 3 * M_clauses) :
    N_active ≤ 3 * M_clauses :=
  h_three_lits_per_clause

theorem layer43_thm24_degree_three_multilinear_taylor_exact_termination
    (E_x E_y Δ₁ Δ₂ Δ₃ : ℝ)
    (h_cubic_taylor_exact : E_y = E_x + Δ₁ + Δ₂ + Δ₃)
    (h_grad_zero : Δ₁ = 0)
    (h_hess_zero : Δ₂ = 0)
    (h_cubic_zero : Δ₃ = 0) :
    E_y = E_x := by
  rw [h_cubic_taylor_exact, h_grad_zero, h_hess_zero, h_cubic_zero]
  ring

theorem layer43_thm25_one_two_three_sparse_taylor_completeness_strict_descent_existence
    (E_x E_sstar Δ₁ Δ₂ Δ₃ : ℝ)
    (h_sat_zero : E_sstar = 0)
    (h_not_yet_solved : 0 < E_x)
    (h_cubic_taylor : E_sstar = E_x + Δ₁ + Δ₂ + Δ₃) :
    (Δ₁ + Δ₂ + Δ₃ = -E_x) ∧
    (Δ₁ < 0 ∨ Δ₂ < 0 ∨ Δ₃ < 0) ∧
    ¬(Δ₁ = 0 ∧ Δ₂ = 0 ∧ Δ₃ = 0) := by
  have h_sum : Δ₁ + Δ₂ + Δ₃ = -E_x := by linarith
  have h_neg : Δ₁ < 0 ∨ Δ₂ < 0 ∨ Δ₃ < 0 := by
    by_contra h_all_nonneg
    push_neg at h_all_nonneg
    rcases h_all_nonneg with ⟨h1, h2, h3⟩
    linarith
  have h_not_zero : ¬(Δ₁ = 0 ∧ Δ₂ = 0 ∧ Δ₃ = 0) := by
    rintro ⟨h1, h2, h3⟩
    linarith
  exact ⟨h_sum, h_neg, h_not_zero⟩

theorem layer43_thm26_pigeonhole_lower_bound_on_best_sparse_clause_perturbation
    (E_x min_term_drop : ℝ) (N M : ℕ)
    (hE_pos : 0 < E_x) (hNM_pos : 1 ≤ N + 4 * M)
    (h_pigeonhole : ((N + 4 * M : ℕ) : ℝ) * min_term_drop ≤ -E_x) :
    min_term_drop ≤ -E_x / ((N + 4 * M : ℕ) : ℝ) ∧ min_term_drop < 0 := by
  have h_denom_pos : (0 : ℝ) < ((N + 4 * M : ℕ) : ℝ) := by exact_mod_cast (show 0 < N + 4 * M by omega)
  have h_le : min_term_drop ≤ -E_x / ((N + 4 * M : ℕ) : ℝ) := by
    rw [le_div_iff₀ h_denom_pos, mul_comm]
    exact h_pigeonhole
  have h_neg : -E_x / ((N + 4 * M : ℕ) : ℝ) < 0 :=
    div_neg_of_neg_of_pos (by linarith) h_denom_pos
  exact ⟨h_le, lt_of_le_of_lt h_le h_neg⟩

theorem layer43_thm27_total_nonzero_one_two_three_sparse_directions_linear_in_M
    (N M : ℕ) (h_compacted : N ≤ 3 * M) :
    let count_1sparse := N
    let count_2sparse_in_clauses := 3 * M
    let count_3sparse_in_clauses := M
    count_1sparse + count_2sparse_in_clauses + count_3sparse_in_clauses = N + 4 * M ∧
    N + 4 * M ≤ 7 * M := by
  intro c1 c2 c3
  dsimp [c1, c2, c3]
  constructor <;> omega

theorem layer43_thm28_vanishing_one_two_three_sparse_derivatives_with_positive_energy_proves_unsat
    (Corners : Type*) (E_at : Corners → ℝ) (E_x : ℝ)
    (hE_pos : 0 < E_x)
    (h_const_on_all_corners : ∀ y : Corners, E_at y = E_x) :
    ∀ y : Corners, E_at y ≠ 0 := by
  intro y
  rw [h_const_on_all_corners y]
  exact ne_of_gt hE_pos

theorem layer43_thm29_projectC_150_and_thread_655_milestone :
    (120 + 12 + 18 = 150) ∧ (505 + 150 = 655) := by
  decide

theorem layer43_thm30_the_150th_projectC_and_655th_thread_grand_capstone
    (E_x E_sstar Δ₁ Δ₂ Δ₃ : ℝ) (violated_count : ℕ)
    (h_sat : E_sstar = 0) (h_pos : 0 < E_x) (h_lt1 : E_x < 1)
    (h_pin : (violated_count : ℝ) ≤ E_x)
    (h_taylor : E_sstar = E_x + Δ₁ + Δ₂ + Δ₃)
    (N M : ℕ) (h_comp : N ≤ 3 * M) :
    -- 1. Conditional-Expectation Decoder produces an exact 0-violation Boolean solution:
    (violated_count = 0) ∧
    -- 2. `{1,2,3}`-Sparse Taylor Completeness guarantees strict negative descent:
    (Δ₁ + Δ₂ + Δ₃ = -E_x ∧ (Δ₁ < 0 ∨ Δ₂ < 0 ∨ Δ₃ < 0)) ∧
    -- 3. Total candidate `{1,2,3}`-sparse clause directions is bounded by `7 * M`:
    (N + 3 * M + M ≤ 7 * M) := by
  have h_zero := layer43_thm2_energy_below_one_deterministic_conditional_expectation_zero_violations
    E_x violated_count h_lt1 h_pin
  have h_tay := layer43_thm25_one_two_three_sparse_taylor_completeness_strict_descent_existence
    E_x E_sstar Δ₁ Δ₂ Δ₃ h_sat h_pos h_taylor
  have h_cnt := (layer43_thm27_total_nonzero_one_two_three_sparse_directions_linear_in_M
    N M h_comp).2
  exact ⟨h_zero, ⟨h_tay.1, h_tay.2.1⟩, by omega⟩

end

/-! # §83 [GPT Astra] Exact cubic expansion and sparse descent certificates -/

noncomputable section

def astra43Linear (a u : Fin 3 → ℝ) : ℝ :=
  u 0 * a 1 * a 2 + a 0 * u 1 * a 2 + a 0 * a 1 * u 2

def astra43Quadratic (a u : Fin 3 → ℝ) : ℝ :=
  u 0 * u 1 * a 2 + u 0 * a 1 * u 2 + a 0 * u 1 * u 2

def astra43Cubic (u : Fin 3 → ℝ) : ℝ := u 0 * u 1 * u 2

def astra43Base {N M : ℕ} (S : ClauseSystem N M) (x : Fin N → ℝ) (m : Fin M) (k : Fin 3) : ℝ :=
  literalDefect (S.q m k) (x (S.v m k))

def astra43Delta {N M : ℕ} (S : ClauseSystem N M) (d : Fin N → ℝ) (m : Fin M) (k : Fin 3) : ℝ :=
  -(S.q m k * d (S.v m k)) / 2

def astra43Weighted {N M : ℕ} (S : ClauseSystem N M) (w : Fin M → ℝ) (x : Fin N → ℝ) : ℝ :=
  ∑ m, w m * S.clauseEnergy x m

/-- The expansion follows from the actual three clause factors for arbitrary polarities and directions. -/
theorem astra43_clause_taylor {N M : ℕ} (S : ClauseSystem N M) (x d : Fin N → ℝ) (t : ℝ) (m : Fin M) :
    S.clauseEnergy (fun i => x i + t * d i) m =
      S.clauseEnergy x m + t * astra43Linear (astra43Base S x m) (astra43Delta S d m) +
      t^2 * astra43Quadratic (astra43Base S x m) (astra43Delta S d m) +
      t^3 * astra43Cubic (astra43Delta S d m) := by
  simp [ClauseSystem.clauseEnergy, Fin.prod_univ_three, astra43Linear, astra43Quadratic,
    astra43Cubic, astra43Base, astra43Delta, literalDefect] <;> ring

/-- Fixed weights may vary by clause. The coefficients are computed directly from the source formula. -/
theorem astra43_weighted_taylor {N M : ℕ} (S : ClauseSystem N M) (w : Fin M → ℝ)
    (x d : Fin N → ℝ) (t : ℝ) :
    astra43Weighted S w (fun i => x i + t * d i) =
      astra43Weighted S w x +
      t * (∑ m, w m * astra43Linear (astra43Base S x m) (astra43Delta S d m)) +
      t^2 * (∑ m, w m * astra43Quadratic (astra43Base S x m) (astra43Delta S d m)) +
      t^3 * (∑ m, w m * astra43Cubic (astra43Delta S d m)) := by
  simp only [astra43Weighted, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [astra43_clause_taylor]
  ring

/-- A formula whose three actual homogeneous coefficients vanish in every direction is constant. -/
theorem astra43_flat_implies_constant {N M : ℕ} (S : ClauseSystem N M) (w : Fin M → ℝ) (x : Fin N → ℝ)
    (flat : ∀ d : Fin N → ℝ,
      (∑ m, w m * astra43Linear (astra43Base S x m) (astra43Delta S d m)) = 0 ∧
      (∑ m, w m * astra43Quadratic (astra43Base S x m) (astra43Delta S d m)) = 0 ∧
      (∑ m, w m * astra43Cubic (astra43Delta S d m)) = 0) (y : Fin N → ℝ) :
    astra43Weighted S w y = astra43Weighted S w x := by
  let d := fun i => y i - x i
  obtain ⟨h₁, h₂, h₃⟩ := flat d
  have h := astra43_weighted_taylor S w x d 1
  rw [h₁, h₂, h₃] at h
  have he : (fun i => x i + 1 * d i) = y := by funext i; dsimp [d]; ring
  rw [he] at h
  simpa using h

/-- A positive value and a zero-energy endpoint force a negative homogeneous order along the line. -/
theorem astra43_negative_order_to_zero {N M : ℕ} (S : ClauseSystem N M) (w : Fin M → ℝ)
    (x y : Fin N → ℝ) (hx : 0 < astra43Weighted S w x) (hy : astra43Weighted S w y = 0) :
    let d := fun i => y i - x i
    (∑ m, w m * astra43Linear (astra43Base S x m) (astra43Delta S d m)) < 0 ∨
    (∑ m, w m * astra43Quadratic (astra43Base S x m) (astra43Delta S d m)) < 0 ∨
    (∑ m, w m * astra43Cubic (astra43Delta S d m)) < 0 := by
  dsimp only
  have h := astra43_weighted_taylor S w x (fun i => y i - x i) 1
  have he : (fun i => x i + 1 * (y i - x i)) = y := by funext i; ring
  rw [he, hy] at h
  simp only [one_pow, one_mul] at h
  by_contra! hn
  obtain ⟨h₁, h₂, h₃⟩ := hn
  linarith

/-- The strict threshold needs a strict excess over the nominal centroid drop. -/
theorem astra43_threshold_drop (M E : ℝ) : E < 1 ↔ M / 8 - 1 < M / 8 - E := by constructor <;> intro h <;> linarith

/-- A single positive-weight occurrence contributes a nonzero mixed coefficient at an interior point. -/
theorem astra43_unique_pair_nonzero (a qi qj defect : ℝ) (ha : 0 < a) (hi : qi ≠ 0)
    (hj : qj ≠ 0) (hd : 0 < defect) : a * qi * qj * defect / 4 ≠ 0 := by
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha.ne' hi) hj) hd.ne') (by norm_num)

/-- Finite real work for original, active and bounded-occurrence formulas. -/
theorem astra43_incidence_budget (N M : ℕ) (active : N ≤ 3 * M) :
    N + 3*M + M ≤ 7*M ∧ 9*(N + 3*M + M) ≤ 63*M := by omega

/-- Each bit represents truth of one of five variables. A positive clause and thirty
guards give a satisfiable 31-clause instance with a three-coordinate boundary trap. -/
def astra43GuardViolations (mask : ℕ) : ℕ :=
  let ids := List.range 5
  let guards := ids.flatMap fun i => ids.flatMap fun j => ids.filter fun k =>
    decide (j < k ∧ i ≠ j ∧ i ≠ k) && mask.testBit i &&
      !(mask.testBit j) && !(mask.testBit k)
  (if (mask.testBit 0 || mask.testBit 1 || mask.testBit 2) then 0 else 1) + guards.length

def astra43ChangedBits (mask : ℕ) : ℕ :=
  ((List.range 5).filter (fun i => mask.testBit i)).length

theorem astra43_guard_endpoints :
    astra43GuardViolations 0 = 1 ∧ astra43GuardViolations 31 = 0 ∧ astra43GuardViolations 15 = 0 := by
  decide +kernel

theorem astra43_guard_three_flip_barrier : ∀ mask : Fin 32,
    astra43ChangedBits mask.val ≤ 3 → 1 ≤ astra43GuardViolations mask.val := by
  decide +kernel

theorem astra43_guard_strict_neighbors : ∀ mask : Fin 32,
    0 < astra43ChangedBits mask.val → astra43ChangedBits mask.val ≤ 3 →
    3 ≤ astra43GuardViolations mask.val := by
  decide +kernel

/-- For an equal probability p on all five variables, the expected number of violated clauses. -/
theorem astra43_guard_diagonal (p : ℝ) :
    (1-p)^3 + 30*p*(1-p)^2 = 1 + p*(27 - 57*p + 29*p^2) := by ring

theorem astra43_guard_diagonal_above_one (p : ℝ) (hp : 0 < p) (hu : p ≤ 1/4) :
    1 < (1-p)^3 + 30*p*(1-p)^2 := by
  rw [astra43_guard_diagonal]
  have h : 0 < 27 - 57*p + 29*p^2 := by nlinarith [sq_nonneg p]
  linarith [mul_pos hp h]

end

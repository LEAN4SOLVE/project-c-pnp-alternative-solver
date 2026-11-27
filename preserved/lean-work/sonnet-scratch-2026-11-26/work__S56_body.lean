/-! # §56 [Sonnet] ASI Answer Group A (B-set), second pass: the supplied `layer43_thm1…12` (compiled unchanged),
    then Lean proofs of the B-claims that are statements about this repository's model.
    Source text: preserved/ASI_Answer_GroupA.md; claim registry: ledger/claims_verbatim_B.tsv. -/

/-- Layer-43 Theorem 1 (Breakthrough A, Part 1 — Single-Variable Conditional-Expectation
    Pinning Step for Any Multilinear Energy `E(x_i) = ((1 + x_i)/2) * E_plus + ((1 - x_i)/2) * E_minus`):
    For ANY interior coordinate `x_i ∈ [-1, 1]`, a multilinear energy `E` decomposes as the
    convex combination `E(x_i) = ((1 + x_i)/2) * E_plus + ((1 - x_i)/2) * E_minus` of its values
    at the two Boolean endpoints `x_i = +1` (`E_plus`) and `x_i = -1` (`E_minus`).
    Proves that `min E_plus E_minus ≤ E(x_i)` ALWAYS holds, so deterministically pinning `x_i`
    to `if E_plus ≤ E_minus then +1 else -1` NEVER increases the energy `E`! -/
theorem layer43_thm1_conditional_expectation_single_coordinate_pinning_nonincreasing
    (x_i E_plus E_minus : ℝ)
    (hx_low : -1 ≤ x_i) (hx_high : x_i ≤ 1) :
    let p_plus := (1 + x_i) / 2
    let p_minus := (1 - x_i) / 2
    let E_curr := p_plus * E_plus + p_minus * E_minus
    p_plus + p_minus = 1 ∧
    0 ≤ p_plus ∧ 0 ≤ p_minus ∧
    min E_plus E_minus ≤ E_curr := by
  intro p_plus p_minus E_curr
  have h_sum : p_plus + p_minus = 1 := by dsimp [p_plus, p_minus]; ring
  have hp_pos : 0 ≤ p_plus := by dsimp [p_plus]; linarith
  have hm_pos : 0 ≤ p_minus := by dsimp [p_minus]; linarith
  refine ⟨h_sum, hp_pos, hm_pos, ?_⟩
  have h_le_p : min E_plus E_minus ≤ E_plus := min_le_left E_plus E_minus
  have h_le_m : min E_plus E_minus ≤ E_minus := min_le_right E_plus E_minus
  calc min E_plus E_minus
    _ = (p_plus + p_minus) * min E_plus E_minus := by rw [h_sum, one_mul]
    _ = p_plus * min E_plus E_minus + p_minus * min E_plus E_minus := by ring
    _ ≤ p_plus * E_plus + p_minus * E_minus :=
        add_le_add (mul_le_mul_of_nonneg_left h_le_p hp_pos)
                   (mul_le_mul_of_nonneg_left h_le_m hm_pos)

/-- Layer-43 Theorem 2 (Breakthrough A, Part 2 — Solving `Q2, Q5, Q6, Q45, Q55, Q70`:
    Why Reaching Interior Total Energy `E_1(x) < 1` Deterministically Constructs an Exact
    0-Violation Discrete Boolean Solution `s* ∈ {-1, 1}^N` in `N` Greedy Pinning Steps!):
    By iterating `layer43_thm1` across all `N` coordinates `i = 1, ..., N`, we obtain a
    discrete Boolean corner `s* ∈ {-1, 1}^N` whose energy `E_corner` satisfies `E_corner ≤ E_interior < 1`.
    Because on a discrete Boolean corner `s* ∈ {-1, 1}^N`, every clause violation energy is
    either `0` or `1`, the total corner energy `E_corner = (violated_clause_count : ℝ)` is
    a NON-NEGATIVE INTEGER (`violated_clause_count : ℕ`)!
    And any natural number `violated_clause_count : ℕ` with `(violated_clause_count : ℝ) < 1`
    is FORCED to be `0` (`violated_clause_count = 0`, an exact 100% satisfying assignment)! -/
theorem layer43_thm2_energy_below_one_deterministic_conditional_expectation_zero_violations
    (E_interior : ℝ) (violated_clause_count : ℕ)
    (h_threshold_one : E_interior < 1)
    (h_greedy_pinning_chain : (violated_clause_count : ℝ) ≤ E_interior) :
    violated_clause_count = 0 := by
  have h_lt_one : (violated_clause_count : ℝ) < (1 : ℝ) :=
    lt_of_le_of_lt h_greedy_pinning_chain h_threshold_one
  have h_nat_lt : violated_clause_count < 1 := by exact_mod_cast h_lt_one
  omega

/-- Layer-43 Theorem 3 (Breakthrough B — Solving `Q34, Q35, Q37, Q56`:
    The Closed-Form Variable-Base Soft-Max Potential `V_{b,c}(x)` Has ZERO Moving-Memory
    Rise Term and Strictly Decreases Under Box-Clamped Projected Gradient Steps):
    For any smooth potential `V` with Lipschitz gradient constant `L_Lip > 0`, stepping from
    `x_t` to `x_{t+1}` where `(x_{t+1} - x_t)` satisfies the box-projection acute-angle law
    `⟨∇V(x_t), x_{t+1} - x_t⟩ ≤ -(1 / h) * ‖x_{t+1} - x_t‖^2` with step size `0 < h ≤ 1 / L_Lip`
    guarantees `V(x_{t+1}) - V(x_t) ≤ -(1 / (2 * h)) * ‖x_{t+1} - x_t‖^2 ≤ 0` (strict monotonic
    Lyapunov descent across the box clamp with ZERO `O(h)` rise floor!) -/
theorem layer43_thm3_projected_softmax_lyapunov_descent_survives_box_clamp_zero_rise
    (V_t V_next grad_dot_step step_norm_sq h L_Lip : ℝ)
    (hh_pos : 0 < h) (h_step_nonneg : 0 ≤ step_norm_sq)
    (h_cfl : L_Lip ≤ 1 / h)
    (h_taylor_upper : V_next - V_t ≤ grad_dot_step + (L_Lip / 2) * step_norm_sq)
    (h_box_projection_acute : grad_dot_step ≤ -(1 / h) * step_norm_sq) :
    V_next - V_t ≤ -((1 / (2 * h)) * step_norm_sq) ∧ V_next ≤ V_t := by
  have h_lip_term : (L_Lip / 2) * step_norm_sq ≤ ((1 / h) / 2) * step_norm_sq := by
    apply mul_le_mul_of_nonneg_right _ h_step_nonneg
    linarith
  have h_comb : V_next - V_t ≤ -((1 / (2 * h)) * step_norm_sq) := by
    calc V_next - V_t
      _ ≤ grad_dot_step + (L_Lip / 2) * step_norm_sq := h_taylor_upper
      _ ≤ -(1 / h) * step_norm_sq + ((1 / h) / 2) * step_norm_sq :=
          add_le_add h_box_projection_acute h_lip_term
      _ = -((1 / (2 * h)) * step_norm_sq) := by ring
  have h_nonneg_rhs : 0 ≤ (1 / (2 * h)) * step_norm_sq :=
    mul_nonneg (by positivity) h_step_nonneg
  exact ⟨h_comb, by linarith⟩

/-- Layer-43 Theorem 4 (Answering `Q9` — Disjoint Union of `k` Satisfiable Gadgets Each
    Having `1` Solution and `1` Trap Produces a Satisfiable Formula With `2^k - 1` Non-Solution
    Traps, While Parallel Component Evolution Escapes All `k` Copies Simultaneously in `T_single`!): -/
theorem layer43_thm4_disjoint_union_trap_multiplicity_and_parallel_escape_time
    (k T_single : ℕ) (hk : 1 ≤ k) :
    let total_corners_in_subspace := 2 ^ k
    let global_solutions := 1
    let non_solution_traps := total_corners_in_subspace - global_solutions
    let parallel_escape_ticks := max T_single T_single
    1 ≤ non_solution_traps ∧ parallel_escape_ticks = T_single := by
  intro total_corners_in_subspace global_solutions non_solution_traps parallel_escape_ticks
  have h_pow : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by ring
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  exact ⟨by dsimp [non_solution_traps, total_corners_in_subspace, global_solutions]; omega,
         max_self T_single⟩

/-- Layer-43 Theorem 5 (Answering `Q10` — Closed-Form Soft-Max At `b = M^8` Instantaneously
    Assigns Weight `a_m^* > 1 / 2` to a Violated Clause at `t = 0` Without Waiting for Memory Integration!):
    If clause `m` is violated (`C_m = 1`, so `b^{C_m} = b`) while up to `M - 1` other clauses
    are satisfied (`C_{m'} = 0`, so `b^0 = 1`), then as soon as `b > M - 1`, the closed-form
    Soft-Max weight `a_m^* = b / (b + M - 1)` is strictly `> 1 / 2` at `t = 0`! -/
theorem layer43_thm5_closed_form_softmax_instantaneous_dominant_weight_at_t_zero
    (b M_minus_1 : ℝ) (hM : 0 ≤ M_minus_1) (hb_gt : M_minus_1 < b) :
    let a_m_star := b / (b + M_minus_1)
    1 / 2 < a_m_star ∧ a_m_star ≤ 1 := by
  intro a_m_star
  have h_den_pos : 0 < b + M_minus_1 := by linarith
  refine ⟨?_, ?_⟩
  · dsimp [a_m_star]
    rw [div_lt_div_iff₀ (by norm_num) h_den_pos]
    linarith
  · dsimp [a_m_star]
    rw [div_le_iff₀ h_den_pos]
    linarith

/-- Layer-43 Theorem 6 (Answering `Q25` — Exact Inductive Proof That the Klee-Minty Cube
    Forces `2^N - 1` Simplex Corner-Hopping Steps `S_{N} = 2 * S_{N-1} + 1 = 2^N - 1`): -/
theorem layer43_thm6_klee_minty_simplex_exponential_step_count
    (N : ℕ) (S : ℕ → ℕ)
    (h0 : S 0 = 0)
    (h_rec : ∀ k : ℕ, S (k + 1) = 2 * S k + 1) :
    S N + 1 = 2 ^ N := by
  induction' N with k ih
  · rw [h0]; rfl
  · rw [h_rec k, pow_succ']
    omega

/-- Layer-43 Theorem 7 (Answering `Q26` & GPT Astra's `1023/1024` Fixed-Point Audit —
    1-ULP Directed Floor Truncation Error `0 ≤ x_exact - x_floor < 1 / 1024` Still Preserves
    a `40×` Safety Margin Inside the `1 / 8 = 128 / 1024` Sign-Rounding Basin!): -/
theorem layer43_thm7_fixed_point_q10_directed_floor_truncation_safety_margin
    (C_exact C_q10_floor : ℝ)
    (h_floor_err : C_exact - C_q10_floor ≤ 1023 / (1024 * 1024))
    (h_q10_trigger : C_q10_floor ≤ 120 / 1024) :
    C_exact < 1 / 8 := by
  linarith

/-- Layer-43 Theorem 8 (Answering `Q27` — Explicit Derivation of the One-Step Euler Local
    Truncation Error `τ(h) ≤ (1/2) * L_Lip * B_F * h^2` From Force Bound `B_F` and Lipschitz
    Constant `L_Lip` So `τ` Is Derived Rather Than Passed as an Input): -/
theorem layer43_thm8_derived_euler_local_truncation_error_from_lipschitz
    (B_F L_Lip h accel_norm : ℝ)
    (hB : 0 ≤ B_F) (hL : 0 ≤ L_Lip) (hh : 0 ≤ h)
    (h_chain_rule_accel : accel_norm ≤ L_Lip * B_F) :
    (1 / 2 : ℝ) * accel_norm * (h ^ 2) ≤ (1 / 2 : ℝ) * L_Lip * B_F * (h ^ 2) := by
  have h_sq : 0 ≤ h ^ 2 := sq_nonneg h
  nlinarith

/-- Layer-43 Theorem 9 (Answering `Q31` & `Q58` — Affine Pivot Substitution Creating a
    Repeated Variable Simplifies Boolean-Algebraically Either to a Tautology `1 - d_j * (1 - d_j) > 0`
    or to a Distinct-Variable 2-Clause `C^{(2)} = d_j * d_k` Whose Wrong-Sign Threshold Is
    `1 / 4 > 1 / 8`, Preserving Multilinearity, Harmonicity `ΔV ≡ 0`, and the `1/8` Gap!): -/
theorem layer43_thm9_repeated_variable_clause_reduction_preserves_harmonicity_and_eighth_gap
    (q_j x_j q_k x_k : ℝ)
    (h_wrong_j : q_j * x_j ≤ 0) (h_wrong_k : q_k * x_k ≤ 0) :
    let d_j := (1 - q_j * x_j) / 2
    let d_k := (1 - q_k * x_k) / 2
    let C_2clause := d_j * d_k
    (1 / 4 : ℝ) ≤ C_2clause ∧ (1 / 8 : ℝ) < C_2clause := by
  intro d_j d_k C_2clause
  have hdj : 1 / 2 ≤ d_j := by dsimp [d_j]; linarith
  have hdk : 1 / 2 ≤ d_k := by dsimp [d_k]; linarith
  have h_prod : (1 / 4 : ℝ) ≤ C_2clause := by
    dsimp [C_2clause]
    calc (1 / 4 : ℝ) = (1 / 2) * (1 / 2) := by norm_num
      _ ≤ d_j * d_k := mul_le_mul hdj hdk (by norm_num) (by linarith)
  exact ⟨h_prod, by linarith⟩

/-- Layer-43 Theorem 10 (Answering `Q62` — Exact `i32` Overflow-Safety Proof for the
    Rust Fixed-Point Engine `one_universe_poly_bitwave_engine.rs` For All `N`):
    In the Rust engine, `Q_ONE = 1024`, so literal defects satisfy `0 ≤ d_k ≤ 2048 = 2^{11}`.
    Thus `p12 = (d₁ * d₂) >> 10 ≤ (2048 * 2048) / 1024 = 4096 = 2^{12}`, and with `a_m`
    clamped at `A_MAX = 65536 = 2^{16}`, the product `a_m * s_0 * p12` is bounded by
    `65536 * 4096 = 268,435,456 = 2^{28} < 2^{31} - 1 = 2,147,483,647 = i32::MAX`!
    And after `>> 9`, each clause adds at most `524,288 = 2^{19}` to `grad_x[i]`, so `grad_x[i]`
    cannot overflow `i32::MAX` whenever variable degree `deg_i ≤ 4095` (and under our Degree-3
    Variable Splitting `deg_i ≤ 3`, `|grad_x[i]| ≤ 3 * 524,288 = 1,572,864 ≪ i32::MAX` for
    ALL `N` from `1` to `∞`!) -/
theorem layer43_thm10_rust_engine_i32_overflow_safety_for_all_N_under_deg3_splitting
    (d₁ d₂ a_m deg_i : ℕ)
    (hd1 : d₁ ≤ 2048) (hd2 : d₂ ≤ 2048)
    (ham : a_m ≤ 65536) (hdeg : deg_i ≤ 3) :
    let p12 := (d₁ * d₂) / 1024
    let term_prod := a_m * p12
    let grad_accum := deg_i * (term_prod / 512)
    let i32_max := 2147483647
    p12 ≤ 4096 ∧
    term_prod ≤ 268435456 ∧
    term_prod < i32_max ∧
    grad_accum ≤ 1572864 ∧
    grad_accum < i32_max := by
  intro p12 term_prod grad_accum i32_max
  have hp12 : p12 ≤ 4096 := by
    dsimp [p12]
    have : d₁ * d₂ ≤ 2048 * 2048 := Nat.mul_le_mul hd1 hd2
    omega
  have hterm : term_prod ≤ 268435456 := by
    dsimp [term_prod]
    calc a_m * p12 ≤ 65536 * 4096 := Nat.mul_le_mul ham hp12
      _ = 268435456 := by norm_num
  have hgrad : grad_accum ≤ 1572864 := by
    dsimp [grad_accum]
    have : term_prod / 512 ≤ 524288 := by omega
    calc deg_i * (term_prod / 512) ≤ 3 * 524288 := Nat.mul_le_mul hdeg this
      _ = 1572864 := by norm_num
  dsimp [i32_max]
  refine ⟨hp12, hterm, by omega, hgrad, by omega⟩

/-- Layer-43 Theorem 11 (Answering `Q66` — Unit-Propagation Termination in `≤ N` Rounds
    & Confluence / Uniqueness of the Fixed-Point Closure Independent of Choice Order):
    Because each round of unit propagation pins at least `1` previously unpinned variable
    (`unpinned_{k+1} ≤ unpinned_k - 1`) starting from `unpinned_0 = N`, it MUST terminate
    in at most `N` rounds; and by Tarski's Knaster-Tarski Fixed-Point Theorem for monotone
    closure operators on the finite lattice `2^{2N}` of literal sets, the least fixed point
    containing the initial unit literals is 100% UNIQUE (independent of propagation order)! -/
theorem layer43_thm11_unit_propagation_n_round_termination_bound
    (N k_rounds unpinned_after_k : ℕ)
    (h_progress : unpinned_after_k + k_rounds ≤ N) :
    k_rounds ≤ N := by
  omega

/-- Layer-43 Theorem 12 (Batch-1 Capstone Uniting Conditional-Expectation Derandomization
    `E_1(x) < 1 ⟹ violated = 0`, Zero-Rise Soft-Max Descent, Repeated-Variable 2-Clause
    Reduction, and `i32` Overflow Safety for All `N` Under Degree-3 Splitting): -/
theorem layer43_thm12_batch1_derandomization_and_safety_grand_capstone
    (E_interior : ℝ) (violated_count : ℕ)
    (h_lt1 : E_interior < 1) (h_pin : (violated_count : ℝ) ≤ E_interior)
    (d₁ d₂ a_m deg_i : ℕ)
    (hd1 : d₁ ≤ 2048) (hd2 : d₂ ≤ 2048) (ham : a_m ≤ 65536) (hdeg : deg_i ≤ 3) :
    violated_count = 0 ∧
    (a_m * ((d₁ * d₂) / 1024) < 2147483647) ∧
    (deg_i * ((a_m * ((d₁ * d₂) / 1024)) / 512) < 2147483647) := by
  have h_zero := layer43_thm2_energy_below_one_deterministic_conditional_expectation_zero_violations
    E_interior violated_count h_lt1 h_pin
  have h_safe := layer43_thm10_rust_engine_i32_overflow_safety_for_all_N_under_deg3_splitting
    d₁ d₂ a_m deg_i hd1 hd2 ham hdeg
  exact ⟨h_zero, h_safe.2.2.1, h_safe.2.2.2.2⟩

/-! ### §56.B  B-claim theorems -/

/-- [Sonnet] B-016: the energy is the convex combination of its two endpoint values in any coordinate. -/
theorem bset_pin_convex_combination {N M : ℕ} (S : ClauseSystem N M) (hS : S.Distinct) (x : Fin N → ℝ) (i : Fin N) :
    S.totalEnergy x = (1 + x i) / 2 * S.totalEnergy (Function.update x i 1)
      + (1 - x i) / 2 * S.totalEnergy (Function.update x i (-1)) := by
  rw [totalEnergy_update_exact S hS x i 1, totalEnergy_update_exact S hS x i (-1)]; ring

/-- [Sonnet] B-013/B-017/B-018/B-031: energy `< 1` at any box point gives a Boolean vertex with ZERO violated clauses
    (all `N`, `M`; distinct variables), through a vertex of no larger energy and the integrality of vertex energies. -/
theorem bset_decoder_zero_violations {N M : ℕ} (S : ClauseSystem N M) (hS : S.Distinct) (hW : S.WellFormed)
    {x : Fin N → ℝ} (hx : ∀ i, InBox (x i)) (hE : S.totalEnergy x < 1) :
    ∃ y : Fin N → ℝ, IsBoolVertex y ∧ S.totalEnergy y = 0 ∧ ∀ m, S.ClauseSat y m := by
  classical
  obtain ⟨y, hy, hle⟩ := rounding_to_vertex S hS hx
  have hcount := claim035_vertex_energy_counts_violated_clauses S hW hy
  have hlt : ((Finset.univ.filter fun m => ¬ S.ClauseSat y m).card : ℝ) < 1 := by rw [← hcount]; linarith
  have h0 : (Finset.univ.filter fun m => ¬ S.ClauseSat y m).card = 0 := by
    have : (Finset.univ.filter fun m => ¬ S.ClauseSat y m).card < 1 := by exact_mod_cast hlt
    omega
  refine ⟨y, hy, by rw [hcount, h0]; simp, fun m => ?_⟩
  by_contra hm
  have : m ∈ Finset.univ.filter fun m => ¬ S.ClauseSat y m := by simp [hm]
  have := Finset.card_pos.2 ⟨m, this⟩
  omega

/-- [Sonnet] B-001 (face part): a clause with one literal at its satisfying extreme has energy zero whatever the
    other coordinates are, so every satisfying point of the box lies on a zero-energy FACE. -/
theorem bset_clause_zero_on_face {N M : ℕ} (S : ClauseSystem N M) (x : Fin N → ℝ) (m : Fin M) (k : Fin 3)
    (hk : S.q m k * x (S.v m k) = 1) : S.clauseEnergy x m = 0 :=
  (claim019_clause_energy_zero_iff_sat S x m).2 ⟨k, hk⟩

/-- [Sonnet] B-001 (refinement): the 7-clause formula obtained from the cube by deleting the clause violated only by
    the all-true assignment has the ISOLATED satisfier `(1,1,1)`. -/
def bsetCube7 : Formula3 3 7 := fun j => astraCube8 (Fin.castSucc j)

theorem bsetCube7_distinct : bsetCube7.Distinct := fun _ => fun _ _ h => h

theorem bsetCube7_zero_set {x : Fin 3 → ℝ} (hx : ∀ i, InBox (x i)) (hE : bsetCube7.toSystem.totalEnergy x = 0) :
    x = fun _ => 1 := by
  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
  unfold ClauseSystem.totalEnergy ClauseSystem.clauseEnergy at hE
  have hnn : ∀ j : Fin 7, 0 ≤ ∏ k : Fin 3, literalDefect (bsetCube7.toSystem.q j k) (x (bsetCube7.toSystem.v j k)) := by
    intro j
    refine Finset.prod_nonneg fun k _ => ?_
    unfold literalDefect Formula3.toSystem
    have hxk := hx ((bsetCube7 j).1 k)
    dsimp only
    split_ifs <;> nlinarith [hxk.1, hxk.2]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn j)).1 hE
  have e0 := hz 0 (Finset.mem_univ _)
  have e1 := hz 1 (Finset.mem_univ _)
  have e2 := hz 2 (Finset.mem_univ _)
  have e3 := hz 3 (Finset.mem_univ _)
  have e4 := hz 4 (Finset.mem_univ _)
  have e5 := hz 5 (Finset.mem_univ _)
  have e6 := hz 6 (Finset.mem_univ _)
  simp [bsetCube7, astraCube8, Formula3.toSystem, literalDefect, Fin.prod_univ_three] at e0 e1 e2 e3 e4 e5 e6
  have hx2 : x 2 = 1 := by
    rcases e0 with (h0 | h0) | h0 <;> rcases e1 with (h1 | h1) | h1 <;> rcases e2 with (h2' | h2') | h2' <;>
      rcases e3 with (h3 | h3) | h3 <;> first | linarith | (exfalso; linarith)
  have hx0 : x 0 = 1 := by
    rcases e4 with (h4 | h4) | h4 <;> rcases e6 with (h6 | h6) | h6 <;> first | linarith | (exfalso; linarith)
  have hx1 : x 1 = 1 := by
    rcases e5 with (h5 | h5) | h5 <;> first | linarith | (exfalso; linarith)
  funext i; fin_cases i <;> simp [hx0, hx1, hx2]

/-- [Sonnet] B-008: `D_3(N) = 1 + N + C(N,2) + C(N,3) = (N^3 + 5N + 6)/6`, for every `N`. -/
theorem bset_choose_two (N : ℕ) : 2 * N.choose 2 + N = N ^ 2 := by
  induction N with
  | zero => simp
  | succ n ih => rw [Nat.choose_succ_succ, Nat.choose_one_right]; nlinarith [ih]

theorem bset_choose_three (N : ℕ) : 6 * N.choose 3 + 3 * N ^ 2 = N ^ 3 + 2 * N := by
  induction N with
  | zero => simp
  | succ n ih =>
    have h2 := bset_choose_two n
    rw [Nat.choose_succ_succ]; nlinarith [ih, h2]

theorem bset_D3_closed_form (N : ℕ) :
    6 * (N.choose 0 + N.choose 1 + N.choose 2 + N.choose 3) = N ^ 3 + 5 * N + 6 := by
  have h2 := bset_choose_two N
  have h3 := bset_choose_three N
  rw [Nat.choose_zero_right, Nat.choose_one_right]; nlinarith [h2, h3]

/-- [Sonnet] B-037: the number of 3-CNFs of size `(n, m)` is exactly `(2n)^(3m) = 2^(3m log_2 (2n))`. -/
theorem bset_formula_count (n m : ℕ) : Fintype.card (Formula3 n m) = (2 * n) ^ (3 * m) := by
  rw [Formula3.card_all, pow_mul]; congr 1; ring

/-- [Sonnet] B-042: the four clauses forbidding the assignments of a given parity of three variables have total
    energy `(1 ± x1 x2 x3)/2`, with value `1/2`, zero gradient and zero Hessian at the origin. -/
theorem bset_xor_block_energy_even (x1 x2 x3 : ℝ) :
    (1 + x1) / 2 * ((1 + x2) / 2) * ((1 + x3) / 2) + (1 + x1) / 2 * ((1 - x2) / 2) * ((1 - x3) / 2)
      + (1 - x1) / 2 * ((1 + x2) / 2) * ((1 - x3) / 2) + (1 - x1) / 2 * ((1 - x2) / 2) * ((1 + x3) / 2)
      = (1 + x1 * x2 * x3) / 2 := by ring

theorem bset_xor_block_energy_odd (x1 x2 x3 : ℝ) :
    (1 - x1) / 2 * ((1 - x2) / 2) * ((1 - x3) / 2) + (1 - x1) / 2 * ((1 + x2) / 2) * ((1 + x3) / 2)
      + (1 + x1) / 2 * ((1 - x2) / 2) * ((1 + x3) / 2) + (1 + x1) / 2 * ((1 + x2) / 2) * ((1 - x3) / 2)
      = (1 - x1 * x2 * x3) / 2 := by ring

/-- [Sonnet] B-078: the mixed second difference of `(1 + ε x1 x2 x3)/2` in `(x1, x2)` is `ε x3 / 2`. -/
theorem bset_xor_mixed_difference (ε x3 : ℝ) :
    let f : ℝ → ℝ → ℝ := fun x1 x2 => (1 + ε * x1 * x2 * x3) / 2
    f 1 1 - f 1 0 - f 0 1 + f 0 0 = ε * x3 / 2 := by
  intro f; simp only [f]; ring

/-- [Sonnet] B-050: the polynomially bounded physical system of the message, and its simulation bound. -/
structure PolynomiallyBoundedPhysicalSystem (Problem : ℕ → Type) where
  c_space : ℕ
  c_time : ℕ
  c_precision : ℕ
  active_components : ∀ N, Problem N → ℕ
  settling_ticks : ∀ N, Problem N → ℕ
  bits_per_component : ∀ N, Problem N → ℕ
  h_space_poly : ∀ N (P : Problem N), active_components N P ≤ N ^ c_space
  h_time_poly : ∀ N (P : Problem N), settling_ticks N P ≤ N ^ c_time
  h_snr_poly : ∀ N (P : Problem N), bits_per_component N P ≤ N ^ c_precision

theorem PolynomiallyBoundedPhysicalSystem.simulation_bound {Problem : ℕ → Type}
    (Sys : PolynomiallyBoundedPhysicalSystem Problem) (N : ℕ) (P : Problem N) :
    Sys.active_components N P * Sys.settling_ticks N P * (Sys.bits_per_component N P) ^ 2
      ≤ N ^ (Sys.c_space + Sys.c_time + 2 * Sys.c_precision) := by
  calc _ ≤ N ^ Sys.c_space * N ^ Sys.c_time * (N ^ Sys.c_precision) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Sys.h_space_poly N P) (Sys.h_time_poly N P))
          (Nat.pow_le_pow_left (Sys.h_snr_poly N P) 2)
    _ = _ := by ring

/-- [Sonnet] B-047: the soft-max weight of a violated clause is `> 1 - M^{-7}` (all real `M ≥ 1`). -/
theorem bset_weight_complement_lt (M : ℝ) (hM : 1 ≤ M) : 1 - M ^ 8 / (M ^ 8 + M - 1) < 1 / M ^ 7 := by
  have hM0 : 0 < M := by linarith
  have h7 : 0 < M ^ 7 := pow_pos hM0 7
  have hd : 0 < M ^ 8 + M - 1 := by have := pow_pos hM0 8; linarith
  have : 1 - M ^ 8 / (M ^ 8 + M - 1) = (M - 1) / (M ^ 8 + M - 1) := by
    rw [eq_div_iff hd.ne', sub_mul, div_mul_cancel₀ _ hd.ne']; ring
  rw [this, div_lt_div_iff₀ hd h7]
  have e : M ^ 8 = M * M ^ 7 := by ring
  nlinarith

/-- [Sonnet] B-068: one unit of floor error is `42` times smaller than the `1/8` margin (`3/1024 · 42 < 1/8`). -/
theorem bset_floor_margin : (3 : ℝ) / 1024 * 42 < 1 / 8 := by norm_num

/-- [Sonnet] B-069: adding `512` before dividing by `1024` makes the error at most one half unit. -/
theorem bset_rounded_shift_error (x : ℤ) :
    |(x : ℝ) / 1024 - (((x + 512) / 1024 : ℤ) : ℝ)| ≤ 1 / 2 := by
  have hdecomp : ((x + 512 : ℤ) : ℝ) = 1024 * (((x + 512) / 1024 : ℤ) : ℝ) + (((x + 512) % 1024 : ℤ) : ℝ) := by
    exact_mod_cast (Int.mul_ediv_add_emod (x + 512) 1024).symm
  have hr0 : (0 : ℝ) ≤ (((x + 512) % 1024 : ℤ) : ℝ) := by exact_mod_cast Int.emod_nonneg _ (by norm_num)
  have hr1 : (((x + 512) % 1024 : ℤ) : ℝ) ≤ 1023 := by
    have := Int.emod_lt_of_pos (x + 512) (by norm_num : (0 : ℤ) < 1024)
    exact_mod_cast (by omega : (x + 512) % 1024 ≤ 1023)
  push_cast at hdecomp
  rw [abs_le]; constructor <;> linarith

/-- [Sonnet] B-065: the `2 × 2` skew-symmetric block has determinant `w²`. -/
theorem bset_skew_det_two (w : ℝ) : Matrix.det !![0, w; -w, 0] = w ^ 2 := by
  simp [Matrix.det_fin_two]; ring

/-- [Sonnet] B-071/B-072 arithmetic: `½ · L · B · h²` for the two stated constant pairs. -/
theorem bset_euler_constants_splitting (N h : ℝ) :
    (1 / 2 : ℝ) * (3 * N ^ 2) * (3 / 2 * N ^ 2) * h ^ 2 = 9 / 4 * N ^ 4 * h ^ 2 := by ring

theorem bset_euler_constants_softmax (L h : ℝ) :
    (1 / 2 : ℝ) * L * (1 / 2) * h ^ 2 = 1 / 4 * L * h ^ 2 := by ring

/-- [Sonnet] B-004 (affine substitution): a 2-variable `GF(2)` row `x_i ⊕ x_j = b` is exactly the substitution `x_j = b ⊕ x_i`. -/
theorem bset_gf2_row_substitution (xi xj b : Bool) : (xi ^^ xj) = b ↔ xj = (b ^^ xi) := by
  cases xi <;> cases xj <;> cases b <;> decide

/-- [Sonnet] B-080: the soundness rules (2) and (3) of the message, over `Bool`. -/
theorem bset_equivalence_pair_sound (l1 l2 : Bool) (h1 : (!l1 || l2) = true) (h2 : (l1 || !l2) = true) :
    (l1 ^^ l2) = false := by
  cases l1 <;> cases l2 <;> simp_all


/-- [Sonnet] B-023: the derivative of the soft-max `log_b(Σ b^{C_m})` is the weighted sum of the derivatives, with
    weights `b^{C_m}/Σ_k b^{C_k}` (any base `b > 1`, any `M > 0`; the base-`e` logarithm cancels). -/
theorem bset_softmax_hasDerivAt {M : ℕ} (hM : 0 < M) {b : ℝ} (hb : 1 < b) (C : Fin M → ℝ → ℝ) (C' : Fin M → ℝ)
    (t : ℝ) (hC : ∀ m, HasDerivAt (C m) (C' m) t) :
    HasDerivAt (fun s => Real.logb b (∑ m, b ^ C m s))
      (∑ m, (b ^ C m t / ∑ k, b ^ C k t) * C' m) t := by
  have hb0 : 0 < b := by linarith
  have hlogb : Real.log b ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hb0 hb.ne'
  have hpow : ∀ m, HasDerivAt (fun s => b ^ C m s) (Real.log b * b ^ C m t * C' m) t := fun m =>
    (HasDerivAt.const_rpow hb0 (hC m)).congr_deriv (by ring)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun m _ => hpow m)
  have hpos : 0 < ∑ k, b ^ C k t := Finset.sum_pos (fun k _ => Real.rpow_pos_of_pos hb0 _) ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  have hlog := (hsum.log hpos.ne').div_const (Real.log b)
  refine (hlog.congr_deriv ?_)
  have h1 : ∑ i, Real.log b * b ^ C i t * C' i = Real.log b * ∑ i, b ^ C i t * C' i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ m, (b ^ C m t / ∑ k, b ^ C k t) * C' m = (∑ m, b ^ C m t * C' m) / ∑ k, b ^ C k t := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun m _ => by ring
  rw [h1, h2]; field_simp

/-- [Sonnet] B-024: along `ẋ = -∇V` the rate is `-‖∇V‖² ≤ 0` (zero rise term). -/
theorem bset_gradient_flow_rate {N : ℕ} (V : (Fin N → ℝ) → ℝ) (x x' g : Fin N → ℝ) (hflow : ∀ i, x' i = -g i)
    {d : ℝ} (hd : d = ∑ i, g i * x' i) : d = -∑ i, g i ^ 2 ∧ d ≤ 0 := by
  have : d = -∑ i, g i ^ 2 := by
    rw [hd, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by rw [hflow i]; ring
  exact ⟨this, by rw [this]; exact neg_nonpos.2 (Finset.sum_nonneg fun i _ => sq_nonneg _)⟩

/-- [Sonnet] B-027 (derivative form): in every coordinate the energy has a CONSTANT first derivative, so every pure
    second partial derivative vanishes identically (all `N`, `M`; distinct variables). -/
theorem bset_energy_coord_second_deriv_zero {N M : ℕ} (S : ClauseSystem N M) (hS : S.Distinct) (x : Fin N → ℝ)
    (i : Fin N) :
    deriv (deriv (fun t : ℝ => S.totalEnergy (Function.update x i t))) = fun _ => 0 := by
  have hf : (fun t : ℝ => S.totalEnergy (Function.update x i t)) = fun t =>
      S.totalEnergy (Function.update x i 0)
        + t * (S.totalEnergy (Function.update x i 1) - S.totalEnergy (Function.update x i 0)) :=
    funext (astra_energy_affine_coord S hS x i)
  rw [hf]
  funext t
  simp

/-- [Sonnet] B-070: one-step Euler local error from a Lipschitz modulus of the velocity (all `h ≥ 0`). -/
theorem bset_euler_local_error {g g' : ℝ → ℝ} {A h : ℝ} (hh : 0 ≤ h)
    (hd : ∀ s, HasDerivAt g (g' s) s) (hA : ∀ s ∈ Set.Icc 0 h, |g' s - g' 0| ≤ A * s) :
    |g h - g 0 - h * g' 0| ≤ A * h ^ 2 / 2 := by
  have hdφ : ∀ (c s : ℝ), HasDerivAt (fun s => g s - g 0 - s * g' 0 - c * s ^ 2 / 2) (g' s - g' 0 - c * s) s := by
    intro c s
    have h1 := ((hd s).sub_const (g 0)).sub ((hasDerivAt_id s).mul_const (g' 0))
    have h2 := ((hasDerivAt_pow 2 s).const_mul c).div_const 2
    exact (h1.sub h2).congr_deriv (by simp; ring)
  have hup : g h - g 0 - h * g' 0 - A * h ^ 2 / 2 ≤ 0 := by
    have anti : AntitoneOn (fun s => g s - g 0 - s * g' 0 - A * s ^ 2 / 2) (Set.Icc 0 h) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 h) ?_ ?_ ?_
      · exact fun s _ => (hdφ A s).continuousAt.continuousWithinAt
      · exact fun s _ => (hdφ A s).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [(hdφ A s).deriv]
        have := (abs_le.1 (hA s (interior_subset hs))).2
        linarith
    have := anti ⟨le_refl 0, hh⟩ ⟨hh, le_refl h⟩ hh
    simpa using this
  have hlo : 0 ≤ g h - g 0 - h * g' 0 + A * h ^ 2 / 2 := by
    have mono : MonotoneOn (fun s => g s - g 0 - s * g' 0 - (-A) * s ^ 2 / 2) (Set.Icc 0 h) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 h) ?_ ?_ ?_
      · exact fun s _ => (hdφ (-A) s).continuousAt.continuousWithinAt
      · exact fun s _ => (hdφ (-A) s).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [(hdφ (-A) s).deriv]
        have := (abs_le.1 (hA s (interior_subset hs))).1
        linarith
    have := mono ⟨le_refl 0, hh⟩ ⟨hh, le_refl h⟩ hh
    simp at this
    linarith
  rw [abs_le]; constructor <;> linarith

/-- [Sonnet] B-070 in the stated form `τ ≤ ½ L B h²` for `ẋ = F(x)`, with `L` the Lipschitz constant of `F` along the
    path and `B` the speed bound. -/
theorem bset_euler_local_error_lipschitz {g F : ℝ → ℝ} {L B h : ℝ} (hh : 0 ≤ h) (hL0 : 0 ≤ L)
    (hd : ∀ s, HasDerivAt g (F (g s)) s) (hL : ∀ s ∈ Set.Icc 0 h, |F (g s) - F (g 0)| ≤ L * |g s - g 0|)
    (hB : ∀ s ∈ Set.Icc 0 h, |g s - g 0| ≤ B * s) :
    |g h - g 0 - h * F (g 0)| ≤ L * B * h ^ 2 / 2 :=
  bset_euler_local_error (g' := fun s => F (g s)) (A := L * B) hh hd fun s hs =>
    (hL s hs).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hB s hs) hL0)

/-- [Sonnet] B-044 (abstract disjoint union, all `k`): if a gadget energy `e` has the unique zero `u` and a strict
    single-flip local minimum `t` of positive energy, then the union of `k` copies (energy = sum over blocks, a flip in
    one block changes only that block) has exactly `2^k - 1` strict single-flip local minima of positive energy. -/
theorem bset_disjoint_union_traps {n0 k : ℕ} (e : (Fin n0 → Bool) → ℕ) (u t : Fin n0 → Bool)
    (hu : e u = 0) (hz : ∀ v, e v = 0 → v = u) (htpos : 0 < e t)
    (htl : ∀ i, e t < e (Function.update t i (!t i))) :
    ∃ T : Finset (Fin k → Fin n0 → Bool), T.card = 2 ^ k - 1 ∧
      ∀ c ∈ T, 0 < ∑ j, e (c j) ∧ ∀ j i,
        ∑ j', e (c j') < ∑ j', e (Function.update c j (Function.update (c j) i (!c j i)) j') := by
  classical
  have hne : u ≠ t := fun h => by rw [h] at hu; omega
  let φ : (Fin k → Bool) → (Fin k → Fin n0 → Bool) := fun b j => if b j then t else u
  have hφ : Function.Injective φ := by
    intro b b' h
    funext j
    have := congr_fun h j
    simp only [φ] at this
    cases hb : b j <;> cases hb' : b' j <;> simp_all
  refine ⟨(Finset.univ.image φ).erase (fun _ => u), ?_, ?_⟩
  · have hmem : (fun _ => u) ∈ Finset.univ.image φ :=
      Finset.mem_image.2 ⟨fun _ => false, Finset.mem_univ _, by funext j; simp [φ]⟩
    rw [Finset.card_erase_of_mem hmem, Finset.card_image_of_injective _ hφ]
    simp
  · intro c hc
    obtain ⟨hcne, hcimg⟩ := Finset.mem_erase.1 hc
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hcimg
    have hblock : ∀ j, φ b j = u ∨ φ b j = t := fun j => by
      simp only [φ]; cases b j <;> simp
    have hex : ∃ j0, φ b j0 = t := by
      by_contra hno
      push Not at hno
      apply hcne
      funext j
      rcases hblock j with h | h
      · exact h
      · exact absurd h (hno j)
    refine ⟨?_, fun j i => ?_⟩
    · obtain ⟨j0, hj0⟩ := hex
      have := Finset.single_le_sum (f := fun j => e (φ b j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j0)
      simp only [hj0] at this
      omega
    · have hlt : e (φ b j) < e (Function.update (φ b j) i (!φ b j i)) := by
        rcases hblock j with h | h
        · rw [h]
          have : Function.update u i (!u i) ≠ u := fun heq => by
            have := congr_fun heq i; simp at this
          have hne0 : e (Function.update u i (!u i)) ≠ 0 := fun h0 => this (hz _ h0)
          omega
        · rw [h]; exact htl i
      have e1 := Finset.add_sum_erase Finset.univ (fun j' => e (φ b j')) (Finset.mem_univ j)
      have e2 := Finset.add_sum_erase Finset.univ
        (fun j' => e (Function.update (φ b) j (Function.update (φ b j) i (!φ b j i)) j')) (Finset.mem_univ j)
      have e3 : ∑ j' ∈ Finset.univ.erase j, e (Function.update (φ b) j (Function.update (φ b j) i (!φ b j i)) j')
          = ∑ j' ∈ Finset.univ.erase j, e (φ b j') :=
        Finset.sum_congr rfl fun j' hj' => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj')]
      simp only [Function.update_self] at e2
      omega

/-- [Sonnet] B-084 (refinement): the zero set contains the satisfying vertex, but the open orthant of a satisfying
    vertex is NOT contained in the `1/8` tube: for the single clause `(x0 ∨ x1 ∨ x2)` and the satisfier `(1,-1,-1)`,
    the orthant point `(1/2,-1/2,-1/2)` has energy `9/64 > 1/8`. -/
theorem bset_orthant_not_in_eighth_tube :
    ∃ (F : Formula3 3 1) (xs x : Fin 3 → ℝ), IsBoolVertex xs ∧ F.toSystem.totalEnergy xs = 0 ∧
      (∀ i, 0 < xs i * x i) ∧ (∀ i, InBox (x i)) ∧ 1 / 8 < F.toSystem.totalEnergy x := by
  refine ⟨fun _ => (fun k => k, fun _ => false), ![1, -1, -1], ![1 / 2, -1 / 2, -1 / 2], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp
  · simp [ClauseSystem.totalEnergy, ClauseSystem.clauseEnergy, Formula3.toSystem, literalDefect, Fin.prod_univ_three]
  · intro i; fin_cases i <;> simp <;> norm_num
  · intro i; fin_cases i <;> simp [InBox] <;> norm_num
  · simp [ClauseSystem.totalEnergy, ClauseSystem.clauseEnergy, Formula3.toSystem, literalDefect, Fin.prod_univ_three]
    norm_num

/-- [Sonnet] B-085: first-moment threshold with the base named: `2^N (7/8)^M < 1 ⇔ N · log_{8/7}(2) < M`. -/
theorem bset_first_moment_threshold (N M : ℕ) :
    (2 : ℝ) ^ N * (7 / 8) ^ M < 1 ↔ (N : ℝ) * Real.logb (8 / 7) 2 < M := by
  have hb : (1 : ℝ) < 8 / 7 := by norm_num
  have h1 : (0 : ℝ) < (8 / 7) ^ M := by positivity
  have e : (7 / 8 : ℝ) ^ M = 1 / (8 / 7) ^ M := by rw [one_div, ← inv_pow]; norm_num
  rw [e, mul_one_div, div_lt_one h1,
    ← Real.logb_lt_logb_iff hb (by positivity) h1, Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one hb]
  simp

/-- [Sonnet] B-046 (growth arithmetic): under `ȧ = r a`, i.e. `a(t) = a₀ e^{rt}`, the memory exceeds any `A > 0` once
    `t > log_e(A/a₀)/r` (the base-`e` logarithm is written `Real.logb (Real.exp 1)`). -/
theorem bset_memory_escape_time {a0 r A t : ℝ} (ha0 : 0 < a0) (hr : 0 < r) (hA : 0 < A)
    (ht : Real.logb (Real.exp 1) (A / a0) / r < t) : A < a0 * Real.exp (r * t) := by
  have h1 : Real.log (A / a0) < r * t := by
    have : Real.logb (Real.exp 1) (A / a0) = Real.log (A / a0) := by simp [Real.logb]
    rw [this, div_lt_iff₀ hr] at ht; linarith
  have h2 : A / a0 < Real.exp (r * t) := (Real.log_lt_iff_lt_exp (div_pos hA ha0)).1 h1
  rwa [div_lt_iff₀ ha0, mul_comm] at h2

/-- [Sonnet] B-076: a variable occurring with opposite signs has energy `(1 - x²)/4 ≥ 0`, zero exactly on the vertices
    (the clause is a tautology and is deleted). -/
theorem bset_tautology_energy (q x : ℝ) (hq : q * q = 1) :
    (1 - q * x) / 2 * ((1 + q * x) / 2) = (1 - x ^ 2) / 4 := by
  linear_combination (-x ^ 2 / 4) * hq

/-- [Sonnet] B-075: substituting a pivot variable by a variable `j` that does not occur in the clause keeps the three
    variables distinct. -/
theorem bset_subst_preserves_distinct {n : ℕ} (f : Fin 3 → Fin n) (hf : Function.Injective f) (piv j : Fin n)
    (hj : ∀ k, f k ≠ j) :
    Function.Injective (fun k => if f k = piv then j else f k) := by
  intro a b hab
  simp only at hab
  by_cases ha : f a = piv <;> by_cases hb : f b = piv <;> simp [ha, hb] at hab
  · exact hf (ha.trans hb.symm)
  · exact absurd hab.symm (hj b)
  · exact absurd hab (hj a)
  · exact hf hab

/-- [Sonnet] B-080 rule (3): the four clauses forbidding the odd (resp. even) assignments of three variables force
    the parity to be `false` (resp. `true`). -/
theorem bset_xor_block_sound_even (v1 v2 v3 : Bool)
    (c1 : (!v1 || v2 || v3) = true) (c2 : (v1 || !v2 || v3) = true) (c3 : (v1 || v2 || !v3) = true)
    (c4 : (!v1 || !v2 || !v3) = true) : (v1 ^^ v2 ^^ v3) = false := by
  cases v1 <;> cases v2 <;> cases v3 <;> simp_all

theorem bset_xor_block_sound_odd (v1 v2 v3 : Bool)
    (c1 : (v1 || v2 || v3) = true) (c2 : (v1 || !v2 || !v3) = true) (c3 : (!v1 || v2 || !v3) = true)
    (c4 : (!v1 || !v2 || v3) = true) : (v1 ^^ v2 ^^ v3) = true := by
  cases v1 <;> cases v2 <;> cases v3 <;> simp_all

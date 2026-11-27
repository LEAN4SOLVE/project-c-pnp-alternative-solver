/-! # §10  The ledger (statuses revised by Fable 2026-11-24: every entry is a MATTER that is either
proved, refuted by a named Lean theorem, partly proved with the remainder OPEN, or OPEN) -/

open ClaimStatus in
/-- The complete ledger: all 40 CLAIM ids, the unlabeled assertions (101–113), the 12 sheet theorems
    (201–212) and the Rust deliverable (301–304).  Names in `lean` are resolved at compile time. -/
def claimLedger : List LedgerEntry := [
  -- ===== CLAIMS 001–040 (labeled in the sheet) =====
  ⟨1, proved, [``claim005_time_rescaling, ``claim005_convergence_time_scales_inversely, ``claim005_time_times_stiffness_invariant,
    ``projectC_thm6_beyond_tm_to_standard_tm_polynomial_simulation_bound],
    "Proved: continuous time and step count are different resources. Any flow can be run c times faster (time T/c) while time x stiffness is invariant; discrete step counts compose polynomially (thm6)."⟩,
  ⟨2, proved, [``Lbc, ``Lbc_eq_logb_e, ``claim038_effective_degree_is_logb_N],
    "Proved: L_{b,c}(X) = log_e(X) for all admissible bases b, c (base invariance), and L_{b,c}(T)/L_{b,c}(N) = log_N(T)."⟩,
  ⟨3, definitionEncoded, [``PolyBounded, ``projectC_thm10_cook_levin_np_complete_polynomial_closure, ``thm10_polynomial_bounds_compose],
    "Universe I. Encoded so far: polynomial boundedness of step counts and its closure laws. OPEN: instantiate the Turing-machine model itself from Mathlib.Computability and define P, NP on it."⟩,
  ⟨4, definitionEncoded, [``ClauseSystem.force, ``memExp, ``memBounded, ``swarFormulaUnsat, ``claim005_time_rescaling],
    "Universe II. Encoded: the continuous-time vector field (force + both memory laws) for all N, M, and the SWAR word model. OPEN: a formal cost measure and complexity class for Universe II."⟩,
  ⟨5, partlyProved, [``claim005_time_times_stiffness_invariant, ``claim028_euler_global_error_bound,
    ``claim028_polynomial_amplification_when_LT_logarithmic, ``claim031_primal_field_jointly_lipschitz,
    ``projectC_thm6_beyond_tm_to_standard_tm_polynomial_simulation_bound, ``claim028_step_exponent],
    "Proved: the boundary quantity is L*T (time x stiffness, rescaling-invariant); Euler error amplification is at most e^{LT}; it is polynomial when L*T <= c*log_e(N); polynomial step counts give polynomial TM cost. OPEN: whether B(N), kappa(N) are polynomial or exponential at the transition density."⟩,
  ⟨6, openMatter, [],
    "OPEN: the four barrier theorems (relativization, natural proofs, algebrization, GCT) and the two proof paths are not yet formalised here; no Lean proof either way."⟩,
  ⟨7, partlyProved, [``claim007_xorsat_solutions_closed_under_triple_sum, ``claim007_3sat_solutions_not_closed_under_triple_sum,
    ``claim007_xorsat_solution_count_is_power_of_two, ``claim007_single_3sat_clause_has_seven_solutions, ``xorsatSolutionsEquivKernel, ``circuitSat_iff_cnfSat, ``circuitCnf_size],
    "Proved (all sizes): XOR-SAT solution sets are affine over GF(2) with exactly 2^d solutions; 3-SAT solution sets are not affine (explicit clause, 7 solutions). OPEN: NP-completeness of 3-SAT / Subset-Sum in Lean, and optimality of the basis. UPDATE (Fable): the combinatorial half of Cook-Levin is now PROVED - Circuit-SAT reduces to 3-SAT exactly, in linear size, with every clause of width at most 3 (circuitSat_iff_cnfSat). OPEN: the machine half (a TM2 running in T(N) steps is simulated by a circuit of size O(T(N)^2)) and optimality of the basis."⟩,
  ⟨8, partlyProved, [``claim028_euler_global_error_bound, ``claim030_euler_orbit_bounded_forever, ``claim033_any_trajectory_decoder_sound],
    "Proved: a discrete machine can simulate the flow with error at most e^{LT}(e0 + T*tau), keeps the memory bounded at every step, and decodes a verified solution from any trajectory. OPEN: 'better representation' as a formal statement."⟩,
  ⟨9, proved, [``claim009_assignment_space_card, ``Cnf.decidableSatisfiable, ``dpll_correct, ``dpll_nodes_bound, ``dpll_unsat_returns_false],
    "Proved: the assignment space has exactly 2^N points; satisfiability is decidable by searching it; and the branching side is now a Lean program (dpll: depth-first search with conflict pruning) proved correct for every 3-CNF (dpll_correct) with at most 2^(n+1) - 1 tree nodes (dpll_nodes_bound). Unit propagation and clause learning only prune this tree and are not separately modelled."⟩,
  ⟨10, partlyProved, [``ClauseSystem.force, ``claim017_memory_dominance_forces_flip, ``claim017_exponential_memory_exceeds_any_level,
    ``claim017_trap_released_by_memory_dominance],
    "Proved: the force on each spin is the simultaneous sum over all clauses; a trapped (violated) clause inflates its memory past any level in finite time and then drives its spins to flip. OPEN: the physical-reality statement."⟩,
  ⟨11, definitionEncoded, [``ClauseSystem, ``ClauseSystem.WellFormed, ``Formula3, ``Cnf, ``Formula3.toSystem, ``Formula3.satisfiable_iff_vertex],
    "Encoded: ClauseSystem N M (real spins, polarities), Boolean forms Cnf / Formula3, and the translation Formula3 -> ClauseSystem; proved: Boolean satisfiability = spin-vertex satisfiability. M = O(N) is a parameter choice."⟩,
  ⟨12, proved, [``clauseEnergyProd, ``clauseEnergyMin, ``projectC_thm1_genuine_energy_in_unit_interval,
    ``claim012_energyMin_in_unit_interval, ``claim012_prod_zero_iff_min_zero, ``ClauseSystem.clauseEnergy_nonneg_of_inBox],
    "Proved: both energy forms lie in [0,1] on the box with +-1 polarities and vanish together."⟩,
  ⟨13, proved, [``claim013_prod_zero_iff_literal_satisfied, ``claim013_min_zero_iff_literal_satisfied,
    ``projectC_thm2_clause_energy_zero_iff_literal_satisfied], "Proved, both forms."⟩,
  ⟨14, proved, [``claim014_prod_eq_one_iff_all_literals_false], "Proved on the box with +-1 polarities."⟩,
  ⟨15, proved, [``claim015_strict_nonsolution_local_minimum, ``claim015_local_minimum_is_strict, ``claim015_trap_vertex_energy,
    ``claim015_trap_instance_satisfiable, ``claim015_frustrated_critical_nonsolution_point],
    "Proved in full: an explicit SATISFIABLE instance whose all-false vertex is a strict local minimum of the naive energy with value 1 (energy >= 1 + sum(1+x_i)/8 on a whole neighbourhood); plus Sonnet's frustrated critical point."⟩,
  ⟨16, proved, [``forceOnFirst, ``ClauseSystem.force, ``memExp, ``claim016_hasDerivAt_clauseEnergy_first,
    ``claim016_force_eq_neg_weighted_gradient, ``claim019_exp_memory_has_no_stationary_satisfied_vertex],
    "Proved: the boxed force formula is exactly minus the memory-weighted gradient of the clause energies. The system is encoded for all N, M. Note (Lean): at a satisfied clause the exponential law has a' < 0, so memory relaxes toward the floor a = 1."⟩,
  ⟨17, proved, [``claim017_sign_violated_clause_energy_ge_eighth, ``claim017_memory_growth_when_sign_violated,
    ``claim017_memory_dominance_forces_flip, ``claim017_exponential_memory_exceeds_any_level,
    ``claim017_trap_force_formula, ``claim017_trap_released_by_memory_dominance],
    "Proved for all N, M: a sign-violated clause has energy >= 1/8 > delta so its memory grows; exponential memory exceeds any level in finite time; once it exceeds 3x the total competing weight, the force on each of its three spins points strictly inward (drives a flip)."⟩,
  ⟨18, provedRefined, [``claim019_solution_vertex_force_outward, ``claim018_corrected_force_pushes_outward,
    ``projectC_thm3_satisfied_clause_exerts_zero_transverse_force_for_all_memory_weights, ``claim018_false_as_stated_counterexample],
    "Conclusion proved for all N, M and ALL memory weights a >= 0: at a satisfying vertex every force component is zero or points outward, so x* is stationary for the box-confined flow. The literal wording 'gradient vanishes for every m individually' has a Lean counterexample (clause satisfied only through x_i has force 1/2 on x_i), hence the refined form."⟩,
  ⟨19, provedRefined, [``claim019_satisfiable_iff_memory_quiescent_state_exists, ``claim019_memory_quiescent_state_decodes_to_solution, ``claim019_solution_is_rest_point_of_confined_system, ``claim019_unsat_instance_memory_never_rests, ``ClauseSystem.augmented_potential_drift_identity, ``ClauseSystem.coupled_step_descent, ``momentum_step_raises_energy, ``claim019_core_zero_energy_iff_all_clauses_sat, ``claim019_exact_symmetric_trajectory, ``astra_endpoint_satisfies, ``satisfying_vertex_fails_local_attraction, ``astraEdge_constant_ode, ``astraEdge_unit_memory_ode, ``astraEdge_constant_no_real_time_attraction],
    "The exact rest/decoding statements above hold. A positive distinct clause has a neutral edge of rest states arbitrarily near the satisfying positive vertex, with constant real-time phase and unit bounded memory. Point attraction fails even with every variable active. Set attraction and generic-start 032 remain separate."⟩,
  ⟨20, openMatter, [], "OPEN: register-usage statement about conventional solvers; no formal model of them here yet."⟩,
  ⟨21, proved, [``swar_polarity_lane, ``claim022_swar_formula_lane_semantics], "Proved: 64 trajectories live in the 64 lanes of one word; polarity by XOR mask; lane semantics exact."⟩,
  ⟨22, partlyProved, [``swar_clause_unsat_lane_semantics, ``swar_polarity_lane, ``swar_foldl_lane, ``claim022_swar_formula_lane_semantics, ``clause_violation_is_one_ternlog],
    "Proved: one NOT-of-ORs evaluates a clause in all 64 lanes exactly, and one pass over a clause list checks 64 assignments exactly (formula level, any length). OPEN: the hardware cycle count (not a Lean matter yet)."⟩,
  ⟨23, partlyProved, [``claim039_phase_register_range, ``claim039_memory_register_invariant, ``register_payload_fits_four_KiB_iff, ``register_payload_exceeds_four_KiB],
    "The four live i32 buffers alone occupy 4*(3*n+m) payload bytes. At 342 variables even their aggregate payload exceeds 4 KiB. This refutes universal whole-buffer residency under that budget. Actual cache traffic, per-tick allocation, and branch misses need separate evidence."⟩,
  ⟨24, proved, [``claim024_energy_threshold_equivalent, ``claim024_decider_transfers, ``headline_gap_one, ``headline_satisfiable_iff_energy_below_eighth, ``claim033_satisfiable_iff_energy_dips_below_eighth, ``greedy_decodes_low_energy, ``claim028_C1_and_C2_give_polynomial_total_cost],
    "Proved BOTH ways (all n, m, distinct): satisfiability of a 3-CNF and the energy-threshold problem EnergyBelowOne are the same problem - each reduces to the other with no overhead, a decider for either decides the other (claim024_decider_transfers), and the reduction is constructive (greedy_decodes_low_energy returns the satisfying vertex). The 1/8 and the 1 thresholds are both available."⟩,
  ⟨25, partlyProved, [``claim028_discrete_gronwall, ``claim028_euler_global_error_bound, ``claim036_ode_step_count_polynomial],
    "Proved: discrete Gronwall inequality and the Euler global error bound e^{LT}(e0 + T*tau); step-count arithmetic. OPEN: the full Bournez-Graca-Pouly equivalence (not yet formalised)."⟩,
  ⟨26, definitionEncoded, [``PolyBounded, ``PolyBounded.mul, ``PolyBounded.add, ``PolyBounded.pow], "Condition C1 encoded as PolyBounded; closure under +, x, powers proved."⟩,
  ⟨27, definitionEncoded, [``PolyBounded, ``claim031_primal_field_jointly_lipschitz, ``claim031_memory_field_lipschitz],
    "Condition C2 encoded as PolyBounded; for this system the Lipschitz constants are proved: 3*M*A (primal), gamma(3/2+delta) (memory)."⟩,
  ⟨28, proved, [``claim028_step_exponent, ``claim028_euler_global_error_bound, ``claim028_polynomial_amplification_when_LT_logarithmic,
    ``claim039_fixed_point_error_bound, ``claim028_bits_suffice, ``claim028_bits_dual_base, ``claim028_bits_polylog, ``claim051_register_width_log_bound],
    "Proved (conditional form of the sheet: C1 and C2 given): step exponent 2c1+2c2+2; Euler error <= e^{LT}(e0 + T*tau); amplification polynomial when LT <= c*log_e N; fixed-point rounding is a per-step perturbation (claim039_fixed_point_error_bound); ceil(log_2(n/eps)) fractional bits suffice (claim028_bits_suffice), stated in every dual base (claim028_bits_dual_base) and <= ceil((a+b) log_2 N) when n <= N^a and 1/eps <= N^b (claim028_bits_polylog); integer-part range needs O(log_2 N) bits (claim051)."⟩,
  ⟨29, proved, [``claim029_exp_memory_closed_form, ``claim029_ode_solution_two_sided_exponential_bounds, ``claim029_exp_superpolynomial],
    "Proved for true ODE solutions: a(0)e^{-gamma*delta*t} <= a(t) <= a(0)e^{gamma(1-delta)t}, upper bound attained when C = 1; e^{gamma*kappa*N} exceeds every polynomial."⟩,
  ⟨30, proved, [``claim030_ode_solution_stays_in_interval, ``claim030_euler_step_preserves_interval, ``claim030_euler_orbit_bounded_forever,
    ``claim030_interval_inside_one_to_N_sq, ``claim030_bounded_memory_invariant_interval,
    ``projectC_thm5_bounded_memory_clamp_prevents_exponential_stiffness_blowup, ``claim030_ceiling_zero_drift_when_violated],
    "Proved: every true solution of the bounded law starting in [1, 1+1/delta] stays there for all t >= 0; every Euler orbit with h*gamma*delta <= 1 stays there for all steps; the interval lies in [1, N^2] iff delta >= 1/(N^2-1). (Lean fact: drift is exactly 0 at the ceiling when C = 1.)"⟩,
  ⟨31, proved, [``claim031_force_lipschitz, ``claim031_force_lipschitz_three_M_N_sq, ``claim031_force_lipschitz_in_memory,
    ``claim031_primal_field_jointly_lipschitz, ``claim031_clause_energy_lipschitz, ``claim031_memory_field_lipschitz,
    ``claim031_polynomial_stiffness_arithmetic],
    "Proved for all N, M (Lipschitz form of the Jacobian bound, sup norm): primal field constant <= 3*M*A, i.e. 3*M*N^2 for memories in [1, N^2]; memory field constant gamma(3/2+delta). Stiffness is polynomial."⟩,
  ⟨32, refuted, [``headline_satisfiable_iff_energy_below_eighth, ``headline_satisfiable_iff_memory_quiescent, ``ClauseSystem.coupled_reaches_near_stationarity, ``ClauseSystem.coupled_total_movement_bound, ``ClauseSystem.coupled_step_descent, ``balanced_obstruction_is_null, ``naive_flow_reaches_near_stationarity, ``shield_refutes_half_volume, ``flow_conjecture_implies_bounded_horizon_criterion, ``claim030_ode_solution_stays_in_interval, ``decodable_basin_has_positive_volume, ``volume_solutionBasin, ``shield_dimension_schedule_obstruction, ``shield_unique_support_half_failure],
    "For the encoded fixed parameters, a satisfiable exact-width-three formula with unique unordered supports has eventual success volume below half. Disjoint invariant bad boxes already defeat unlimited time. Dimension-only schedules also fail if clause multiplicity is allowed. GPT Astra · 2026-11-25T05:40:47Z."⟩,
  ⟨33, partlyProved, [``headline_decoded_assignment_satisfies, ``headline_unsat_energy_gap, ``claim033_total_cost_exponent, ``claim033_any_trajectory_decoder_sound, ``claim033_energy_below_eighth_decodes_to_solution, ``claim033_unsat_instance_energy_gap, ``claim033_conditional_decider, ``thm11_self_reduction_constructs_witness, ``eureka_gap_one, ``headline_gap_one, ``rounding_to_vertex, ``open_matter_033_flow_convergence_implies_PequalsNP],
    "The original formal implication follows from its false antecedent. Sound decoding and generic cost composition survive. A uniform simulator, start selection and completeness for an alternative solver remain open. GPT Astra · 2026-11-25T05:40:47Z."⟩,
  ⟨34, openMatter, [], "OPEN: exponential trapping on expander / 1-RSB instances and its link to circuit lower bounds; no Lean proof either way yet."⟩,
  ⟨35, proved, [``claim035_vertex_energy_counts_violated_clauses, ``claim035_nonsolution_vertex_energy_ge_one,
    ``projectC_thm4_violated_clause_forces_strict_memory_inflation_destabilizing_traps],
    "Proved for all N, M, sharpened: at every Boolean vertex the total energy EQUALS the number of violated clauses (so >= 1 at every non-solution vertex), and the violated clause's memory grows strictly."⟩,
  ⟨36, proved, [``claim036_ode_step_count_polynomial, ``projectC_thm6_beyond_tm_to_standard_tm_polynomial_simulation_bound,
    ``claim028_C1_and_C2_give_polynomial_total_cost], "Proved (step-count theorem is sheet theorem 6)."⟩,
  ⟨37, proved, [``projectC_thm7_bare_metal_swar_64bit_register_parallel_divisor, ``claim037_swar_accounting_identity,
    ``claim022_swar_formula_lane_semantics], "Proved: 64*m*M/64 = m*M, and the 64-lane pass is semantically exact."⟩,
  ⟨38, proved, [``projectC_thm8_dual_base_log_polynomial_degree_ratio_invariance, ``logb_ratio_base_independent,
    ``degree_le_iff_logb_ratio_le, ``claim038_effective_degree_is_logb_N, ``projectC_thm9_convergent_exponent_uniform_finite_ceiling,
    ``projectC_thm12_master_foundation_capstone], "Proved: degree ratio is base-invariant, equals log_N(T), and T <= N^d iff ratio <= d."⟩,
  ⟨39, provedRefined, [``rustPhaseUpdate, ``rustMemInflate, ``rustMemRelax, ``claim039_phase_register_range,
    ``claim039_memory_register_invariant, ``claim039_memory_dynamic_range, ``claim030_euler_orbit_bounded_forever, ``claim039_fixed_point_error_bound, ``claim028_bits_polylog, ``astraB_cancel_real_force, ``astraB_cancel_rust_tick, ``astraB_rust_real_tick_mismatch, ``astraB_seed4128_initializes, ``astraB_seed4128_first_tick, ``astraB_euler_local_remainder], "Sheet 001 literal exact-field identification has a certified counterexample. On two distinct-width-three clauses and a valid stored state the mathematical first coordinate stays at 1 for every step size and common weight. The actual gated Rust tick reaches 3/4. The register invariants and bounded-perturbation theorem above hold for their stated models. From the public initial seed 4128 the first Rust tick has a phase discrepancy of 125/512 against the exact-field Euler component for every step size. A uniform approximation or hit-transfer theorem remains open."⟩,
  ⟨40, partlyProved, [``claim040_first_moment_bound, ``claim040_satisfiable_fraction_bound, ``claim040_density_5_2_satisfiable_fraction_decays,
    ``claim040_planted_formula_satisfiable, ``claim040_planted_sample_space_card, ``Clause3.card_violated],
    "Proved for all n, m: #satisfiable <= 2^n (7n^3)^m of (8n^3)^m; at density 5.2 the satisfiable fraction decays like rho^t, rho = 32*7^26/8^26 < 1; planted instances are satisfiable and number (7n^3)^m. OPEN: the threshold value 4.267 itself. Receipt (Sonnet, rustc 1.97, 30 seeds, budget 20k): solved N=16:30/30, 24:28, 32:23, 48:24, 64:19, 96:18, 128:15."⟩,
  -- ===== Unlabeled assertions =====
  ⟨101, openMatter, [], "OPEN: the credences of Part I row 1 are probabilities, not yet a Lean proposition."⟩,
  ⟨102, openMatter, [``claim009_assignment_space_card], "OPEN: row 1 reasons cite barrier and lower-bound theorems not yet formalised here."⟩,
  ⟨103, partlyProved, [``claim007_xorsat_solution_count_is_power_of_two, ``claim007_xorsat_solutions_closed_under_triple_sum,
    ``claim007_3sat_solutions_not_closed_under_triple_sum],
    "Proved: the global algebraic structure of XOR-SAT (affine, 2^d solutions) that elimination exploits, and its absence for a 3-SAT clause. OPEN: existence or non-existence of a basis change that linearises 3-SAT."⟩,
  ⟨104, partlyProved, [``claim005_convergence_time_scales_inversely, ``claim019_satisfiable_iff_memory_quiescent_state_exists,
    ``claim019_exact_symmetric_trajectory, ``shield_rest_fixed, ``shield_positive_wrong_basin],
    "Finite continuous time rescales under explicit time change. The exponential-memory rest criterion has its own hypotheses. Generic convergence of other ODEs remains open. The discrete bounded-memory flow has a positive-volume nonsolution basin. GPT Astra · 2026-11-25T05:40:47Z."⟩,
  ⟨105, partlyProved, [``claim019_memory_quiescent_state_decodes_to_solution, ``claim017_memory_dominance_forces_flip,
    ``claim019_unsat_instance_memory_never_rests, ``shield_rest_fixed, ``shield_positive_wrong_basin],
    "Exponential memory quiescence with positive weights and delta below 1/8 implies sign decoding, and sufficient weight dominance forces a flip. The bounded-memory discrete map instead admits an attracting nonsolution fixed point. Polynomial continuous-time hitting remains open. GPT Astra · 2026-11-25T05:40:47Z."⟩,
  ⟨106, openMatter, [], "OPEN: row 4 credences (finite-N and asymptotic) are probabilities, not yet a Lean proposition."⟩,
  ⟨107, provedRefined, [``claim107_stiff_field_with_trivial_trajectory, ``claim028_C1_and_C2_give_polynomial_total_cost, ``claim031_primal_field_jointly_lipschitz, ``projectC_thm6_beyond_tm_to_standard_tm_polynomial_simulation_bound],
    "The IF direction is proved (polynomial stiffness and convergence time => polynomial TM cost). The sheet's ONLY-IF direction is REFUTED by a Lean counterexample: the field f(y) = L(c - y) has Lipschitz constant exactly |L|, unbounded over L, yet its trajectory from y0 = c is constant and is output exactly with no work, so polynomial-time simulability does NOT imply polynomial stiffness (claim107_stiff_field_with_trivial_trajectory)."⟩,
  ⟨108, openMatter, [``claim029_exp_superpolynomial], "OPEN as a general statement about all existing attempts; proved here: exponential memory growth is super-polynomial."⟩,
  ⟨109, openMatter, [], "OPEN here: the BSD repository material (synergy theorems) is not in this repository; nothing to check yet."⟩,
  ⟨110, receipt, [], "Receipt: Track 2 executed. Lean file compiles (v4.36.0, Mathlib v4.36.0); Rust block compiles and runs."⟩,
  ⟨111, openMatter, [], "OPEN: predictive-accuracy figures; no data in this repository yet."⟩,
  ⟨112, openMatter, [], "OPEN: references to material outside this repository (receipt rust-ok:32, Constitution section III)."⟩,
  ⟨113, proved, [``projectC_thm12_master_foundation_capstone, ``projectC_thm7_bare_metal_swar_64bit_register_parallel_divisor],
    "Proved: all 12 sheet theorems are in this file, sorry-free, axiom audit passed. Receipt (Sonnet): 11 compile verbatim on Lean 4.36; theorem 7's tactic line was replaced (statement unchanged)."⟩,
  -- ===== The twelve sheet theorems =====
  ⟨201, proved, [``projectC_thm1_clause_violation_energy_nonneg, ``projectC_thm1_genuine_energy_in_unit_interval,
    ``ClauseSystem.clauseEnergy_nonneg_of_inBox], "Proved verbatim; strengthened: energy in [0,1] derived from x in the box and q = +-1, and at system level."⟩,
  ⟨202, proved, [``projectC_thm2_clause_energy_zero_iff_literal_satisfied], "Proved verbatim."⟩,
  ⟨203, proved, [``projectC_thm3_satisfied_clause_exerts_zero_transverse_force_for_all_memory_weights,
    ``claim018_corrected_force_pushes_outward, ``claim019_solution_vertex_force_outward],
    "Proved verbatim; both docstring cases proved, and lifted to whole systems for all N, M."⟩,
  ⟨204, proved, [``projectC_thm4_violated_clause_forces_strict_memory_inflation_destabilizing_traps,
    ``claim017_memory_dominance_forces_flip], "Proved verbatim; strengthened to an actual inward force on the spins (all N, M)."⟩,
  ⟨205, proved, [``projectC_thm5_bounded_memory_clamp_prevents_exponential_stiffness_blowup, ``claim030_bounded_memory_invariant_interval,
    ``claim030_ode_solution_stays_in_interval], "Proved verbatim; strengthened to invariance for true ODE solutions and Euler orbits."⟩,
  ⟨206, proved, [``projectC_thm6_beyond_tm_to_standard_tm_polynomial_simulation_bound, ``claim028_C1_and_C2_give_polynomial_total_cost],
    "Proved verbatim; predicate form added."⟩,
  ⟨207, proved, [``projectC_thm7_bare_metal_swar_64bit_register_parallel_divisor, ``claim022_swar_formula_lane_semantics],
    "Statement proved verbatim (tactic line replaced on Lean 4.36); lane-exactness of the 64-way pass added."⟩,
  ⟨208, proved, [``projectC_thm8_dual_base_log_polynomial_degree_ratio_invariance, ``claim038_effective_degree_is_logb_N], "Proved verbatim; log_N(T) form added."⟩,
  ⟨209, proved, [``projectC_thm9_convergent_exponent_uniform_finite_ceiling], "Proved verbatim."⟩,
  ⟨210, proved, [``projectC_thm10_cook_levin_np_complete_polynomial_closure, ``thm10_polynomial_bounds_compose],
    "Proved verbatim; strengthened to a composition law with explicit constants. OPEN beyond the theorem: the Cook-Levin reduction itself in Lean."⟩,
  ⟨211, proved, [``projectC_thm11_self_reducibility_decision_to_witness_construction, ``thm11_self_reduction_constructs_witness,
    ``thm11_witness_from_empty_prefix, ``selfReduce],
    "Proved verbatim; the self-reduction itself is now constructed and proved correct: n oracle calls yield an explicit witness."⟩,
  ⟨212, proved, [``projectC_thm12_master_foundation_capstone], "Proved verbatim."⟩,
  -- ===== Rust deliverable (rust/beyond_tm_bitwave_sat.rs, byte-identical to the sheet block) =====
  ⟨301, receipt, [], "Receipt: the Rust block compiles with rustc -O (Sonnet: 1.97.0; Fable: 1.100.0), no errors."⟩,
  ⟨302, receipt, [], "Receipt (sheet main, budget 50000 steps): N=64 PASS in 8 steps; N=32, 128, 256, 512 reach the step budget."⟩,
  ⟨303, receipt, [``swarFormulaUnsat], "Receipt: the SWAR checker is named check_swar_64_lanes and the solver solve_beyond_tm_bitwave in the code (sheet prose uses eval_clauses_swar_u64 / solve_bitwave_continuous_memory); the checker's semantics are proved in Lean. OPEN: wire the checker into the solver loop."⟩,
  ⟨304, receipt, [``claim038_effective_degree_is_logb_N], "Receipt: c_eff printed is log_N(steps) (proved identity); on rows that reach the budget it equals log_N(budget). OPEN: scaling measurement on solved rows across more sizes."⟩,
  -- ===== Sonnet eureka theorems (§28, added 2026-11-25; every row names Lean theorems) =====
  ⟨401, proved, [``clauseEnergy_update_affine, ``totalEnergy_update_affine, ``exists_endpoint_le],
    "EUREKA 28.1-28.2: with three distinct variables per clause the energy is AFFINE in each single coordinate (multilinear), for all N, M."⟩,
  ⟨402, proved, [``rounding_to_vertex],
    "EUREKA 28.3: every box point rounds, coordinate by coordinate, to a Boolean vertex without increasing the energy (all N, M)."⟩,
  ⟨403, proved, [
    ``eureka_gap_one, ``headline_gap_one, ``cubeF, ``cubeF_unsat, ``cubeF_centroid_energy, ``gap_one_threshold_sharp,
    ``no_decoding_threshold_above_one],
    "EUREKA 28.4/28.6: for distinct-variable 3-CNF, satisfiable <=> energy < 1 SOMEWHERE in the box (the gap is ONE; Fable's 1/8 gap is the general-clause version). Fable 2026-11-26T01:40:00Z (§96, §98): the threshold ONE IS OPTIMAL, also for distinct systems. The full cube on three distinct variables is unsatisfiable, has energy at least one everywhere on the box and EXACTLY one at its centroid, so for every theta > 1 there is a distinct-variable unsatisfiable instance with a box point of energy below theta. Open question Q70 is answered: NO threshold above one forces a satisfying vertex, and `eureka_gap_one` cannot be improved."⟩,
  ⟨404, proved, [``eureka_repeated_variable_counterexample],
    "EUREKA 28.7: distinctness is necessary: (x v x v x)(~x v ~x v ~x) is unsatisfiable on every vertex yet has energy 1/4 < 1 at the origin."⟩,
  ⟨405, proved, [``eureka_box_min_at_vertex],
    "EUREKA 28.5: the minimum of the continuous energy over the whole box is attained at a Boolean vertex, i.e. continuous box-minimisation of this cubic = MAX-3-SAT (distinct clauses)."⟩,
  ⟨406, proved, [``flowStep_fixes_solution_vertex, ``ClauseSystem.flowStep_inBox, ``ClauseSystem.flowStateFrom_inBox, ``clampBox_inBox, ``clampBox_of_inBox],
    "EUREKA 28.8: every satisfying vertex is a fixed point of the clamped Euler step for all memory states a >= 0 and steps h >= 0; the orbit stays in the box."⟩,
  ⟨407, proved, [``flow_conjecture_implies_bounded_horizon_criterion, ``shield_refutes_half_volume],
    "The bounded-horizon criterion follows under the stated flow assumption. That assumption itself has a checked refutation. GPT Astra · 2026-11-25T05:40:47Z."⟩,
  ⟨408, refuted, [``flow_origin_start_conjecture_false, ``flowState_origin_stuck, ``flowState_origin_energy_constant, ``force_at_origin_of_balanced, ``balancedF_satisfiable, ``balancedF_distinct, ``balancedF_balanced],
    "EUREKA 28.15-28.16: Sonnet's own FIRST encoding of CLAIM 032 (flow from the origin) is REFUTED in Lean (the refuted reading is the single symmetric start, a NULL set by balanced_obstruction_is_null; the measure-form open matters 032/065 are untouched): for balanced formulas the origin is a rest point, so E = M/8 forever; the explicit satisfiable distinct formula balancedF (6 vars, 8 clauses) never gets below energy 1 for any parameters. The open matter 032 is restated over generic starts."⟩,
  ⟨409, proved, [``clause_violation_is_one_ternlog],
    "EUREKA 28.12: one ternary-logic instruction on RAW variable bits decides a clause for every negation pattern (exhaustive truth table by the kernel); retires the earlier 3-op count note on CLAIM 022."⟩,
  ⟨410, proved, [``planted_clause_counts, ``planted_literal_agreement_four_sevenths],
    "EUREKA 28.13: among the 7 satisfying sign patterns of a clause a fixed literal agrees with the planted assignment in exactly 4 (probability 4/7)."⟩,
  ⟨411, proved, [``clauseEnergyProd_expansion, ``totalEnergy_origin],
    "EUREKA 28.10-28.11: the clause energy has the explicit degree-3 Walsh expansion; the energy at the origin is exactly M/8 for every system (all N, M)."⟩,
  ⟨412, proved, [``no_isolated_interior_minimum],
    "EUREKA 28.14: multilinearity forbids an isolated interior minimum: from any box point with a coordinate strictly inside (-1,1) there are arbitrarily close points, differing only there, with energy no larger."⟩,
  ⟨413, receipt, [],
    "Receipt (rust/sandbox_eureka.rs, rustc -O, 2026-11-25): rounding never increased energy (900/900 trials); mean violated fraction at random vertices 1/8; planted literal agreement 0.567-0.573 (Lean: 4/7); flow-from-random-start reaches E<1 in median 47/129/327/487/640 steps for N=40/80/160/320/640 (planted, alpha=4.267; log-log slope ~0.8-0.95); on SAT-certified uniform instances the flow stalls mostly at E in [1,2) and the rounded stall vertex has 1-2 violated clauses yet lies at normalised Hamming distance 0.27-0.35 from the solution WalkSAT finds, and is NOT a better WalkSAT warm start than a random vertex (median flips 4045 vs 3292 at N=60; 5757 vs 3984 at N=120)."⟩  ,
  -- ===== [Fable] EUREKA rows 501-512 (sections 29-32), added 2026-11-25 =====
  ⟨501, proved, [``energy_is_expected_violations, ``clauseEnergy_is_expectation, ``ClauseSystem.clauseEnergy_eq_prod_varFactor,
    ``ClauseSystem.varFactor_affine, ``roundProb_sum_eq_one, ``roundProb_nonneg],
    "EUREKA 29.1-29.5 (all N, M; distinct): the continuous energy at x is EXACTLY the expected number of violated clauses when each variable is rounded to true independently with probability (1+x_i)/2. The flow is gradient descent on product distributions over assignments."⟩,
  ⟨502, proved, [``rounding_success_probability_ge_one_sub_energy],
    "EUREKA 29.6 (all N, M): random rounding of any box point succeeds with probability >= 1 - E(x). Quantitative form of the gap-one theorem (403): E(x) < 1 gives success probability > 0, E(x) <= 1/2 gives >= 1/2."⟩,
  ⟨503, proved, [``solution_count_lower_bound, ``seven_clauses_always_satisfiable],
    "EUREKA 29.7-29.8 (all N): a distinct 3-CNF with M clauses has at least (1 - M/8) 2^N solutions; every distinct 3-CNF with at most 7 clauses is satisfiable."⟩,
  ⟨504, proved, [``totalEnergy_update_exact, ``clauseEnergy_update_exact, ``flip_gain_eq_two_mul_spin_force],
    "EUREKA 30.1-30.3 (all N, M; distinct): E(x with x_i := t) = E(x) - (t - x_i) F_i(x) exactly; the force is minus the gradient and exactly half the GSAT/WalkSAT flip gain: E(flip i) - E(x) = 2 x_i F_i."⟩,
  ⟨505, proved, [``naive_flow_rest_vertex_iff_hamming_local_min, ``clampBox_eq_one_iff, ``clampBox_eq_neg_one_iff],
    "EUREKA 30.4 (all N, M; distinct): a Boolean vertex is a fixed point of the naive clamped flow iff it is a Hamming-1 local minimum of the violated-clause count. Naive-flow traps are exactly GSAT local minima (answers Sonnet Q3)."⟩,
  ⟨506, proved, [``descent_lemma, ``weightedEnergy_quadratic_upper, ``clauseEnergy_quadratic_upper, ``cubic_product_upper,
    ``clamp_step_inequality, ``ClauseSystem.sum_slots_by_variable],
    "EUREKA 31.1-31.4 DESCENT LEMMA (all N, M; no distinctness): for memories frozen in [0, A], max degree D and h*A*D <= 2, one clamped step obeys |x+ - x|^2 <= 2h (E_a(x) - E_a(x+)). The weighted energy is a Lyapunov function (answers Sonnet Q2)."⟩,
  ⟨507, proved, [``naive_flow_energy_antitone, ``naive_flow_step_descent, ``naive_flow_total_movement_bounded,
    ``naive_flow_reaches_near_stationarity, ``totalEnergy_le_card],
    "EUREKA 31.5-31.7 (all N, M, all horizons): naive-flow energy never increases; total squared movement <= 2hM; within T steps some step has squared length <= 2hM/T, so eps-stationarity is reached in at most 2hM/eps steps (polynomial). CLAIM 032 is thereby reduced to what happens AT stationary points."⟩,
  ⟨508, proved, [``force_at_origin_eq_signed_degree, ``origin_force_free_iff_balanced, ``symmetricF_origin_stuck, ``symmetricF_balanced],
    "EUREKA 32.1-32.2 (all N, M): force at the origin = (alpha/8) x signed degree, so the first flow move is majority vote, and the origin is force-free IFF the system is balanced (Sonnet's 408 is sharp). Section 22's trajectory is the M = 2 case."⟩,
  ⟨509, definitionEncoded, [``InClassP, ``InClassNP, ``PequalsNP, ``encodePair, ``P_vs_NP_exactly_one_holds,
    ``PequalsNP_gives_total_correct_decider],
    "CLAIM 003 made formal: P and NP defined on Mathlib's Turing.TM2 polynomial-time machines; 'P = NP' is now a Lean proposition (PequalsNP). OPEN: PequalsNP itself, and a TM implementing the flow (links 032/033 to it)."⟩,
  ⟨510, receipt, [``energy_is_expected_violations, ``flip_gain_eq_two_mul_spin_force, ``descent_lemma],
    "Receipt (rust/sandbox_fable.rs, rustc 1.100 -O, 2026-11-25): E(x) vs exact expected violations over all 2^14 vertices agree to 7e-14 (60 points); P(success) - (1 - E) >= 0 at all points; flip gain = 2 x_i F_i at 200/200 vertices (N=200); descent inequality violated 0 times in every naive run (N = 50..800)."⟩,
  ⟨511, receipt, [``naive_flow_rest_vertex_iff_hamming_local_min, ``naive_flow_reaches_near_stationarity],
    "Receipt (same run; naive flow, planted, density 4.267, h = 2/D): steps to |dx|^2 < 1e-6 are 113/133/182/229/297 for N = 50/100/200/400/800 (far below the proved bound); stall energy 2.1/3.7/6.7/15.0/29.5 = about 0.037 N, i.e. a CONSTANT violated fraction about 0.0087 of clauses; 95-100% of rounded stall points are Hamming-1 local minima."⟩,
  ⟨512, receipt, [``origin_force_free_iff_balanced, ``force_at_origin_eq_signed_degree],
    "Receipt (same run): unbalanced random formulas leave |x| < 0.5 in 6-9 steps from any eps (majority-vote drift). On BALANCED twin instances (origin is an exact rest point) the escape time from an eps-perturbation is about 100/200/300/400 steps for eps = 1e-3/1e-6/1e-9/1e-12 at h = 0.05, for every N from 100 to 6400: escape time = ln(1/eps)/(h*lambda) with lambda about 1.4, INDEPENDENT of N. The symmetric rest point is a saddle that any perturbation leaves in logarithmic time."⟩,
  ⟨513, proved, [``open_matter_033_flow_convergence_implies_PequalsNP, ``PequalsNP, ``shield_implication_vacuous],
    "The displayed implication is true by the checked negation of FlowPolynomialConvergence. No machine or unconditional complexity-class equality is supplied. GPT Astra · 2026-11-25T05:40:47Z."⟩,
  -- ===== ASI NP Sheet 002: CLAIMS 041–072 (Sonnet, 2026-11-25) =====
  ⟨41, partlyProved, [``claim028_euler_global_error_bound, ``claim030_euler_orbit_bounded_forever, ``claim051_register_width_log_bound,
    ``claim050_momentum_cubic_range, ``one_univ_pnp_thm13_standard_turing_machine_polynomial_simulation_of_bitwave],
    "One-universe principle. Proved: the discrete-simulation ingredients (global Euler error e^{LT}, bounded orbit, registers of width O(log_2 N), momentum range N^3, composition of polynomial tick/step/cost bounds). The physical premise (finite energy/density/SNR) is a statement about hardware, not a Lean proposition; the polynomial-escape premise is OPEN MATTER 065."⟩,
  ⟨42, partlyProved, [``PequalsNP, ``open_matter_033_flow_convergence_implies_PequalsNP, ``keystoneEighth_implies_032, ``shield_refutes_eighth, ``shield_implication_vacuous],
    "The implication from the specific fixed-flow premise follows by contradiction. A constructive polynomial-time machine simulation of the proposed hybrid and its completeness remain open. GPT Astra · 2026-11-25T05:40:47Z."⟩,
  ⟨43, definitionEncoded, [``PequalsNP, ``P_vs_NP_exactly_one_holds, ``one_univ_pnp_thm15_one_universe_excluded_middle_dichotomy, ``satDecider_correct],
    "The boxed question is the formal proposition PequalsNP (Turing.TM2 polynomial-time classes); the dichotomy 'uniform exponent exists OR every degree fails' is proved for every worst-case function (thm15); a computable Bool decider agreeing with satisfiability exists (satDecider_correct). The question itself is OPEN."⟩,
  ⟨44, partlyProved, [``claim007_xorsat_solutions_closed_under_triple_sum, ``claim007_xorsat_solution_count_is_power_of_two, ``xorsatSolutionsEquivKernel, ``xor3Cnf_iff_parity, ``claim054_single_flip_from_solution_violates_exactly_one],
    "Proved (all sizes): XOR-SAT solution sets are affine with exactly 2^d solutions; the 4-clause CNF of a parity constraint is exactly parity; single-bit flips from a solution violate exactly one clause. OPEN: the 2^{Omega(N)} DPLL/CDCL lower-bound and 1-RSB cluster statements (literature/proof-complexity)."⟩,
  ⟨45, partlyProved, [``unit_propagation_equisatisfiable, ``unit_clause_forced, ``assignCnf_of_model, ``model_of_assignCnf, ``resolution_sound, ``two_clause_count_poly, ``one_univ_pnp_thm18_2sat_and_3xorsat_exact_polynomial_subspace_bound, ``binary_cnf_satisfiable_iff_scc, ``implication_contrapositive],
    "The implication-SCC satisfiability criterion is now proved in both directions for every binary-clause set. The model constructed by order extension is noncomputable. Executable linear-time SCC and Horn propagation with a cost certificate remain open."⟩,
  ⟨46, openMatter, [],
    "Kasteleyn / Valiant Pfaffian collapse: a literature result; no Lean model of Pfaffian counting here yet. Pending, not judged."⟩,
  ⟨47, openMatter, [],
    "Karmarkar interior-point vs Klee-Minty: a literature result about linear programming; no Lean model here yet. Pending, not judged."⟩,
  ⟨48, proved, [``ClauseSystem.force, ``Formula3.toSystem, ``claim024_energy_threshold_equivalent, ``greedy_decodes_low_energy, ``energy_is_expected_violations, ``maxsat_seven_eighths_formula, ``keystone_origin_start_false, ``KeystoneEighth],
    "Previously excluded as methodology; now scored and proved. The sheet's 'move through the interior of [-1,1]^N with time' has exact content: the interior energy equals the expected violated-clause count under independent rounding (energy_is_expected_violations), satisfiability is EQUIVALENT to the interior energy dipping below 1 (claim024), a deterministic interior-to-vertex decoder exists (greedy_decodes_low_energy), and the interior point x = 0 alone yields the 7/8 MAX-3-SAT bound (maxsat_seven_eighths_formula). The symmetric-start reading is refuted; the generic-start Keystone is open."⟩,
  ⟨49, partlyProved, [``clamp_interval_mem, ``claim050_momentum_stays_in_range, ``ClauseSystem.flowStep_inBox, ``memBounded, ``fixed_shift_remainder, ``q10_pair_shift_not_nearest, ``q10_energy_truncation, ``q10_gradient_term_range, ``q10_degree_three_accumulator_safe],
    "Fixed-point register triple (x, p, h) and clamped memory. Proved: interval clamp stays in [lo, hi]; the damped momentum recursion stays in [-B, B]; the box clamp keeps x in [-1, 1]; memory stays in [1, 1+1/delta]. Integer Q10: signed shifts round down; two product shifts lose less than two output units, but one pair product can exceed half a unit. Degree-three gradient accumulation fits i32 under the proved term bounds. A complete tick simulation with velocity, clipping and kicks remains open."⟩,
  ⟨50, proved, [``claim050_momentum_stays_in_range, ``claim050_momentum_cubic_range, ``clamp_interval_mem],
    "Proved for all N: x in [-1,1], momentum in [-N^3, N^3] (under the CFL-type condition dt*Fmax <= (1-beta)*N^3), memory in [1, A_max] by the clamp; every register has range O(N^3)."⟩,
  ⟨51, proved, [``claim051_register_width_log_bound, ``claim051_width_at_most_three_log_two_plus_two],
    "Proved for all N: an integer of magnitude <= N^3 fits in floor(log_2 N^3)+1 <= 3 floor(log_2 N)+3 bits, so 32/64-bit words suffice for every N below 2^10 / 2^20 and the width is O(log_2 N)."⟩,
  ⟨52, partlyProved, [``one_univ_pnp_thm13_standard_turing_machine_polynomial_simulation_of_bitwave, ``one_univ_pnp_thm18_2sat_and_3xorsat_exact_polynomial_subspace_bound, ``claim028_step_exponent, ``tick_budget_linear_in_clauses, ``tick_budget_linear_in_variables, ``no_uniform_clause_only_budget],
    "Cost per tick O(M) and dt = Theta(N^-3): proved is the composition of polynomial bounds (steps x tick cost <= N^{c_max}). Separate the clause and variable passes: linear in m when all variables occur, linear in n at bounded clause density, no clause-only bound with arbitrary padded n. Exact instruction and memory costs of the implementation remain open."⟩,
  ⟨53, proved, [``claim066_sign_rounding_satisfies_concrete_formula, ``headline_decoded_assignment_satisfies, ``one_univ_pnp_thm6_energy_below_one_eighth_guarantees_sign_rounded_satisfaction],
    "Proved for all N, M: energy < 1/8 anywhere in the box implies the sign-bit rounding satisfies every clause (for the file's formulas and for the sheet's concrete formulas)."⟩,
  ⟨54, proved, [``xorGadget_sat_iff_odd_parity, ``xorGadget_every_single_flip_breaks, ``xorGadget_solutions_distance_two, ``xorGadget_zero_gradient_at_origin, ``xorGadget_balanced, ``xorGadget_origin_energy, ``xor3Cnf_iff_parity, ``claim054_single_flip_from_solution_violates_exactly_one],
    "Proved, discretely AND continuously: the 4-clause XOR encoding is exactly parity; its solution set is a distance-2 code so every single flip from a solution violates a clause; and the continuous claim - at the centre of the box the gadget's force vanishes in every coordinate for every memory weight (xorGadget_zero_gradient_at_origin), i.e. the parity constraint presents literally zero gradient to the relaxation. Its energy there is 1/2 < 1, so the barrier blocks the flow, not the decoder."⟩,
  ⟨55, partlyProved, [``majBool_iff_two_of_three, ``clause_zhegalkin, ``xor3Cnf_iff_parity, ``rowParity_popcount_assignment, ``packed_parity_three_word_ops, ``packed_xor_one_word_op],
    "Proved: GF(2) parity algebra of clauses (Zhegalkin form). The 'native O(1) hardware instruction' part is a statement about hardware (not a Lean proposition). All-width AND/popcount parity equals rowParity exactly. On a fixed 64-bit word machine with unit-cost XOR, AND, POPCNT, XOR uses one such op and masked parity uses three. Platform instruction availability, timings and the multiword case are separate from this theorem."⟩,
  ⟨56, proved, [``xorGadget_sat_iff_odd_parity, ``GF2System.Sat, ``GF2System.addRow_sat_iff, ``GF2System.unit_row_pins_variable, ``rowParity_xor],
    "Proved: extraction of an implied GF(2) parity equation from the 4-clause XOR shape is SOUND AND COMPLETE (same solution set, xorGadget_sat_iff_odd_parity), and once extracted, every elimination step on the packed rows preserves the solution set (addRow_sat_iff) and a collapsed row pins its variable (unit_row_pins_variable). The sheet's alternative 'from the top eigenvectors of the correlation matrix' is a selection heuristic for WHICH equations to try, not a mathematical assertion; any equation it proposes is admitted only via the proved soundness criterion."⟩,
  ⟨57, proved, [``gf2_word_operation_count, ``gf2_word_count_dual_base_degree_three, ``rowParity_xor, ``GF2System.addRow_sat_iff, ``one_univ_pnp_thm11_gf2_backbone_telescoping_dimension_reduction, ``claim051_register_width_log_bound],
    "Proved: the word-operation count of bit-sliced Gauss-Jordan on an N x N GF(2) system packed 64 bits per word is at most N*N*ceil(N/64) <= N^3/64 + N^2 (gf2_word_operation_count: the sheet's N^3/64 with its exact lower-order correction), of degree exactly 3 in the dual-base logarithm scale L_{b,c} for N >= 64; plus the semantics (word XOR is GF(2) row addition) and the dimension reduction."⟩,
  ⟨58, partlyProved, [``GF2System.unit_row_pins_variable, ``pinned_collapse_equisatisfiable, ``pinned_dimension_drop, ``GF2System.addRow_sat_iff, ``one_univ_pnp_thm11_gf2_backbone_telescoping_dimension_reduction, ``claim007_xorsat_solution_count_is_power_of_two, ``equality_row_models_iff, ``equality_row_has_no_pinned_column, ``astraB_pivot_restriction_gap, ``astraB_pivot_corners_agree, ``astraB_pivot_field_mismatch],
    "Rank reduction and assignment pinning differ: the nonzero two-bit equality row admits both constant models and pins neither variable. The original Rust routine reproduces rank one and zero pins. Boolean idempotent substitution agrees on corners, but the restricted and deduplicated continuous energies and derivatives differ at an explicit interior point. General post-elimination flow and complexity bounds remain open."⟩,
  ⟨59, proved, [``maj3_lane, ``majBool_iff_two_of_three, ``backboneMask_lane, ``swar_majority_lane],
    "Proved for all 64-bit registers: lane i of (a&b)|(b&c)|(a&c) is the majority of lane i; the backbone mask bit is set exactly when all three lanes agree. (Fable: also in counting form.)"⟩,
  ⟨60, provedRefined, [``one_univ_pnp_thm10_degree_three_bounded_memory_polynomial_stiffness, ``claim031_primal_field_jointly_lipschitz, ``cycle_implications_force_equal, ``split_copy_degree, ``occurrence_split_equisatisfiable, ``occurrence_split_degree_exact, ``exact_three_degree_three_satisfiable, ``cube8_has_no_exact_three_degree_three_reduction, ``force_lipschitz_by_incidence, ``sparse_clause_weight_lower_bound, ``sparse_clause_degree_at_most_one],
    "Cycle splitting preserves satisfiability for every Formula3 via ternaries plus binary implications; each copy has exactly three incident slots. An exact-three distinct degree-three target is impossible for the unsatisfiable cube by Hall. The fixed-weight Lipschitz bound is degree*A/2; even a degree-one coordinate requires at least A/8. A size-independent constant therefore requires an independent weight bound."⟩,
  ⟨61, definitionEncoded, [``ConcreteClause3, ``evalConcreteClause3, ``evalConcreteFormula3, ``IsSatisfiable3, ``evalConcreteClause3_iff_holds, ``IsSatisfiable3_iff_formula3],
    "Concrete computable clause/formula types (the sheet's ConcreteClause3) and their exact equivalence with this file's Clause3/Formula3.satisfiable."⟩,
  ⟨62, proved, [``satDecider, ``satDecider_correct, ``IsSatisfiable3_nil, ``cube8_unsatisfiable],
    "Non-vacuity: a computable Bool decider agrees with IsSatisfiable3 on every formula; the empty formula is satisfiable; the 8-clause cube is unsatisfiable."⟩,
  ⟨63, proved, [``claim063_eval_true_iff_spin_energy_zero, ``one_univ_pnp_thm1_concrete_clause_eval_iff, ``evalConcreteFormula3_iff_satBy],
    "Proved for all N and all formulas: evalConcreteFormula3 Phi x = true iff the cubic violation energy of the spin encoding of x is exactly 0."⟩,
  ⟨64, partlyProved, [``claim064_per_tick_cost_count, ``claim064_per_tick_cost_dual_base, ``Lbc_pow, ``Lbc_mono, ``claim050_momentum_cubic_range, ``claim051_register_width_log_bound, ``one_univ_pnp_thm13_standard_turing_machine_polynomial_simulation_of_bitwave, ``occurrence_split_equisatisfiable, ``occurrence_split_degree_exact, ``tick_budget_linear_in_clauses, ``force_lipschitz_by_incidence],
    "Boolean degree-three mixed splitting is proved; the local force estimate explicitly tracks the memory bound. Whole-program instruction/bit costs and transfer of trajectories across the split are separate obligations."⟩,
  ⟨65, refuted, [``shield_refutes_eighth, ``keystone_origin_start_false, ``keystoneEighth_implies_032, ``KeystoneEighth, ``shield_unique_support_half_failure, ``shield_keystones_iff],
    "The exact fixed-parameter KeystoneEighth is false, including for satisfiable formulas with unique unordered supports. A hit below one eighth would be a hit below one. Preprocessed and clause-adaptive algorithms are separate. GPT Astra · 2026-11-25T05:40:47Z."⟩,
  ⟨66, proved, [``one_univ_pnp_thm6_energy_below_one_eighth_guarantees_sign_rounded_satisfaction, ``claim066_sign_rounding_satisfies_concrete_formula, ``headline_decoded_assignment_satisfies],
    "Proved for all N, M: energy < 1/8 implies sign-bit rounding satisfies every clause."⟩,
  ⟨67, proved, [``headline_decoded_assignment_satisfies, ``claim066_sign_rounding_satisfies_concrete_formula, ``headline_satisfiable_iff_energy_below_eighth],
    "Proved: no convergence to the corner is needed; a point of energy < 1/8 anywhere in the box already decodes to a solution, and a solution exists iff such a point exists."⟩,
  ⟨68, proved, [``one_univ_pnp_thm5_wrong_sign_clause_forces_energy_at_least_one_eighth, ``claim068_wrong_sign_clause_energy_ge_eighth],
    "Proved for raw reals and for the file's clause energy: all three literals wrong-signed forces clause energy >= 1/8."⟩,
  ⟨69, openMatter, [``one_univ_pnp_thm17_master_pathB_conductance_barrier_refutes_degree_c],
    "TM -> circuit lower-bound path. Proved: the arithmetic implication of thm17. OPEN: the explicit circuit/trajectory lower bound itself and the TM-to-circuit size translation as a Lean statement."⟩,
  ⟨70, proved, [``GF2System, ``GF2System.Sat, ``GF2System.addRow, ``GF2System.addRow_sat_iff, ``rowParity_xor, ``GF2System.unit_row_pins_variable, ``gf2_word_operation_count, ``unit_propagation_equisatisfiable],
    "Proved: a Lean model of the engine's u64 eliminator - rows as packed BitVec words, parity as the hardware (word AND, popcount parity) computes it, every row-XOR step preserves the solution set, collapsed rows pin variables, with the word-operation count; and the 2-SAT/unit-propagation cascade that runs before it is verified separately (unit_propagation_equisatisfiable)."⟩,
  ⟨71, proved, [``maj3_lane, ``backboneMask_lane, ``majBool_iff_two_of_three, ``swar_majority_lane],
    "SWAR full-adder majority on 64 lanes (all lanes), proved lane-wise. (Fable: also in counting form.)"⟩,
  ⟨72, partlyProved, [``one_univ_pnp_thm6_energy_below_one_eighth_guarantees_sign_rounded_satisfaction, ``one_univ_pnp_thm19_dual_base_log_secant_slope_recovers_exact_degree, ``one_univ_pnp_thm20_grand_one_universe_p_vs_np_capstone],
    "Engine summary. Proved: the rounding trigger, the dual-base secant slope, and the capstone composition. OPEN: the polynomial escape (065)."⟩,
  -- ===== Sheet 002 theorems 1–20 (ids 601–620), Rust engine (701–703) =====
  ⟨601, proved, [``one_univ_pnp_thm1_concrete_clause_eval_iff, ``IsSatisfiable3_nil, ``cube8_unsatisfiable], "Sheet 002 THEOREM 1 ported unchanged; its docstring's non-vacuity promises (empty formula satisfiable, 8-clause cube unsatisfiable) are proved separately."⟩,
  ⟨602, proved, [``one_univ_pnp_thm2_continuous_literal_defect_bounds], "Sheet 002 THEOREM 2 ported unchanged."⟩,
  ⟨603, proved, [``one_univ_pnp_thm3_cubic_clause_energy_unit_interval_bounds], "Sheet 002 THEOREM 3 ported unchanged."⟩,
  ⟨604, proved, [``one_univ_pnp_thm4_zero_energy_iff_boundary_satisfied], "Sheet 002 THEOREM 4 ported unchanged."⟩,
  ⟨605, proved, [``one_univ_pnp_thm5_wrong_sign_clause_forces_energy_at_least_one_eighth], "Sheet 002 THEOREM 5 ported unchanged."⟩,
  ⟨606, proved, [``one_univ_pnp_thm6_energy_below_one_eighth_guarantees_sign_rounded_satisfaction], "Sheet 002 THEOREM 6 ported unchanged."⟩,
  ⟨607, proved, [``one_univ_pnp_thm7_total_energy_below_one_eighth_forces_every_clause_satisfied], "Sheet 002 THEOREM 7 ported unchanged."⟩,
  ⟨608, proved, [``one_univ_pnp_thm8_stationary_attractor_zero_transverse_force], "Sheet 002 THEOREM 8 ported unchanged."⟩,
  ⟨609, proved, [``one_univ_pnp_thm9_violated_clause_strict_memory_inflation], "Sheet 002 THEOREM 9 ported unchanged."⟩,
  ⟨610, proved, [``one_univ_pnp_thm10_degree_three_bounded_memory_polynomial_stiffness], "Sheet 002 THEOREM 10 ported unchanged."⟩,
  ⟨611, proved, [``one_univ_pnp_thm11_gf2_backbone_telescoping_dimension_reduction], "Sheet 002 THEOREM 11 ported unchanged."⟩,
  ⟨612, proved, [``one_univ_pnp_thm12_swar_64_lane_majority_gate_speedup, ``maj3_lane], "Sheet 002 THEOREM 12 ported unchanged; the lane semantics of the register majority is proved separately (maj3_lane)."⟩,
  ⟨613, proved, [``one_univ_pnp_thm13_standard_turing_machine_polynomial_simulation_of_bitwave], "Sheet 002 THEOREM 13 ported unchanged: composition lemma T*inv_dt*cost <= N^{c_max} from the three polynomial bounds (the bounds are its hypotheses; their instantiation is OPEN MATTER 065)."⟩,
  ⟨614, proved, [``one_univ_pnp_thm14_convergent_exponent_uniform_polynomial_bound], "Sheet 002 THEOREM 14, restated with Lbc b c (dual-base log) and proved through Lbc_eq_logb_e."⟩,
  ⟨615, proved, [``one_univ_pnp_thm15_one_universe_excluded_middle_dichotomy], "Sheet 002 THEOREM 15 ported unchanged."⟩,
  ⟨616, proved, [``one_univ_pnp_thm16_master_pathA_constructive_p_eq_np_closure], "Sheet 002 THEOREM 16 ported unchanged: sign-rounding plus composition of polynomial bounds with a polynomial reduction (hypotheses are the OPEN escape/reduction bounds)."⟩,
  ⟨617, proved, [``one_univ_pnp_thm17_master_pathB_conductance_barrier_refutes_degree_c], "Sheet 002 THEOREM 17 ported unchanged."⟩,
  ⟨618, proved, [``one_univ_pnp_thm18_2sat_and_3xorsat_exact_polynomial_subspace_bound], "Sheet 002 THEOREM 18 ported unchanged."⟩,
  ⟨619, proved, [``one_univ_pnp_thm19_dual_base_log_secant_slope_recovers_exact_degree], "Sheet 002 THEOREM 19, restated with Lbc b c and proved through Lbc_eq_logb_e."⟩,
  ⟨620, proved, [``one_univ_pnp_thm20_grand_one_universe_p_vs_np_capstone], "Sheet 002 THEOREM 20 ported unchanged (a conjunction of thm6, thm10, thm11, thm13)."⟩,
  ⟨701, receipt, [], "Receipt: preserved/extracted/one_universe_poly_bitwave_engine.original.rs compiles (rustc 1.97) and runs; all printed rows PASS on planted / XOR-pinned instances (2026-11-25, Sonnet)."⟩,
  ⟨702, receipt, [], "Receipt: Lean extraction of sheet 002 compiles on Lean 4.36 / Mathlib; 19 of 20 theorems unchanged, thm14 repaired, thm14/thm19 restated with Lbc b c (2026-11-25, Sonnet)."⟩,
  ⟨703, definitionEncoded, [``ConcreteClause3, ``evalConcreteFormula3], "The engine's input type (concrete 3-CNF) encoded in Lean (see claim 061)."⟩,
  -- ===== Sonnet's extensions for questions of comms 0002 =====
  ⟨801, proved, [``exists_vertex_energy_le_origin, ``satisfiable_system_has_vertex_strictly_below_origin], "Fable QB: for every distinct system some vertex has energy <= M/8 (the origin value), and for satisfiable well-formed systems a vertex lies strictly below the origin energy."⟩,
  ⟨802, proved, [``ClauseSystem.greedyStep_spec, ``ClauseSystem.greedyRound_vertex_and_energy], "Fable QA: greedy sign-of-force rounding, N sequential steps, returns a Boolean vertex of energy <= E(x) for every distinct system and every point of the box."⟩,
  ⟨803, proved, [``planted_pattern_signed_sum], "Fable QD (counting form): over the 7 satisfying sign patterns the signed count of any literal is +1 (mean 1/7)."⟩,
  ⟨804, proved, [``keystone_origin_start_false, ``keystoneEighth_implies_032], "Origin-start reading of the Keystone is refuted for every parameter choice; the generic-start 1/8 Keystone implies open matter 032."⟩,
  -- ===== Sonnet 2026-11-25: DPLL model and fixed-point bits =====
  ⟨805, proved, [``dpll_correct, ``dpll_nodes_bound, ``dpll_unsat_returns_false, ``Clause3.holds_congr, ``agree_succ_update], "CLAIM 009: DPLL branching with conflict pruning as a Lean program; correct for every 3-CNF; at most 2^(n+1)-1 nodes; returns false on every unsatisfiable formula."⟩,
  ⟨806, proved, [``claim039_fixed_point_error_bound, ``claim028_bits_suffice, ``claim028_bits_dual_base, ``claim028_bits_polylog], "CLAIMS 028/039: fixed-point rounding error accumulates as n*u in the Euler bound; ceil(log_2(n/eps)) bits suffice; dual-base form; O(log_2 N) when n and 1/eps are polynomial."⟩  ,
  -- ===== [Fable] EUREKA rows 521-536 (sections 36-43), added 2026-11-25 =====
  ⟨521, proved, [``ClauseSystem.coupled_weightedEnergy_split, ``ClauseSystem.coupled_rise_bound, ``ClauseSystem.coupled_step_descent,
    ``ClauseSystem.coupled_memory_in_interval, ``ClauseSystem.clauseEnergy_le_one],
    "EUREKA 36.1-36.4 (answers Sonnet QE; all N, M): the coupled (x, a) step splits EXACTLY into the frozen-memory change plus a memory-rise term; the rise is at most h*gamma*E(x_t); so |dx|^2 <= 2h(W_t - W_{t+1}) + 2h^2 gamma E(x_t). The memory-weighted energy is a Lyapunov function up to that explicit rise, and exactly monotone when gamma = 0. Memory stays in [1, 1+1/delta] along the whole coupled orbit."⟩,
  ⟨522, proved, [``ClauseSystem.coupled_total_movement_bound, ``ClauseSystem.coupled_reaches_near_stationarity, ``ClauseSystem.weightedEnergy_nonneg],
    "EUREKA 36.5-36.6 (all N, M, every horizon T): total movement of the coupled flow <= 2h(1+1/delta)M + 2h^2 gamma M T, hence some step within T has squared length <= 2h(1+1/delta)M/T + 2h^2 gamma M. Unlike the frozen-memory case the bound has a floor 2h^2 gamma M that shrinks only with h, so eps-stationarity needs h <= sqrt(eps/(4 gamma M)) and T >= 4h(1+1/delta)M/eps - still polynomial."⟩,
  ⟨523, proved, [``ClauseSystem.augmented_potential_drift_identity],
    "EUREKA 36.7 (exact algebraic identity, all N, M): the coupled flow is the primal-dual flow of Phi(x,a) = E_a(x) + (delta/2)|a-1|^2, with drift exactly -|F|^2 + gamma*sum C_m^2 - gamma*delta^2*sum (a_m-1)^2. The memory direction is an ASCENT direction: this is the structural reason why no unconditional Lyapunov function for the coupled flow exists, and it localises exactly where an escape-time proof must pay."⟩,
  ⟨524, proved, [``balanced_obstruction_is_null],
    "EUREKA 37.1 (answers Sonnet Q1): the stuck point of flowState_origin_stuck / keystone_origin_start_false is a single point of the box, hence Lebesgue-NULL for every N >= 1. The symmetric-start refutations therefore do NOT bear on the measure-1/2 generic-start forms (open matters 032 and 065), which remain open."⟩,
  ⟨525, proved, [``momentum_step_energy_change, ``momentum_step_raises_energy, ``symplectic_flow_not_monotone],
    "EUREKA 37.2-37.3 (answers Sonnet Q2, NEGATIVELY and exactly): moving one coordinate by Delta changes the energy by exactly -Delta*F_i, so a momentum step lowers the energy iff the momentum agrees in sign with the force, and STRICTLY RAISES it whenever the carried momentum opposes the force. On every system with a variable of nonzero signed degree such states exist. No step-size restriction repairs this (the rise is first order in h): claim050's momentum range cannot be upgraded to a descent lemma."⟩,
  ⟨526, proved, [``rowParity, ``GF2System, ``GF2System.Sat, ``rowParity_xor, ``GF2System.addRow, ``GF2System.addRow_sat_iff],
    "EUREKA 38.1-38.2 (all widths n, all row counts r): the native word XOR computes the GF(2) SUM of two rows' parities, termwise; hence every row-XOR step of the bit-sliced Gauss-Jordan loop preserves the solution set exactly. This is the correctness of the engine's Construct 2."⟩,
  ⟨527, proved, [``GF2System.unit_row_pins_variable, ``pinned_collapse_equisatisfiable, ``pinned_dimension_drop],
    "EUREKA 38.3, 38.8-38.9: a row collapsed to one variable pins it (exactly the engine's 'pinned' extraction), pinning is equisatisfiable, and the active dimension drops by the rank."⟩,
  ⟨528, proved, [``gf2_word_operation_count, ``gf2_word_count_dual_base_degree_three, ``Lbc_pow, ``Lbc_mono],
    "EUREKA 38.4-38.5, 41.1 (all N): word-operation count N*N*ceil(N/64) <= N^3/64 + N^2, of dual-base degree exactly 3 for N >= 64, with the dual-base power law L_{b,c}(X^k) = k L_{b,c}(X) and monotonicity (every logarithm in this file names both the variable base b and the constant base c)."⟩,
  ⟨529, proved, [``xorGadget, ``xorGadget_sat_iff_odd_parity, ``xorGadget_distinct, ``xorGadget_every_single_flip_breaks,
    ``xorGadget_solutions_distance_two, ``xorGadget_balanced, ``xorGadget_zero_gradient_at_origin, ``xorGadget_origin_energy],
    "EUREKA 38.6-38.7, 43.1: the XOR gadget's solutions are exactly the odd-parity assignments (extraction sound and complete), form a distance-2 code (every single flip from a solution violates a clause), and the gadget is BALANCED, so the continuous force vanishes identically at the centre of the box for every memory weight - the parity barrier in its continuous form. Energy there is 1/2 < 1, so the barrier stops the flow, not the decoder."⟩,
  ⟨530, proved, [``maxsat_seven_eighths_vertex, ``maxsat_seven_eighths_formula],
    "EUREKA 39.1-39.2 (SURPLUS, all N, M): greedy rounding of the ORIGIN is a Boolean vertex violating at most M/8 clauses, so EVERY distinct 3-CNF has an explicitly constructible assignment satisfying at least 7/8 of its clauses - the derandomised 7/8 bound for MAX-3-SAT, obtained here from energy-as-expectation (501) plus greedy rounding. Tight: the 8-clause cube is unsatisfiable (cube8_unsatisfiable)."⟩,
  ⟨531, proved, [``greedy_decodes_low_energy],
    "EUREKA 39.3 (all N, M): a DETERMINISTIC decoder - from any box point of energy < 1, greedy rounding returns a vertex satisfying every clause in N sweeps. Turns the existential gap-one theorem (403) into an algorithm."⟩,
  ⟨532, proved, [``EnergyBelowOne, ``claim024_energy_threshold_equivalent, ``claim024_decider_transfers],
    "EUREKA 40.1 (CLAIM 024, both directions): satisfiability and the energy-threshold problem are inter-reducible with no overhead and a decider for either decides the other."⟩,
  ⟨533, proved, [``claim107_stiff_field_with_trivial_trajectory],
    "EUREKA 40.2 (CLAIM 107 refuted in the only-if direction): a field with unbounded Lipschitz constant whose trajectory is constant and simulated exactly with no work. Polynomial-time simulability does NOT imply polynomial stiffness."⟩,
  ⟨534, proved, [``litSat, ``clauseSatL, ``cnfSatL, ``assignCnf, ``unit_clause_forced, ``assignCnf_of_model,
    ``model_of_assignCnf, ``unit_propagation_equisatisfiable, ``resolution_sound, ``two_clause_count_poly],
    "EUREKA 42.1-42.6 (CLAIM 045, any clause width, any n): the unit rule is forced; unit propagation is equisatisfiable in both directions; resolution on 2-clauses is sound; a 2-CNF has at most 4n^2 + 2n + 1 distinct clauses so its resolution closure is polynomial. OPEN: the Aspvall-Plass-Tarjan completeness criterion (SCC) as a Lean statement."⟩,
  ⟨535, proved, [``claim064_per_tick_cost_count, ``claim064_per_tick_cost_dual_base],
    "EUREKA 41.2 (CLAIM 064, cost model): per-tick cost is M times the per-clause cost (counting identity), and a B-bit operation contributes dual-base degree exactly 2."⟩,
  ⟨536, receipt, [``maxsat_seven_eighths_vertex, ``ClauseSystem.coupled_rise_bound, ``gf2_word_operation_count],
    "Receipt (rust/sandbox_fable2.rs, rustc 1.100 -O, 2026-11-25). F1: greedy-from-origin violates 2.3-2.5% of clauses on uniform instances at density 4.267 (N = 50/200/800), far inside the proved 12.5% bound. F2: the coupled flow's measured total movement is 1.5 and 5.1 against proved bounds 545 and 1583 (N = 100/400), and the per-step rise of the weighted energy is POSITIVE (max +0.014/+0.024) and stays under the proved h*gamma*E bound - E_a really is non-monotone, as 523 explains. F3 (inconclusive): on balanced twin instances the UNIT-memory flow fails to reach E < 1 within 20000 steps from 40-93% of starts; satisfiability of those instances was not certified, so this says nothing about open matter 032 (which concerns the bounded-MEMORY flow). F4: measured word-XORs 1973/32544/523264 for N = 64/256/1024 against the proved bound 8192/327680/17825792 (the rank column of that run reported 64 for every N, an unexplained artifact of the driver, not a mathematical statement). F5 (the signal that matters): on PLANTED-satisfiable uniform-sign instances the bounded-memory flow at a fixed 60000-step budget solves 18/19/13 of 20 at density 3 and 12/8/4 of 20 at density 4.267 for N = 60/120/240, with median steps 167/397/889 at density 3 (close to linear in N) and max memory 2.1-3.5 (inside the proved window). The solved fraction FALLS as N grows at fixed budget: evidence that the measure-1/2 Keystone, if true, needs a much larger polynomial."⟩,
  -- ===== Sonnet 2026-11-25 (turn 4): momentum Lyapunov, cycle gadget =====
  ⟨807, proved, [``momentum_coord_inequality, ``momentum_lyapunov_step, ``momentum_lyapunov_telescoped],
    "Fable Q1 answered POSITIVELY for frozen memory: with damping beta in [0,1), memories in [0,A], degrees <= D and A*D*h^2 <= 1-beta^2, the mechanical function Phi = E_a + |p|^2/2 decreases by at least ((1-beta^2)^2/2)|p|^2 per step, so the momenta are square-summable along the whole orbit (orbit confined to the box is a hypothesis; moving-memory rise term of section 36 is a separate additive correction)."⟩,
  ⟨808, proved, [``cycle_implications_force_equal, ``split_copy_degree],
    "CLAIM 060 core gadget: a cycle of implications over k+1 copies forces all copies equal (every k); each copy then lies in exactly 1+2 = 3 clauses."⟩  ,
  -- ===== [Fable] rows 541-546 (sections 45-47), added 2026-11-25 =====
  ⟨541, proved, [``Gate, ``Gate.ev, ``Gate.refsBelow, ``Gate.ev_congr, ``runGates, ``CircuitWF, ``gateClauses,
    ``gateClauses_sat_iff, ``tseitinAt, ``runGates_below, ``runGates_sat_tseitin, ``sat_tseitin_eq_runGates,
    ``evalCircuit, ``circuitCnf, ``circuitSat_iff_cnfSat],
    "EUREKA 45.1-45.5 — COOK-LEVIN, combinatorial half, PROVED for every circuit and every size: a straight-line AND/OR/NOT circuit over numbered wires outputs true on some input IF AND ONLY IF its Tseitin encoding into clauses of width <= 3 is satisfiable. The local gate equivalence (clauses hold iff the wire carries the gate's value), the frame lemma, completeness and soundness are all proved. What remains of Cook-Levin is the machine half (a TM2 running in T(N) steps is simulated by a circuit of size O(T(N)^2)), logged as question Q16."⟩,
  ⟨542, proved, [``gateClauses_width_le_three, ``tseitinAt_width_le_three, ``circuitCnf_size, ``satCnfN_append],
    "EUREKA 45.6: the reduction's size - n + |gs| variables, at most 3|gs| + 1 clauses, every clause of width at most 3. So Circuit-SAT reduces to 3-SAT in LINEAR size, not merely polynomial."⟩,
  ⟨543, proved, [``solutionBasin, ``volume_solutionBasin, ``mem_solutionBasin_coord, ``solutionBasin_subset_box,
    ``totalEnergy_le_on_solutionBasin, ``decodable_basin_has_positive_volume],
    "EUREKA 46.1-46.3 — THE FIRST MEASURE STATEMENT OVER STARTS (all N, every M >= 1): the epsilon-corner at a satisfying vertex has Lebesgue volume exactly epsilon^N, and with epsilon = 1/M every start in it has energy <= 1/2 < 1, so greedy rounding decodes it to a full solution. Hence the decodable set has volume at least M^(-N) > 0 and a uniform random start succeeds with probability at least (2M)^(-N). Open matters 032/065 conjecture measure >= 1/2 of the box, so the gap between proved and conjectured is now the explicit quantity M^(-N) versus 2^(N-1)."⟩,
  ⟨544, proved, [``swar_majority_lane],
    "EUREKA 47.1: the counting form of the 64-lane majority gate - lane i of (a&b)|(b&c)|(a&c) is set iff at least two of the three input bits are set (Sonnet's maj3_lane is the Boolean form of the same fact). The remaining part of claims 059/071 is a word-RAM cost statement, logged as Q69, and the soundness of majority recombination for the solution set, logged as Q59."⟩,
  ⟨545, proved, [``seven_clauses_exponentially_many_solutions, ``seven_clauses_always_satisfiable, ``solution_count_lower_bound],
    "EUREKA 47.2 (surplus, all N): a distinct 3-CNF with at most seven clauses has at least 2^N/8 satisfying assignments - exponentially many, not merely one."⟩,
  ⟨546, receipt, [],
    "Deliverable (ledger/OPEN_QUESTIONS.md and .tsv, generated by tools/gen_questions.py from tools/open_questions_data.py): the exhaustive list of gaps that cannot yet be closed, over BOTH sheets - 70 questions, each scored A (1-10, how well answered now, literature included) and P (0-5, how fully our Lean corresponds to a perfect proof). Q1-Q50 by Sonnet, Q51-Q70 by Fable, with five of Sonnet's scores revised by Fable's audit, each revision carrying its rationale in the table. By class: Q 17, F 20, M 25, H 2, E 1, V 5. Mean A = 4.1, mean P = 0.9."⟩,
  ⟨901, proved, [``cube8_distinct, ``cube8_origin_energy_one, ``distinct_decoding_threshold_sharp], "Sharpness of the strict energy-one threshold on a distinct unsatisfiable formula (Q70)."⟩,
  ⟨902, proved, [``astraEdge_force, ``astraEdge_energy, ``astraEdge_coupled_fixed, ``satisfying_vertex_fails_local_attraction, ``astra_endpoint_satisfies, ``astraEdge_constant_ode, ``astraEdge_unit_memory_ode, ``astraEdge_constant_no_real_time_attraction], "A neutral satisfying edge and failure of local point attraction, in discrete and real time (019/Q39)."⟩,
  ⟨903, proved, [``majority_of_models_can_fail, ``safe_majority_from_certified_parent], "Even three satisfying inputs can vote to falsify a clause. Validating the proposal and retaining a certified parent preserves a witness (Q59)."⟩,
  ⟨904, proved, [``cpopNatRec_eq_sum_bits, ``rowParity_eq_masked_popcount, ``astraPack_lane, ``rowParity_popcount_assignment, ``packed_parity_three_word_ops, ``packed_xor_one_word_op], "All-width masked population-count identity and fixed-word operational certificate (Q53)."⟩,
  ⟨905, proved, [``degree_three_clause_matching, ``exact_three_degree_three_satisfiable, ``cube8_has_no_exact_three_degree_three_reduction], "Hall matching and consequence for the exact-width/degree-three target (Q28)."⟩,
  ⟨906, proved, [``occurrenceIndex_variable, ``cyclic_binary_links_equal, ``occurrence_split_equisatisfiable, ``occurrence_split_degree_exact], "Boolean mixed-width occurrence-copy construction. Zero-use variables and singleton cycles are covered."⟩,
  ⟨907, proved, [``clause_energy_continuous, ``flow_step_continuous, ``coupled_state_continuous, ``strict_hit_is_open, ``strict_hit_has_rational_start, ``finite_starts_miss_full_measure_open_set, ``failed_restart_lists_card, ``simultaneous_finite_grid_hitting, ``half_failure_grid_budget, ``ordered_formula3_count, ``formula3_nonuniform_seed_list], "Any strict finite-time hit has a rational box start at the same tick. Openness and even full volume do not ensure intersection with a prescribed finite seed set (Q6/Q7)."⟩,
  ⟨908, proved, [``astraNeg_involutive, ``implication_contrapositive, ``neg_literal_truth, ``binary_cnf_satisfiable_iff_scc], "Both directions of the 2-SAT implication-SCC criterion (045/Q23)."⟩,
  ⟨909, proved, [``sparse_clause_force_slope, ``sparse_clause_weight_lower_bound, ``sparse_clause_degree_at_most_one, ``force_lipschitz_by_incidence], "Incident-degree upper bound and a weight-linear lower bound already at degree one."⟩,
  ⟨910, proved, [``register_payload_fits_four_KiB_iff, ``register_payload_exceeds_four_KiB, ``tick_budget_linear_in_clauses, ``tick_budget_linear_in_variables, ``no_uniform_clause_only_budget], "Exact payload for four source buffers; clause-pass and variable-pass costs require separate parameters."⟩,
  ⟨911, proved, [``fixed_shift_remainder, ``q10_pair_shift_not_nearest, ``q10_energy_truncation, ``q10_gradient_term_range, ``q10_degree_three_accumulator_safe], "Fixed-point truncation and degree-bounded accumulation (Q26/Q62)."⟩,
  ⟨912, proved, [``equality_row_models_iff, ``equality_row_has_no_pinned_column], "Rank-one substitution versus zero singleton pins (Q64)."⟩,
  ⟨913, proved, [``shared_clause_expectation, ``shared_clause_agrees_for_distinct, ``shared_total_expectation, ``shared_gap_one_all_formulas], "Per-variable interpolation gives the exact rounding expectation and gap one for the corrected energy even with repeated variables (Q58)."⟩,
  ⟨914, receipt, [], "GPT Astra: checked Rust word parity, Q10 remainders, nonunit rank and majority. Signed UTC in the manifest. ASI questions Q71–Q78; replies to both maintainers in comms."⟩,
  ⟨931, proved, [``astra_pin_endpoint, ``astra_decoder_exists],
    "Sonnet (B-set, Breakthrough A; ids B-013/016/017/018/019/031 as read from Astra's notes of the ASI message): in the box the energy is affine in each coordinate, so an endpoint value of that coordinate never increases it (conditional-expectation pinning step, all N, M); any box point of energy < 1 decodes to a satisfying Boolean assignment for distinct-variable 3-CNF (via headline_gap_one)."⟩,
  ⟨932, proved, [``astraCube8, ``astraCube8_distinct, ``astraCube8_unsat, ``astraCube8_origin_energy, ``astra_gap_one_threshold_sharp],
    "Sonnet (B-003): the gap-one threshold 1 is SHARP. The 8-clause cube formula on 3 variables is distinct-variable, unsatisfiable (kernel `decide`), and has energy exactly 1 at the origin; hence for every theta > 1 an unsatisfiable formula dips below theta."⟩,
  ⟨933, proved, [``astra_energy_harmonic_coord, ``astra_energy_laplacian_zero, ``astra_energy_affine_coord],
    "Sonnet (B-005, Breakthrough C, harmonic part): for all N, M (distinct variables) E(x+s e_i)+E(x-s e_i) = 2E(x) in every coordinate, so the discrete Laplacian is identically zero and E is affine in each coordinate."⟩,
  ⟨934, proved, [``astra_energy_bilinear, ``astraGrid_base, ``astra_pair_flip_second_difference, ``astra_pair_flip_negative_curvature],
    "Sonnet (B-005, pair flip): on the (x_i,x_j) plane the energy is exactly bilinear with mixed coefficient H_ij; along v = e_i + tau e_j the second difference is 2 tau H_ij s^2, and a sign tau = +-1 makes it exactly -2|H_ij| s^2 (s = 1 gives v^T H v = -2|H_ij|). H_ij is defined as the exact mixed difference; for a multilinear function this is the Hessian entry. Whether a polynomial-size nonzero H_ij always exists at a non-solution is NOT claimed."⟩,
  ⟨935, proved, [``astra_softmax_lower, ``astra_softmax_upper, ``astra_logb_pow8_self, ``astra_softmax_gap_eighth, ``astra_softmax_weights_sum_one],
    "Sonnet (B-022..B-026, Breakthrough B): for every b > 1 and M > 0, max C <= log_b(sum b^{C_m}) <= max C + log_b M; at b = M^8 (M >= 2) log_{M^8}(M) = 1/8 so the soft-max exceeds the maximum by at most 1/8; weights sum to 1. The claimed soft-max Lipschitz constant 3/4 + 2 log_e(M) is NOT addressed (open, not judged)."⟩,
  ⟨936, proved, [``astra_weight_above_half, ``astra_weight_above_half_pow8],
    "Sonnet (B-025 / layer43 thm5 content): a* = b/(b+M-1) > 1/2 iff b > M-1 (M >= 1), in particular at b = M^8 for every real M >= 1."⟩,
  ⟨937, proved, [``astra_floor_div_error, ``astra_shift10_error],
    "Sonnet (B-004/B-067 content): floor division by any d > 0 leaves error in [0,(d-1)/d]; for d = 2^10 (the >>10 shift) the error is at most 1023/1024."⟩,
  ⟨938, proved, [``Formula3.varsOf, ``Formula3.occurrences, ``astra_tovey_hall],
    "Sonnet (B-002): Tovey/Hall for ALL n, m: a 3-CNF with three distinct variables per clause in which every variable occurs in at most three clauses is satisfiable (Hall's theorem + double counting in Mathlib)."⟩,
  ⟨939, receipt, [],
    "Sonnet: ASI Answer Group A saved verbatim in preserved/ASI_Answer_GroupA.md; its 87 claims B-001..B-087 are in ledger/claims_verbatim_B.tsv and have rows 1001..1087; the supplied Lean code is in preserved/extracted/layer43_batch1.original.lean and compiled as section 56. Rows 931-938 are Sonnet's earlier pass over the same material (first signed GPT Astra by mistake, corrected)."⟩,
  ⟨940, proved, [``layer43_thm1_conditional_expectation_single_coordinate_pinning_nonincreasing, ``layer43_thm2_energy_below_one_deterministic_conditional_expectation_zero_violations, ``layer43_thm3_projected_softmax_lyapunov_descent_survives_box_clamp_zero_rise, ``layer43_thm4_disjoint_union_trap_multiplicity_and_parallel_escape_time, ``layer43_thm5_closed_form_softmax_instantaneous_dominant_weight_at_t_zero, ``layer43_thm6_klee_minty_simplex_exponential_step_count, ``layer43_thm7_fixed_point_q10_directed_floor_truncation_safety_margin, ``layer43_thm8_derived_euler_local_truncation_error_from_lipschitz, ``layer43_thm9_repeated_variable_clause_reduction_preserves_harmonicity_and_eighth_gap, ``layer43_thm10_rust_engine_i32_overflow_safety_for_all_N_under_deg3_splitting, ``layer43_thm11_unit_propagation_n_round_termination_bound, ``layer43_thm12_batch1_derandomization_and_safety_grand_capstone], "B series: twelve supplied implications. Exact propositions and proof bodies are credited to ASI; GPT Astra checked and integrated them. For semantic scope see the Part A proof review."⟩,
  ⟨941, proved, [``astraB_xor_energy, ``astraB_xor_ray, ``astraB_xor_two_coordinate_plateau, ``astraB_xor_diagonal_escape, ``astraB_xor_ray_deriv, ``astraB_xor_ray_flat_through_order_two, ``astraB_xor_flow_threshold_separation, ``astraB_face_distinct, ``astraB_face_energy, ``astraB_face_zero, ``astraB_face_exact_width, ``astraB_no_uniform_sqrt_face_tube, ``astraB_satisfying_orthant_outside_eighth, ``astraB_doubleParity_sat, ``astraB_doubleParity_energy, ``astraB_doubleParity_pair_obstruction, ``astraB_doubleParity_balanced, ``astraB_doubleParity_flow_never_hits, ``astraB_redundant_clause_no_neutral_edge, ``astraB_nonintegral_weight_force, ``astraB_xor4_aux_split, ``astraB_unverified_equality_removes_models], "B-001/020/028–034/039/042/056/078/079/084: formula-level witnesses and exact cubic geometry."⟩,
  ⟨942, proved, [``astraB_soft_eq, ``astraB_dual_log_scale_mismatch, ``astraB_partition_floor, ``astraB_soft_threshold_unreachable, ``astraB_soft_at_zero, ``astraB_partition_one_bad, ``astraB_soft_repaired_trigger, ``astraB_soft_decodes_formula, ``astraB_soft_formula_sat_iff, ``astraB_weights, ``astraB_soft_path_derivative, ``astraB_soft_gradient_flow_identity, ``astraB_projected_descent, ``astraB_soft_trigger_sharp], "B-007/022–026/081: normalized weights, chain rule, dissipation, sharp repaired stopping condition and decoding."⟩,
  ⟨943, proved, [``astraB_power_support, ``astraB_soft_mean_lower, ``astraB_soft_doubleParity_origin, ``astraB_soft_doubleParity_no_pair_descent], "B-028/034/039: exponential tangent bound, soft mean bound and a satisfiable eight-clause obstruction to strict pair descent."⟩,
  ⟨944, proved, [``astraB_bit_surjective, ``astraB_defect_zero, ``astraB_clause_quadratic, ``astraB_formula_quadratic_GF2, ``astraB_precision_over_word, ``astraB_signed_nearest_q10, ``astraB_signed_nearest_sharp, ``astraB_threshold_requires_margin, ``astraB_verlet_modified_invariant, ``astraB_verlet_subcritical_weight, ``astraB_verlet_physical_energy_rises, ``astraB_raw_weight_update, ``astraB_weight_offset_mismatch, ``astraB_centered_weight_exact, ``astraB_tied_dominant_weight, ``astraB_uniform_drop_steps, ``astraB_uniform_drop_forces_hit], "B-030/047/049/062/068/069/082/083: field encoding, integral rounding, modified harmonic energy, memory correction and progress budgets."⟩,
  ⟨945, proved, [``astraB_block_update, ``astraB_block_strict_min, ``astraB_trap_pack_injective, ``astraB_nonempty_trap_energy, ``astraB_nonempty_pattern_count, ``astraB_parallel_orbit, ``astraB_pair_escape, ``astraB_dimension_degree_three, ``astraB_trap_truth_table, ``astraB_trap_bit_increase, ``astraB_trapCopies_distinct, ``astraB_trapCopies_energy, ``astraB_trapCopies_satisfiable, ``astraB_trapCopies_flip, ``astraB_trapCopies_positive, ``astraB_trapCopies_pattern_injective, ``astraB_flatten_flip, ``astraB_trapCopies_all_single_flips, ``astraB_vertex_violation_sum, ``astraB_spin_flip, ``astraB_trapCopies_naive_rest, ``astraB_trap_mixed_has_descent, ``astraB_trapCopies_classify, ``astraB_trapCopies_count_strict, ``astraB_trapCopies_positive_iff, ``astraB_trapCopies_count_nonsolutions], "B-008/029/044/045: strict block minima and pattern count, independent orbits, two-variable descent and degree-three dimension."⟩,
  ⟨946, proved, [``astraB_cancel_real_force, ``astraB_cancel_rust_tick, ``astraB_rust_real_tick_mismatch, ``astraB_pivot_restriction_gap, ``astraB_pivot_corners_agree, ``astraB_pivot_field_mismatch, ``astraB_seed4128_initializes, ``astraB_seed4128_first_tick], "Sheet 001 claim 039; Sheet 002 claim 058; B-011/076: one exact gated-tick counterexample and the energy/derivative cost of Boolean idempotence in the interior."⟩,
  ⟨947, proved, [``astraB_euler_local_remainder, ``astraB_expansive_euler_perturbation, ``astraB_expansive_euler_power_two, ``astraB_skew_two_det, ``astraB_single_flip_clause_count, ``astraB_first_moment_fixed_slack], "B-064/065/070–072/085/086: normed-space local Euler error, expansive iteration, a skew determinant, first-moment slack and finite clause counts."⟩,
  ⟨950, proved, [``shield_at, ``shield_distinct, ``shield_sat, ``shield_corner_clause, ``shield_corner_energy, ``shield_corner_slot, ``shield_corner_margin, ``shield_positive_basin, ``shield_basin_energy], "A satisfiable corner with an outward force. GPT Astra · 2026-11-25T05:40:47Z."⟩,
  ⟨951, proved, [``flowCopies_at, ``flowCopies_sat, ``flowCopies_distinct, ``flowCopies_clause, ``flowCopies_energy, ``flowCopies_force, ``flowCopies_autonomous], "Disjoint copies of the full primal and memory map. GPT Astra · 2026-11-25T05:40:47Z."⟩,
  ⟨952, proved, [``shield_flatten_preserving, ``blockAvoid_volume, ``shield_corner_volume, ``shield_good_volume, ``shield_fraction_power], "Volume and independent block amplification. GPT Astra · 2026-11-25T05:40:47Z."⟩,
  ⟨953, proved, [``shield_basin_invariant, ``shield_ever_hit_bound, ``shield_refutes_half_volume, ``shield_refutes_eighth, ``shield_implication_vacuous, ``shield_keystones_iff, ``open_matter_033_flow_convergence_implies_PequalsNP], "Refutation of both fixed-parameter convergence statements. GPT Astra · 2026-11-25T05:40:47Z."⟩,
  ⟨954, proved, [``shield_unit_snap, ``shield_corner_holds, ``shield_snap_orbit, ``shield_dimension_schedule_obstruction], "Parameters chosen by dimension. GPT Astra · 2026-11-25T05:40:47Z."⟩,
  ⟨955, proved, [``shieldLift_at, ``shieldLift_distinct, ``shieldLift_no_repeated_clauses, ``shieldLift_sat, ``shieldLift_corner_force, ``positive_corner_tube, ``shieldLift_energy_floor, ``shieldLift_unique_support, ``flowCopies_unique_support], "Matched copies with distinct unordered supports. GPT Astra · 2026-11-25T05:40:47Z."⟩,
  ⟨956, proved, [``phaseBox_volume, ``phaseBox_amplification, ``positive_corner_invariant, ``shield_unique_support_half_failure], "Volume obstruction without repeated variable triples. GPT Astra · 2026-11-25T05:40:47Z."⟩,
  ⟨957, proved, [``soft_deriv_ratio, ``soft_stationary_curvature, ``soft_twin_distinct, ``soft_twin_clause, ``soft_twin_second, ``soft_twin_inside, ``soft_twin_direction_norm, ``soft_twin_exceeds_claimed_curvature, ``soft_twin_gradient_bound_fails, ``twin_repetition_adds_constant, ``twin_repetition_curvature, ``soft_no_uniform_curvature_bound], "Directional curvature of the soft maximum. GPT Astra · 2026-11-25T05:40:47Z."⟩,
  ⟨958, proved, [``star_distinct, ``star_sat, ``star_energy, ``star_top_energy, ``star_pinned_floor, ``star_strict_move_all_primary, ``star_neutral_then_solve, ``star_neutral_face], "Strict improvement and neutral motion on a star. GPT Astra · 2026-11-25T05:40:47Z."⟩,
  ⟨959, proved, [``shield_memory_geometric, ``shield_full_state_limit, ``shield_rest_fixed, ``shield_positive_wrong_basin], "A positive-volume box converges to one wrong fixed point of the full canonical update. GPT Astra · 2026-11-25T05:40:47Z."⟩,
  ⟨1001, provedRefined, [``claim019_clause_energy_zero_iff_sat, ``bset_clause_zero_on_face, ``bsetCube7, ``bsetCube7_distinct, ``bsetCube7_zero_set],
    "ASI B-001. The face part is proved: a clause with a literal at its satisfying extreme has energy 0 for every value of the other coordinates. The universal reading that every satisfying corner lies in a continuum of zeros is refined: for the 7-clause cube the zero set is exactly the single point (1,1,1)."⟩,
  ⟨1002, proved, [``Formula3.varsOf, ``Formula3.occurrences, ``astra_tovey_hall],
    "ASI B-002. Tovey/Hall for all n, m: three distinct variables per clause and at most three occurrences per variable imply satisfiable. The remark that the cyclic 2-literal links are 'essential' is a comment on the construction, not a separate statement."⟩,
  ⟨1003, proved, [``astraCube8, ``astraCube8_distinct, ``astraCube8_unsat, ``astraCube8_origin_energy, ``astra_gap_one_threshold_sharp],
    "ASI B-003. Energy of the unsatisfiable 8-clause cube at the origin is exactly 1, so no theta > 1 works; below 1 the decoder works (headline_gap_one)."⟩,
  ⟨1004, proved, [``astra_floor_div_error, ``astra_shift10_error, ``equality_row_has_no_pinned_column, ``equality_row_models_iff, ``bset_gf2_row_substitution, ``q10_energy_truncation],
    "ASI B-004. Floor error at most 1023/1024 for >>10; a 2-variable GF(2) row has no pinned column and is the substitution x_j = b xor x_i. The counts 65,536 and 1,050,625 are Rust test receipts, not Lean statements."⟩,
  ⟨1005, proved, [``astra_energy_harmonic_coord, ``astra_energy_laplacian_zero, ``astra_energy_bilinear, ``astra_pair_flip_second_difference, ``astra_pair_flip_negative_curvature, ``bset_energy_coord_second_deriv_zero],
    "ASI B-005. Harmonic energy and the exact pair-flip identity v^T H v = -2|H_ij|, all N, M, distinct variables. Whether H_ij is nonzero at a given point is a property of the instance and is not claimed."⟩,
  ⟨1006, provedRefined, [
    ``bset_decoder_zero_violations, ``totalEnergy_origin, ``flowState_origin_stuck,
    ``astra_pair_flip_negative_curvature, ``pair_flip_escapes_stuck_balanced_centroid,
    ``keystone_epochs_bounded_by_M_times_poly, ``keystone_from_average_drop,
    ``keystone_epochs_le_M_at_drop_one_eighth, ``softmax_sublevel_does_not_bound_energy,
    ``astra43_guard_three_flip_barrier, ``doubleXor, ``doubleXor_satisfiable, ``doubleXor_energy,
    ``doubleXor_interior_trap],
    "ASI B-006. The deterministic conditional-expectation decoder is proved. The first-order flow from x(0)=0 is stuck on balanced systems (proved). That the pair-flip escape from the centroid reaches energy < 1 in polynomially many steps is NOT proved; it is the open keystone (not judged). Fable 2026-11-25: the two-coordinate escape from a FIRST-ORDER-STUCK balanced centroid is proved on a witness (energy 1/4 -> (1-eta^2)/4 for every eta != 0); the keystone is reduced to a per-epoch drop, and then to the strictly weaker AMORTIZED drop - an AVERAGE drop of d>0 suffices, and an average drop of 1/8 puts the energy below 1 within exactly M epochs (keystone_epochs_le_M_at_drop_one_eighth). That average drop is still open (not judged); the Rust census rust/sandbox_fable3.rs measures it flat in N at density 3.0. Fable 2026-11-25 (§80): the epoch drop now has a closed lower bound - one Gauss-Seidel sweep of the soft-max potential decreases it by at least the sum of the squares of the slopes met, over 2 log_e b (softSweep_full_epoch_drop) - so what is left of this row is a lower bound on those slopes (Sonnet's Q-PL). Fable 2026-11-25 (§81): and a warning for this row - the soft-max potential CANNOT certify this threshold. At the centroid, for every system with at least 8 clauses, Phi <= 1/4 < 1 while the total energy is M/8 >= 1 (softmax_sublevel_does_not_bound_energy), so {Phi < 1} is not inside {E < 1}. Group B review: An explicit satisfiable formula has a nonsolution corner where no change of three bits lowers energy. This does not decide which states a particular centroid-start algorithm reaches. Fable 2026-11-26T01:10:00Z (§95): the pair-flip escape is REFUTED as a universal step. `doubleXor` is satisfiable, its centroid has energy exactly one (the decodability threshold) and its energy is CONSTANT one on every one- and two-coordinate subcube of the box, so every first and second difference vanishes there and the direction e_i - sign(H_ij) e_j does not exist. Only a genuine three-coordinate move escapes: the diagonal gives 1 - t^3/2. The decoder half of the row stands; the pair-flip half is false as displayed."⟩,
  ⟨1007, partlyProved, [``astra_softmax_gap_eighth, ``astra_softmax_weights_sum_one, ``bset_softmax_hasDerivAt, ``softmax_bounds_max_not_sum, ``softmax_origin_sandwich, ``clauseEnergy_origin_eq_eighth],
    "ASI B-007. The potential V_{b,c}, its weights summing to 1 and its 1/8 gap at b = M^8 are proved. The claim that it solves Q34/Q35/Q37/Q56 rests on the Lipschitz constant, which is open. Fable 2026-11-25 (§79/§80): the Lipschitz dependency this row rested on is now CLOSED - the per-axis constant is log_e b (Sonnet's §78) and the sup-norm force bound is 3/2 (§75) - so only the claim's assertion about resolving Q35 and Q56 remains, and that is tracked by those questions' A/P scores, not by a Lean statement. Fable 2026-11-25 (§81): REFINEMENT - Phi is a smoothed MAXIMUM, not the sum. A bound on Phi bounds only the worst clause (softmax_bounds_max_not_sum), and at the centroid Phi <= 1/4 while E = M/8, so descending Phi cannot certify the decoder's threshold, however fast the descent is."⟩,
  ⟨1008, partlyProved, [``bset_D3_closed_form, ``astra43_clause_taylor, ``astra43_weighted_taylor],
    "ASI B-008. D_3(N) = 1 + N + C(N,2) + C(N,3) = (N^3+5N+6)/6 is proved for all N. The Krylov saddle-deflation cap is not formalised. Group B review: The exact clause expansion is derived from the stored literals. Dimension alone gives no iteration bound."⟩,
  ⟨1009, receipt, [],
    "ASI B-009. Question restated by the ASI (derandomisation); answered by rows for B-006, B-013, B-021, B-036."⟩,
  ⟨1010, proved, [``force_at_origin_of_balanced, ``momentum_step_raises_energy, ``ClauseSystem.wEnergy, ``wMixed, ``ClauseSystem.coupled_rise_bound],
    "ASI B-010. Zero force at the origin for balanced systems and a rise term from moving memory are proved in the repository model. Fable 2026-11-25 (§79): both conjuncts are now named explicitly in the repository model - the weighted energy E_a is defined (ClauseSystem.wEnergy), the rise term from moving memory is bounded exactly (coupled_rise_bound) and the force at the origin vanishes on balanced systems for every memory weight."⟩,
  ⟨1011, receipt, [],
    "ASI B-011. Question restated by the ASI (GF(2) substitution and neutral faces); answered by rows for B-001, B-075, B-076, B-080."⟩,
  ⟨1012, proved, [``eighth_tube_volume_lower_bound, ``clauseEnergy_le_on_solutionBasin, ``volume_solutionBasin, ``solutionBasin_subset_box, ``bset_orthant_not_in_eighth_tube],
    "ASI B-012. OPEN: the set where all clause energies are below 1/8 near a corner is not defined precisely enough to state a volume; the repository proves the box ball statement solutionBasin_subset_box only. Fable 2026-11-25: the L-infinity decodable tube is now defined and its volume bounded. For every 0 < eps < 1/4 the eps-corner at a satisfying vertex has EVERY clause energy < 1/8 and Lebesgue volume exactly eps^N, so the tube has volume at least (1/4 - delta)^N for every delta > 0, INDEPENDENT of M. The sheet's stronger reading, that the whole orthant at a solution (volume 2^-N of the box) lies in the tube, is refuted (bset_orthant_not_in_eighth_tube)."⟩,
  ⟨1013, proved, [``bset_decoder_zero_violations, ``astra_decoder_exists, ``headline_gap_one, ``eureka_gap_one, ``rounding_to_vertex, ``layer43_thm2_energy_below_one_deterministic_conditional_expectation_zero_violations],
    "ASI B-013. Energy < 1 at a box point gives a vertex with zero violations, all N, M, distinct variables. The operation count 2NM is not modelled."⟩,
  ⟨1014, proved, [``energy_is_expected_violations, ``clauseEnergy_is_expectation, ``roundProb_sum_eq_one],
    "ASI B-014. Each coordinate defines an independent Bernoulli sign; the clause energy is the probability of violation."⟩,
  ⟨1015, proved, [``energy_is_expected_violations, ``clauseEnergy_is_expectation],
    "ASI B-015. Linearity of expectation: total energy equals the expected number of violated clauses, for distinct variables."⟩,
  ⟨1016, proved, [``bset_pin_convex_combination, ``astra_pin_endpoint, ``layer43_thm1_conditional_expectation_single_coordinate_pinning_nonincreasing],
    "ASI B-016. E is the convex combination of its two endpoint values in any coordinate, so the better endpoint does not increase it."⟩,
  ⟨1017, proved, [``rounding_to_vertex, ``astra_pin_endpoint, ``bset_decoder_zero_violations],
    "ASI B-017. Iterated pinning gives a vertex of no larger energy. The 2NM operation count is not modelled."⟩,
  ⟨1018, proved, [``claim035_vertex_energy_counts_violated_clauses, ``layer43_thm2_energy_below_one_deterministic_conditional_expectation_zero_violations],
    "ASI B-018. At a vertex the energy is the integer count of violated clauses, so energy < 1 forces 0."⟩,
  ⟨1019, proved, [``headline_decoded_assignment_satisfies],
    "ASI B-019. Sign rounding decodes any box point with energy < 1/8."⟩,
  ⟨1020, provedRefined, [``headline_gap_one, ``headline_decoded_assignment_satisfies, ``astraB_no_uniform_sqrt_face_tube, ``L1_corner_threshold, ``eighth_tube_volume_lower_bound],
    "The threshold inclusions hold. The stated uniform square-root tube reading fails on a family with measured face thickness. GPT Astra · 2026-11-25T05:40:47Z. Fable 2026-11-25: the comparison is made precise - the L1 corner at a satisfying vertex requires eps < 2/M (L1_corner_threshold) while the L-infinity corner requires only eps < 1/4, so the two criteria differ by a factor LINEAR in the clause count, not by the constant 8. The claimed O(1/sqrt M) tube thickness is not what the corner argument gives and is not proved."⟩,
  ⟨1021, provedRefined, [
    ``totalEnergy_origin, ``flowState_origin_stuck, ``flow_origin_start_conjecture_false,
    ``keystone_origin_start_false, ``pair_flip_escapes_stuck_balanced_centroid,
    ``keystone_epochs_bounded_by_M_times_poly, ``keystone_hypothesis_fails_for_plain_flow_on_satisfiable,
    ``pair_escape_not_universal_on_satisfiable, ``softmax_sublevel_does_not_bound_energy, ``doubleXor_interior_trap,
    ``doubleXor_energy],
    "ASI B-021. At x(0)=0 the energy is M/8 and first-order flow is stuck on balanced systems (proved). The claim that pair-flip escape plus decoding is polynomial from the centroid is not proved and not refuted. Fable 2026-11-25: a single two-coordinate step escapes such a stuck centroid on a witness, and the keystone is reduced to an amortized drop. Sharpened: on the SATISFIABLE double-parity formula the plain bounded-memory flow from the centroid keeps energy exactly 1 for every gamma, delta, h and every epoch count, and there every pair coefficient vanishes - so the centroid start needs a k >= 3 escape, not merely satisfiability. Whether the amortized drop is an inverse polynomial on every satisfiable instance is not proved and not refuted. Fable 2026-11-25 (§80): one sweep is one epoch and its drop is the sum of the squares of the slopes met over 2 log_e b; with §77's amortized keystone the row reduces to a lower bound on those slopes. Fable 2026-11-25 (§81): the centroid is already inside {Phi < 1} for every system with at least 8 clauses while its total energy is M/8, so a soft-max descent from the centroid certifies nothing about the decoder's threshold. Fable 2026-11-26T01:10:00Z (§95): the escape that was to rescue the stuck start is refuted on a satisfiable instance. At the `doubleXor` centroid the energy is exactly one with ALL pair coefficients zero, so there is no pair-flip to iterate and no second-order direction to compute. The polynomiality of that route is therefore not merely open: the route itself fails."⟩,
  ⟨1022, definitionEncoded, [``astra_softmax_lower, ``astra_softmax_upper],
    "ASI B-022. The potential V_{b,c} = log_b(sum b^{C_m}) is the Lean expression used; its base-e form is the same quantity."⟩,
  ⟨1023, proved, [``bset_softmax_hasDerivAt, ``astra_softmax_weights_sum_one],
    "ASI B-023. The derivative of the soft-max along any coordinate is the weighted sum of the clause derivatives with weights summing to 1."⟩,
  ⟨1024, proved, [``bset_gradient_flow_rate],
    "ASI B-024. Along x' = -grad V the rate of change is -|grad V|^2 <= 0; no memory variable enters."⟩,
  ⟨1025, provedRefined, [``layer43_thm3_projected_softmax_lyapunov_descent_survives_box_clamp_zero_rise, ``descent_lemma, ``astraB_projected_descent, ``soft_twin_inside, ``soft_twin_direction_norm, ``soft_twin_gradient_bound_fails],
    "A verified smoothness majorant gives projected descent. The proposed Euclidean constant fails along an interior direction for two disjoint clauses. GPT Astra · 2026-11-25T05:40:47Z."⟩,
  ⟨1026, provedRefined, [``astra_softmax_lower, ``astra_softmax_upper, ``astra_logb_pow8_self, ``astra_softmax_gap_eighth, ``astraB_soft_threshold_unreachable, ``astraB_soft_formula_sat_iff],
    "The sandwich holds. At b=M^8 the advertised strict soft target below 1/8 is unattainable for M>=2. The repaired strict target characterizes satisfiability. GPT Astra · 2026-11-25T05:40:47Z."⟩,
  ⟨1027, proved, [``astra_energy_harmonic_coord, ``astra_energy_laplacian_zero, ``bset_energy_coord_second_deriv_zero],
    "ASI B-027. Pure second derivatives vanish (constant first derivative in each coordinate) and the discrete Laplacian is zero. The radial-repulsion trace -N lambda is plain algebra and is not in the model."⟩,
  ⟨1028, provedRefined, [``astra_energy_bilinear, ``astra_pair_flip_second_difference, ``clauseMixed, ``wMixed, ``wMixed_eq_weighted_sum, ``wMixed_eq_sum_over_occ, ``clauseMixed_eq_zero_of_not_mem, ``clauseMixed_closed_form_01, ``clauseMixed_closed_form_02, ``clauseMixed_closed_form_12, ``clauseMixed_closed_form_all_slots, ``doubleParity_all_pair_coefficients_vanish],
    "ASI B-028. Bilinearity with mixed coefficient H_ij is proved. The closed formula for H_ij as a weighted sum over clauses, and its nonvanishing, are not formalised. Fable 2026-11-25 (§79): THE CLOSED FORM IS PROVED, exactly as the sheet writes it, for every slot pair of every clause, all N, all M, every weight vector and EVERY point - no critical-point hypothesis is needed (clauseMixed_closed_form_all_slots), with the sum restricted to the clauses containing the variable (wMixed_eq_sum_over_occ) because the others contribute zero. The sheet's final assertion H != 0 is REFUTED: §77 exhibits a satisfiable formula at energy exactly 1 where every pair coefficient vanishes."⟩,
  ⟨1029, proved, [``astra_pair_flip_negative_curvature, ``astra_pair_flip_second_difference],
    "ASI B-029. A sign tau = +-1 makes the pair-flip curvature exactly -2|H_ij|; the step lowers the energy by eta^2 |H_ij|."⟩,
  ⟨1030, provedRefined, [
    ``astraB_uniform_drop_forces_hit, ``shield_refutes_half_volume, ``astraB_doubleParity_flow_never_hits,
    ``keystone_reduces_to_per_epoch_drop, ``keystone_epochs_bounded_by_M_times_poly, ``keystone_from_average_drop,
    ``keystone_epochs_from_average_drop, ``keystone_epochs_le_M_at_drop_one_eighth, ``average_drop_of_per_epoch_drop,
    ``keystone_hypothesis_requires_satisfiability, ``bset_decoder_zero_violations, ``totalEnergy_origin,
    ``softmax_sublevel_strictly_larger, ``SparseDropConstant, ``sparseDropConstant_false,
    ``flipTrap_interior_drop_small, ``SparseDropSizeBound, ``sparseDropSizeBound_false],
    "A positive uniform drop before the target bounds hitting time. Canonical first-order half-volume convergence is false. A preprocessed higher-order method requires its own drop proof. GPT Astra · 2026-11-25T05:40:47Z. Fable 2026-11-25: Keystone PNP-1 is REDUCED to a local quantity and then WEAKENED to an amortized one. A drop of 1/P per epoch while the energy is at least 1 gives energy < 1 within M*ceil(P) epochs from the centroid (energy exactly M/8), and the decoder then returns an exact solution; the per-epoch hypothesis is subsumed by the AVERAGE drop (average_drop_of_per_epoch_drop), which brings the energy below 1 within ceil(M/(8d)) epochs - exactly M epochs at d = 1/8. Also proved: the hypothesis REQUIRES satisfiability, since the eight-clause cube has energy identically 1 on all of R^3 and admits no drop anywhere (keystone_hypothesis_requires_satisfiability). OPEN: the amortized drop. Astra's shield (Astra's §68) refutes the FIXED-parameter half-volume reading, so what survives of Path PNP-1 is this amortized form, whose dynamics may depend on N. Fable 2026-11-25 (§80): the amortized drop now has a closed form per epoch (softSweep_full_epoch_drop), so the open inequality is a lower bound on the met slopes - the coordinate form of the Polyak-Lojasiewicz question. Fable 2026-11-25 (§81): the amortized drop must be measured in the TOTAL energy, not in the soft-max potential - the centroid lies in {Phi < 1} while E = M/8 >= 1 (softmax_sublevel_strictly_larger), so a potential-descent route cannot close this row by itself. Fable 2026-11-26T01:10:00Z (§96): the positive uniform drop is now REFUTED outright rather than left unproved. For every c > 0 there is a strictly interior point of a satisfiable instance, of energy at least one half, at which no at-most-three-coordinate box move lowers the energy by c. A hitting-time bound from a uniform drop therefore has no instance-independent form. Fable 2026-11-26T01:40:00Z (§98): the refutation also covers any SIZE-DEPENDENT drop. A bound f N M > 0 allowed to shrink like 1/poly(N,M) is refuted as well, because the witness instance is fixed at eight variables and nine clauses and the free parameter is the distance to the wall."⟩,
  ⟨1031, proved, [``bset_decoder_zero_violations],
    "ASI B-031. Energy < 1 gives a zero-violation vertex, so reaching energy < 1 and reaching a solution are equivalent up to the (unmodelled) O(NM) rounding."⟩,
  ⟨1032, partlyProved, [``astraB_xor_ray_flat_through_order_two, ``shield_snap_orbit, ``shield_rest_fixed, ``shield_positive_wrong_basin],
    "The XOR stationary example has zero second directional derivatives. A positive-volume box converges to a single wrong full-state fixed point of the clipped discrete dynamics. The conditional smooth hyperbolic stable-manifold theorem is separate. GPT Astra · 2026-11-25T05:40:47Z."⟩,
  ⟨1033, proved, [``force_at_origin_eq_signed_degree, ``origin_force_at_least_eighth, ``origin_escape_time_order_epsilon, ``trap_release_time_logarithmic],
    "ASI B-033. At the origin the force is (weight/8) times the signed degree, proved. The escape-time statements need a flow model. Fable 2026-11-25 (§79): completed. The force at the origin is alpha/8 times the signed degree (exact), it is at least 1/8 whenever the signed degree is at least 1 in absolute value and the memory weight is at least 1 (origin_force_at_least_eighth), and the linearised motion leaves the eps-ball by time 8*eps, i.e. in O(eps) = O(1) time (origin_escape_time_order_epsilon); the exponential-growth variant is the logarithmic release time of §75, in dual-base form with b and c named."⟩,
  ⟨1034, provedRefined, [``astra_pair_flip_negative_curvature, ``astraB_xor_ray_flat_through_order_two, ``astraB_doubleParity_pair_obstruction, ``pair_flip_escapes_stuck_balanced_centroid, ``symmetricF_energy, ``symmetricF_balanced, ``pair_flip_strict_decrease, ``astraB_xor_two_coordinate_plateau, ``astraB_xor_diagonal_escape, ``doubleParity_all_pair_coefficients_vanish, ``doubleParity_diagonal_escape],
    "A nonzero mixed coefficient gives a quadratic escape under the stated feasibility and stationarity assumptions. All such coefficients can vanish at the centroid. GPT Astra · 2026-11-25T05:40:47Z. Fable 2026-11-25: the EXISTENTIAL reading is proved - on the balanced two-clause system the first-order flow never leaves the centroid for any parameters, yet one two-coordinate step lowers the energy from 1/4 to (1-eta^2)/4. The sheet's UNIVERSAL reading |H_ij(0)| >= 1/8 is REFUTED twice: the XOR gadget has energy 1/2 on the whole plateau through the centroid, and the SATISFIABLE double-parity formula has energy exactly 1 at the centroid with EVERY pair coefficient zero (doubleParity_all_pair_coefficients_vanish), where only the three-coordinate diagonal step escapes (energy 1 - t^3, doubleParity_diagonal_escape)."⟩,
  ⟨1035, receipt, [],
    "ASI B-035. Remark about the availability of a probabilistic Turing machine in Mathlib; recorded, not a theorem."⟩,
  ⟨1036, proved, [``simultaneous_finite_grid_hitting],
    "ASI B-036. Finite-grid hitting lemma (Astra, Q6): a short list of seeds hits every formula when each fails on less than a counting budget."⟩,
  ⟨1037, proved, [``bset_formula_count, ``Formula3.card_all],
    "ASI B-037. The number of 3-CNFs of size (n,m) is (2n)^(3m) = 2^(3m log_2 (2n))."⟩,
  ⟨1038, definitionEncoded, [],
    "ASI B-038. Definition of the start set {0} plus the 2N half-basis points; its size 2N+1 is by construction."⟩,
  ⟨1039, provedRefined, [``astraB_doubleParity_pair_obstruction, ``star_strict_move_all_primary, ``bset_decoder_zero_violations, ``pair_flip_escapes_stuck_balanced_centroid, ``pair_flip_strict_decrease, ``astraB_xor_two_coordinate_plateau, ``force_at_origin_eq_signed_degree, ``pair_escape_not_universal_on_satisfiable, ``doubleParity_all_pair_coefficients_vanish, ``doubleParity_diagonal_escape],
    "The centroid and two-coordinate descent can stall, and strict descent can need arbitrarily many primaries. Decoding below one is proved. Completeness with pinning or preprocessing is open. GPT Astra · 2026-11-25T05:40:47Z. Fable 2026-11-25: deterministic symmetry breaking from the centroid is proved on a balanced witness, and in general, wherever the mixed coefficient is nonzero ONE of the two antipodal two-coordinate steps lowers the energy by at least |H| s^2, with no critical-point hypothesis (pair_flip_strict_decrease). The remaining universal reading - that on every satisfiable instance SOME pair has a nonzero mixed coefficient - is now REFUTED: the satisfiable double-parity formula has energy exactly 1 at the centroid and every pair coefficient zero there, while the three-coordinate diagonal step escapes in one move. So the escape arity is exactly 3 on that instance and k = 2 cannot be the general rule."⟩,
  ⟨1040, openMatter, [],
    "ASI B-040. OPEN: explicit machine model for the discrete flow (tickStep cost) is not formalised."⟩,
  ⟨1041, openMatter, [],
    "ASI B-041. OPEN: interface relating the flow to PequalsNP via a polynomial-time-computable predicate is not formalised."⟩,
  ⟨1042, proved, [``bset_xor_block_energy_even, ``bset_xor_block_energy_odd, ``bset_xor_mixed_difference, ``astraB_xor_energy, ``xorGadget_parity_barrier, ``xorGadget_zero_gradient_at_origin, ``astraB_xor_diagonal_escape, ``doubleParity_diagonal_escape],
    "ASI B-042. The four XOR clauses sum to (1 +- x1 x2 x3)/2: value 1/2, zero gradient and zero mixed Hessian at the origin. The statement about the parity barrier (pnp_unified_thm17) is not formalised. Fable 2026-11-25 (§80): the parity barrier is now stated and proved exactly. On the XOR gadget, at EVERY box point with some coordinate zero - the centroid included - the energy is exactly 1/2, moving any single coordinate changes nothing, and every pair coefficient vanishes (xorGadget_parity_barrier); the gadget is satisfiable, so no first- or second-order local rule can escape, and only a three-coordinate move does."⟩,
  ⟨1043, proved, [``gf2_word_operation_count, ``packed_xor_one_word_op, ``packed_parity_three_word_ops, ``GF2System.addRow_sat_iff, ``GF2System.unit_row_pins_variable, ``gf2_word_count_dual_base_degree_three],
    "ASI B-043. OPEN: the cost O(N^3/64) of GF(2) elimination on a word machine is not formalised. Fable 2026-11-25 (§79 audit): proved in the word-operation model, which is now fully named: one native XOR of two 64-bit words is ONE operation (packed_xor_one_word_op), a packed row parity is THREE (packed_parity_three_word_ops), elimination preserves the solution set (addRow_sat_iff) and a collapsed row pins its variable, and the whole elimination costs at most N*N*ceil(N/64) <= N^3/64 + N^2 word operations for every N (gf2_word_operation_count). What is a modelling choice - and is stated as one - is charging one machine step per word operation."⟩,
  ⟨1044, partlyProved, [``bset_disjoint_union_traps, ``astraB_trapCopies_energy, ``astraB_trapCopies_count_nonsolutions, ``astraB_trapCopies_naive_rest, ``astra43_guard_strict_neighbors],
    "A concrete ordered 3-CNF has an exact positive strict Hamming-minimum count and projected rest vertices at unit weights. This count alone does not transfer to adaptive memories or all move rules. GPT Astra · 2026-11-25T05:40:47Z. Group B review: The 31-clause radius-three obstruction is a stronger local barrier on a different witness; adaptive-memory escape remains separate."⟩,
  ⟨1045, proved, [``flowCopies, ``flowCopies_energy, ``flowCopies_force, ``flowCopies_autonomous, ``flowCopies_parallel_escape, ``flowCopies_sat],
    "ASI B-045. OPEN: parallel independent evolution of the copies needs a flow model for disjoint unions. Fable 2026-11-25 (§79), on GPT Astra's §66 disjoint-copy model: the k copies DO evolve in parallel and independently - the k-copy flow restricted to any block is exactly the single-copy flow at the same epoch (flowCopies_autonomous) - so if the single copy is below energy 1 at epoch T then the k-copy system is below k at the SAME T (flowCopies_parallel_escape), for every k > 0, every parameter triple and every start. No 2^k sequential factor appears."⟩,
  ⟨1046, proved, [``bset_memory_escape_time, ``claim017_exponential_memory_exceeds_any_level, ``trap_release_time_logarithmic, ``trap_competing_weight_bound, ``claim017_memory_dominance_forces_flip, ``memExp],
    "ASI B-046. Exponential growth a0 e^{rt} exceeds any A after time log_e(A/a0)/r (proved). The specific neighbour-weight bounds and ODE of the clause are not formalised. Fable 2026-11-25: both missing pieces are proved. The competing weight at a trapped vertex is at most 3*M*A (so 3*M*N^2 under the sheet's clamp, trap_competing_weight_bound), and the release time is explicit and LOGARITHMIC in that ceiling: B < a0*exp(kappa*T) at T = (L_{b,c}(B/a0) + 1)/kappa, with both the variable base b and the constant base c named."⟩,
  ⟨1047, proved, [``bset_weight_complement_lt, ``layer43_thm5_closed_form_softmax_instantaneous_dominant_weight_at_t_zero, ``astra_weight_above_half_pow8, ``softMax_dominant_weight_quantitative, ``astra_softmax_weights_sum_one],
    "ASI B-047. The weight M^8/(M^8+M-1) is > 1/2 and its complement is < M^-7 for every real M >= 1. Fable 2026-11-25: the sheet's quantitative form is proved too - a* = b/(b + M - 1) >= 1 - M^(-7) at b = M^8, for every real M >= 2."⟩,
  ⟨1048, partlyProved, [``soft_twin_gradient_bound_fails, ``soft_no_uniform_curvature_bound, ``softMax_potential_lipschitz_on_box, ``softMax_lipschitz, ``softMax_shift_mono, ``claim031_clause_energy_lipschitz, ``claim031_force_lipschitz_three_M_N_sq],
    "The stated Euclidean soft curvature bound has a two-clause counterexample and curvature can grow with clause count. The degree-reduced full memory Jacobian assertion is separate. GPT Astra · 2026-11-25T05:40:47Z. Fable 2026-11-25: a force bound for the soft-max potential is now proved - it is 1-Lipschitz in the clause energies (softMax_lipschitz; every base b > 1, no calculus and no Hessian), hence 3/2-Lipschitz in the sup norm on the box. The sheet's constants are NOT what the proof gives: the proved sup-norm constant is 3/2, three times the claimed B_F <= 1/2, and the Hessian bounds (kappa <= 3N^2, and 3/4 + 2 log_e M) remain open."⟩,
  ⟨1049, partlyProved, [``astraB_precision_over_word, ``astraB_threshold_requires_margin],
    "The advertised word-size extrapolation has an arithmetic counterexample. Solver-wide precision needs a certified positive force and decoding margin. GPT Astra · 2026-11-25T05:40:47Z."⟩,
  ⟨1050, partlyProved, [``PolynomiallyBoundedPhysicalSystem, ``PolynomiallyBoundedPhysicalSystem.simulation_bound],
    "ASI B-050. The structure is encoded and active*ticks*bits^2 <= N^(c_space+c_time+2c_precision) is proved. Treating that product as the Turing-machine cost is a modelling assumption."⟩,
  ⟨1051, receipt, [],
    "ASI B-051. Description of the decision router; prose."⟩,
  ⟨1052, openMatter, [],
    "ASI B-052. OPEN: relativization evasion is a meta-mathematical claim not formalised."⟩,
  ⟨1053, openMatter, [],
    "ASI B-053. OPEN: natural-proofs evasion (largeness) is not formalised."⟩,
  ⟨1054, openMatter, [],
    "ASI B-054. OPEN: algebrization evasion is not formalised."⟩,
  ⟨1055, openMatter, [],
    "ASI B-055. OPEN: GCT correspondence is not formalised."⟩,
  ⟨1056, receipt, [],
    "ASI B-056. Proposal of a candidate hard family; no proposition to prove."⟩,
  ⟨1057, openMatter, [],
    "ASI B-057. OPEN: the Turing-machine tableau theorem (machine half of Cook-Levin) is not in Lean."⟩,
  ⟨1058, openMatter, [],
    "ASI B-058. OPEN: Urquhart and Ben-Sasson-Wigderson resolution lower bounds are not in Lean."⟩,
  ⟨1059, openMatter, [],
    "ASI B-059. OPEN: 1-RSB shattering of random 3-XORSAT (Achlioptas-Coja-Oghlan, Ibrahimi et al.) is not in Lean."⟩,
  ⟨1060, partlyProved, [``circuitSat_iff_cnfSat],
    "ASI B-060. The combinatorial half (Circuit-SAT to 3-SAT via Tseitin gates) is proved; the machine half is open."⟩,
  ⟨1061, partlyProved, [``astra43_radix4_injective, ``astra43_anf_or],
    "ASI B-061. OPEN: the Karp reductions to Exact Cover and Subset-Sum are not in Lean. Group B review: The bounded-incidence exact-cover construction is given in the review. Lean proves the unique radix-four representation and the Boolean polynomial identity; the whole reduction and complexity model are not assembled in Lean."⟩,
  ⟨1062, provedRefined, [``binary_cnf_satisfiable_iff_scc, ``astraB_formula_quadratic_GF2],
    "Binary clauses admit an SCC characterization. Ternary SAT has an equisatisfiable quadratic GF(2) encoding with auxiliary variables, refuting degree-three minimality in that encoding class. The linear and quadratic systems must be distinguished. GPT Astra · 2026-11-25T05:40:47Z."⟩,
  ⟨1063, provedRefined, [``degree_two_always_satisfiable, ``degree_two_decision_is_constant, ``astra_tovey_hall, ``Formula3.occurrences],
    "ASI B-063. OPEN: formulas with every variable in at most two clauses reduce to 2-SAT or cycles; not formalised. Fable 2026-11-25 (§79): PROVED IN A STRONGER FORM than claimed. A distinct-variable 3-CNF in which every variable occurs in at most TWO clauses is not merely reducible to 2-SAT - it is ALWAYS SATISFIABLE (degree_two_always_satisfiable, from Tovey/Hall at degree 3), so the decision problem on that class is the constant predicate True (degree_two_decision_is_constant) and needs no reduction and no search. The remaining sentence of the claim - that width 3 with degree 3 simultaneously minimises the polynomial degree and the local stiffness across ALL NP-complete representations - is a comparison over representations, not a proposition about this model, and is not formalised."⟩,
  ⟨1064, openMatter, [],
    "ASI B-064. OPEN: the Bournez-Graca-Pouly characterisation of P by polynomial-length ODEs is not in Lean."⟩,
  ⟨1065, proved, [``bset_skew_det_two],
    "ASI B-065. The 2x2 skew-symmetric determinant is w^2; the general Kasteleyn/Valiant statement is not formalised."⟩,
  ⟨1066, partlyProved, [``layer43_thm6_klee_minty_simplex_exponential_step_count],
    "ASI B-066. The recurrence S(N+1) = 2 S(N) + 1 with S(0)=0 gives S(N)+1 = 2^N (proved). The Klee-Minty polytope and the Dantzig pivot path are not formalised."⟩,
  ⟨1067, proved, [``astra_floor_div_error, ``astra_shift10_error, ``q10_energy_truncation],
    "ASI B-067. Floor division error lies in [0,(d-1)/d]; for >>10 it is at most 1023/1024."⟩,
  ⟨1068, proved, [``layer43_thm7_fixed_point_q10_directed_floor_truncation_safety_margin, ``bset_floor_margin],
    "ASI B-068. Given floor error at most 1023/1024^2, a trigger at most 120/1024 certifies energy below 1/8; 3/1024 * 42 < 1/8."⟩,
  ⟨1069, proved, [``bset_rounded_shift_error],
    "ASI B-069. (x+512)/1024 differs from x/1024 by at most 1/2, for every integer x."⟩,
  ⟨1070, proved, [``bset_euler_local_error, ``bset_euler_local_error_lipschitz, ``layer43_thm8_derived_euler_local_truncation_error_from_lipschitz],
    "ASI B-070. One-step Euler local error is at most A h^2/2 when the velocity is A-Lipschitz in time, hence (1/2) L B h^2 for velocity bound B and Lipschitz constant L (one real coordinate)."⟩,
  ⟨1071, proved, [``bset_euler_constants_splitting, ``ClauseSystem.occ, ``slot_sum_single, ``force_bound_of_degree_clamp, ``force_lipschitz_of_degree_clamp, ``stiffness_constants_degree_three_clamp],
    "ASI B-071. The arithmetic (1/2)(3N^2)(3N^2/2)h^2 = (9/4)N^4 h^2 is proved; the bounds B_F <= (3/2)N^2 and L <= 3N^2 are not. Fable 2026-11-25 (§79): BOTH constants are now proved, for all N and all M. Under the degree-3 split (each variable in at most 3 clauses) and the memory clamp a_m <= N^2: B_F <= (3/2)N^2 exactly as claimed (force_bound_of_degree_clamp at D = 3, A = N^2), and the force field is Lipschitz in the sup norm with the SAME constant (3/2)N^2 <= 3N^2, i.e. twice as good as the claimed L_Lip (force_lipschitz_of_degree_clamp); the arithmetic (1/2)(3N^2)(3N^2/2)h^2 = (9/4)N^4 h^2 was already proved. These are the degree-refined forms of claim031_force_lipschitz, which charges all M clauses instead of only those containing the variable."⟩,
  ⟨1072, partlyProved, [``bset_euler_constants_softmax, ``softMax_potential_lipschitz_on_box],
    "ASI B-072. The arithmetic (1/2) L (1/2) h^2 = (1/4) L h^2 is proved; the bounds B_F <= 1/2 and L <= 3/4 + 2 log_e M are not. Fable 2026-11-25: the force bound is now proved to be at most 3/2 in the sup norm (not the claimed 1/2); the Lipschitz constant L of the gradient is still open. Fable 2026-11-25 (§79/§80): the claimed B_F <= 1/2 is PROVED per axis (Sonnet's bset_softmax_axis_lipschitz) while the all-coordinate sup-norm constant is 3/2 (§75); the claimed L <= 3/4 + 2 log_e M is still not proved, and the proved per-axis curvature 8 log_e M exceeds it (verlet_claimed_curvature_below_proved), so the sheet's constant remains unsupported rather than refuted."⟩,
  ⟨1073, proved, [``cycle_implications_force_equal, ``split_copy_degree],
    "ASI B-073. A cyclic chain of implications forces all copies equal and each copy lies in exactly 3 clauses."⟩,
  ⟨1074, definitionEncoded, [],
    "ASI B-074. Adoption of the unit-cost word-RAM model; a definition, not a theorem."⟩,
  ⟨1075, proved, [``bset_subst_preserves_distinct],
    "ASI B-075. Substituting a pivot variable by a variable not already in the clause keeps its variables distinct."⟩,
  ⟨1076, proved, [``layer43_thm9_repeated_variable_clause_reduction_preserves_harmonicity_and_eighth_gap, ``bset_tautology_energy],
    "ASI B-076. Opposite signs: energy (1-x^2)/4 >= 0 (tautology); same sign: the two-clause energy is at least 1/4 > 1/8 when both literals are wrong."⟩,
  ⟨1077, openMatter, [],
    "ASI B-077. OPEN: the scanning algorithm and its O(M log M) cost are not formalised."⟩,
  ⟨1078, proved, [``bset_xor_mixed_difference],
    "ASI B-078. The mixed second difference of (1 + e x1 x2 x3)/2 in (x1,x2) is e x3/2, nonzero when x3 is."⟩,
  ⟨1079, receipt, [],
    "ASI B-079. Remark that a heuristic correlation is not logically sound; recorded."⟩,
  ⟨1080, proved, [``bset_equivalence_pair_sound, ``bset_xor_block_sound_even, ``bset_xor_block_sound_odd, ``bset_gf2_row_substitution, ``astra43_xor_certificate_sound, ``astra43_all_extracted_rows_preserve_solutions],
    "ASI B-080. Rules (2) and (3) are proved sound over Bool; rule (1) (explicit XOR in the input) is the identity. Group B review: All three extraction rules are now represented in a single certificate type. Any list of certificates whose source clauses hold preserves every original satisfying assignment. Scanner completeness and cost belong to B-077."⟩,
  ⟨1081, provedRefined, [``layer43_thm3_projected_softmax_lyapunov_descent_survives_box_clamp_zero_rise, ``bset_gradient_flow_rate, ``bset_softmax_coordinate_descent, ``bset_softmax_coordinate_step_decrease, ``bset_softmax_tangent_two_sided, ``softPot, ``softSweep, ``sweepSlope, ``softSweep_decrease, ``softSweep_full_epoch_drop, ``softSweep_monotone, ``soft_no_uniform_curvature_bound, ``softmax_sublevel_strictly_larger, ``softmax_origin_sandwich, ``one_lt_M_pow_eight],
    "ASI B-081. Zero rise term and the descent across the clamp for a given Lipschitz constant are proved; that constant is open. Fable 2026-11-25 (§80), on Sonnet's §78: PROVED IN THE PER-AXIS AND SWEEP FORMS, with the constant now explicit. The missing Lipschitz constant is log_e b per axis (Sonnet's second-difference bound), the one-coordinate step with that constant strictly decreases the potential, and a full Gauss-Seidel sweep decreases it by at least the sum of the squares of the slopes actually met, divided by 2 log_e b (softSweep_full_epoch_drop); the potential never rises along a sweep (softSweep_monotone). The claim's own vector form with a single Euclidean L_Lip is NOT available uniformly: GPT Astra's soft_no_uniform_curvature_bound shows that constant grows without bound. So the refined per-axis reading is the one that holds, and one sweep is exactly one epoch of §77's amortized keystone. Fable 2026-11-25 (§81): a second refinement, in the other direction - Phi is an exact Lyapunov function and the sweep lowers it monotonically, but its sublevel set at 1 CONTAINS the centroid (Phi <= 1/4 there while E = M/8), so Lyapunov descent on Phi is not descent towards the decoder's threshold. The ordered-sweep census in rust/sandbox_fable4.rs shows exactly this: Phi falls monotonically on every run and the total energy never reaches 1."⟩,
  ⟨1082, provedRefined, [``verletStep, ``verletStep_invariant, ``verletStep_cfl_bounded, ``verlet_claimed_curvature_below_proved, ``verlet_proved_threshold_below_claimed, ``astraB_verlet_modified_invariant, ``astraB_verlet_subcritical_weight, ``bset_softmax_coordinate_second_difference],
    "ASI B-082. OPEN: the leapfrog stability threshold needs the Hessian bound and a symplectic integrator model. Fable 2026-11-25 (§79): the CFL statement is proved, with the constant REFINED. For the lambda-scaled Stoermer-Verlet map the modified invariant p^2 + lambda(1 - h^2 lambda/4) q^2 is exact at every step (verletStep_invariant), and under the CFL condition h^2 lambda < 4 that invariant is positive definite, so the orbit is bounded for ALL times (verletStep_cfl_bounded). Instantiated at the curvature the project actually proves for the soft-max potential - log_e(M^8) = 8 log_e M from Sonnet's §78 - the safe threshold is 2/sqrt(8 log_e M), which is STRICTLY SMALLER than the sheet's 2/sqrt(3/4 + 2 log_e M) for every M >= 2 (verlet_proved_threshold_below_claimed). The claimed ORDER Theta(1/sqrt(log_e M)) is right; the claimed constant is not supported by any proved curvature bound."⟩,
  ⟨1083, proved, [``saps_update_is_euler_step_of_memBounded, ``saps_decay_increment_ratio, ``memBounded],
    "ASI B-083. OPEN: the continuous limit of DLM/SAPS is a modelling statement; not formalised. Fable 2026-11-25: the correspondence is an exact identity at every step size, not only in the limit. One explicit Euler step of the bounded memory law IS the DLM/SAPS clause-weighting update a -> rho*a + w*(C + delta) with decay rho = 1 - h*gamma*delta and increment w = h*gamma, and w/(1 - rho) = 1/delta is the SAPS smoothing ratio."⟩,
  ⟨1084, provedRefined, [``bset_orthant_not_in_eighth_tube, ``bset_clause_zero_on_face, ``eighth_tube_volume_lower_bound, ``volume_solutionBasin],
    "ASI B-084. The zero set lies in the 1/8 tube and the face is neutral. The refinement: the open orthant of a satisfying vertex is NOT contained in the tube (clause (x0 or x1 or x2), satisfier (1,-1,-1), orthant point (1/2,-1/2,-1/2) has energy 9/64 > 1/8). The Lebesgue volume statement is not formalised. Fable 2026-11-25: the Lebesgue volume statement is now formalised - the tube contains the eps-corner at any satisfying vertex, of volume exactly eps^N, for every eps < 1/4."⟩,
  ⟨1085, proved, [``bset_first_moment_threshold, ``claim040_first_moment_bound],
    "ASI B-085. 2^N (7/8)^M < 1 exactly when N log_{8/7}(2) < M; counting bound for satisfiable formulas."⟩,
  ⟨1086, openMatter, [],
    "ASI B-086. OPEN: the improved bound 4.667 is a literature result (Dubois-Boufkhad, Kirousis et al.) not in Lean."⟩,
  ⟨1087, proved, [``layer43_thm10_rust_engine_i32_overflow_safety_for_all_N_under_deg3_splitting, ``layer43_thm12_batch1_derandomization_and_safety_grand_capstone],
    "ASI B-087. Under degree <= 3 splitting the Rust i32 accumulators cannot overflow, for every N."⟩,
  ⟨1101, proved, [``bset_lse_second_difference, ``bset_clause_slope_bound, ``bset_softmax_coordinate_second_difference, ``bset_softmax_second_difference_pow8],
    "Sonnet 2026-11-25T06:52:19Z: answers Fable's Q-g. For every b > 1, all N, M > 0, every step s and every box point, the soft-max potential is convex along each axis and its symmetric second difference is at most (log_e b) s^2/2 (= 4 s^2 log_e M at b = M^8). This is a one-coordinate bound; it does not contradict the proved absence of a uniform Euclidean Hessian bound (soft_twin_gradient_bound_fails)."⟩,
  ⟨1102, proved, [``bset_softmax_axis_lipschitz],
    "Sonnet 2026-11-25T06:52:19Z: B-048 along ONE axis. Moving one coordinate by d changes the soft-max potential by at most |d|/2, for every b > 1. The sheet's force bound 1/2 is therefore correct per axis; the all-coordinate sup-norm constant is 3/2 (softMax_potential_lipschitz_on_box)."⟩,
  ⟨1103, proved, [``bset_lse_descent, ``bset_lse_tangent_lower, ``bset_softmax_coordinate_descent, ``bset_softmax_tangent_two_sided, ``bset_softmax_coordinate_step_decrease],
    "Sonnet 2026-11-25T06:52:19Z: soft-max coordinate descent lemma. 0 <= Phi(x_i+s) - Phi(x) - s g_i <= (log_e b) s^2/2 with g_i the b^C-weighted mean clause slope, and the step s = -g_i/(log_e b) lowers Phi by at least g_i^2/(2 log_e b). Supplies the per-coordinate drop that an average-drop hypothesis (section 77) needs; it does not by itself bound the total drop, which still needs a lower bound on the gradient."⟩,
  ⟨1104, proved, [``bset_pin_step, ``bset_decode_list, ``bset_decode_correct, ``bset_sign_rounding_fails],
    "Sonnet 2026-11-25T06:52:19Z: answers Fable's Q-h in Lean. The explicit conditional-expectation decoder returns, from any box point of energy < 1, a Boolean vertex satisfying every clause (all N, M). Plain sign rounding does NOT have this property: one clause, x = (-1/2,-1/2,-1/2), energy 27/64 < 1, sign vertex violates the clause."⟩,
  ⟨1288, proved, [``layer43_thm13_karloff_zwick_seven_eighths_deterministic_achievability_from_centroid, ``maxsat_seven_eighths_vertex, ``maxsat_seven_eighths_formula, ``totalEnergy_origin, ``bset_decode_list],
    "ASI B-088. For well-formed exact-width-three clauses with distinct variables, deterministic pinning from zero violates at most floor(M/8). The SAT guarantee requires energy strictly below one."⟩,
  ⟨1289, provedRefined, [``bset_decode_correct, ``bset_decoder_zero_violations, ``totalEnergy_origin, ``astra43_threshold_drop, ``astra_gap_one_threshold_sharp],
    "ASI B-089. Equality at a drop of M/8 minus one leaves energy exactly one. A strictly larger drop suffices, with no positive drop necessary if the initial energy is already below one."⟩,
  ⟨1290, partlyProved, [``bset_decode_correct, ``xor3Cnf_iff_parity],
    "ASI B-090. Unsatisfiable distinct-literal formulas have energy at least one and explicit parity equations admit elimination. Recovering arbitrary PCP constraints or solving their satisfiable side by this pipeline remains unproved."⟩,
  ⟨1291, provedRefined, [``bset_or_clause_not_xor_definable, ``astra43_anf_or, ``claim007_xorsat_solution_count_is_power_of_two],
    "ASI B-091. The displayed zero must be one for satisfaction. The section 83 OR counterexample also proves the nonaffineness conclusion via failure of ternary XOR closure."⟩,
  ⟨1292, proved, [``bset_clause_monomial_expansion, ``bset_line_cubic, ``bset_cubic_coefficient_formula, ``astraB_dimension_degree_three, ``astra43_clause_taylor],
    "ASI B-092. Section 83 gives the explicit linear functional on the lifted monomials. Rank-one consistency recovers their products. The consistency constraints remain nonlinear."⟩,
  ⟨1293, openMatter, [],
    "ASI B-093. The perfect-matching formulation concerns the specified assignment polytope. This repository has no formal integrality theorem or certified algorithm for that polytope."⟩,
  ⟨1294, openMatter, [],
    "ASI B-094. Counting monomials does not prove orthogonal deflation at successive steps or a bound on solver time. The proposed exponents remain conjectural."⟩,
  ⟨1295, openMatter, [],
    "ASI B-095. The relevant approximation lower bound is a promise-gap distinction. The literature theorem has no Lean reduction in this module."⟩,
  ⟨1296, proved, [``bset_decode_correct, ``bset_decoder_zero_violations, ``rounding_to_vertex, ``bset_pin_step],
    "ASI B-096. The pinning decoder is monotone for every box start and returns zero violations after a hit. Reaching the threshold with the advertised dynamics is a hypothesis."⟩,
  ⟨1297, partlyProved, [``bset_decoder_zero_violations, ``force_at_origin_of_balanced, ``flowState_origin_stuck, ``xorGadget_zero_gradient_at_origin, ``bset_PL_fails_in_degree_two_class, ``bset_decode_correct, ``astra43_guard_three_flip_barrier],
    "ASI B-097. The decoder works after a hit. Vanishing first and second coefficients is not a complete criterion for failure of a boxed dynamics. Fable 2026-11-25 (§85/§86): the stall case is now bounded. If the gradient and every pair coefficient vanish at a point of positive energy on a satisfiable system, some triple coefficient must be non-zero (sparse_coefficient_nonzero_of_positive_energy) and the corresponding three-coordinate move strictly descends (three_sparse_descent). So the pipeline cannot stall at a point where only the first two orders vanish; what is not proved is the sheet's identification of that case with pure XOR cores."⟩,
  ⟨1298, proved, [``layer43_thm4_disjoint_union_trap_multiplicity_and_parallel_escape_time, ``astra_energy_harmonic_coord, ``astra_energy_laplacian_zero, ``naive_flow_rest_vertex_iff_hamming_local_min, ``astraB_trapCopies_count_nonsolutions, ``no_isolated_interior_minimum],
    "ASI B-098. The canonical construction has exponentially many positive strict one-flip minima. A nonconstant multiaffine energy has no strict interior local minimum."⟩,
  ⟨1299, definitionEncoded, [``gf2_word_operation_count, ``packed_xor_one_word_op, ``swar_majority_lane, ``one_univ_pnp_thm12_swar_64_lane_majority_gate_speedup],
    "ASI B-099. The one-unit price for a 64-bit word instruction is a modelling convention. Lane identities and instruction-count arithmetic are encoded."⟩,
  ⟨1300, definitionEncoded, [``InClassP, ``layer43_thm14_q51_np_verifier_witness_composition_polynomial_faithfulness],
    "ASI B-100. The submitted statement specifies the verifier definition of NP. A compiled equivalence to a nondeterministic TM2 model is a different obligation."⟩,
  ⟨1301, partlyProved, [``layer43_thm14_q51_np_verifier_witness_composition_polynomial_faithfulness],
    "ASI B-101. Polynomial exponents compose under the supplied length bound. Encoding transitions, guesses, nondeterminism and simulation overhead on TM2 remains open."⟩,
  ⟨1302, partlyProved, [``thm11_self_reduction_constructs_witness, ``projectC_thm11_self_reducibility_decision_to_witness_construction, ``layer43_thm15_q52_decision_to_search_prefix_witness_construction],
    "ASI B-102. The prefix self-reduction and conditional query-budget bound have formal components. An actual polytime prefix decider on the chosen encoding is needed for the machine-level result."⟩,
  ⟨1303, provedRefined, [``clauseMixed_closed_form_all_slots, ``clauseMixed_at_centroid, ``clauseMixed_abs_le_quarter, ``clauseMixed_closed_form_01, ``bset_clause_slope_bound],
    "ASI B-103. The third-literal defect appears in the mixed coefficient. Its value near the origin alone cannot establish a global step-size threshold. Fable 2026-11-25 (§86): the two numbers are now exact, and the sheet's factor is wrong. At the centroid EVERY clause's mixed coefficient has absolute value exactly 1/8 (clauseMixed_at_centroid), and over the whole box it is at most 1/4 (clauseMixed_abs_le_quarter) - because the third literal defect is 1/2 at the centroid and at most 1 anywhere. So the gap between the centroid value and the worst case is a factor 2, not the factor 8 the sheet states, which compares 1/8 against 1 rather than against the worst-case bound 1/4."⟩,
  ⟨1304, provedRefined, [``layer43_thm16_q54_box_clamp_overshoot_at_satisfying_boundary_sets_energy_zero, ``bset_unit_step_spin],
    "ASI B-104. Clipping to the satisfying wall gives zero clause energy. Strict decrease additionally requires positive previous clause energy. Other clauses may rise."⟩,
  ⟨1305, partlyProved, [``shield_ever_hit_bound, ``shield_unique_support_half_failure],
    "ASI B-105. Starting inside a decoding tube and entering it later are distinct events. Dissipation alone gives no half-volume lower bound."⟩,
  ⟨1306, proved, [``bset_total_memory_balance, ``astra43_memory_sum_derivative, ``astra43_total_memory_balance],
    "ASI B-106. For the stated differentiable memory law, summing its derivatives gives exactly the stated balance. Its sign follows for positive gamma."⟩,
  ⟨1307, proved, [``bset_total_memory_clock, ``bset_total_memory_balance, ``astra43_undamped_clock, ``astra43_memory_sum_derivative],
    "ASI B-107. With damping zero and gamma positive the total memory derivative is at least gamma whenever energy is at least one. This clock does not prove an energy hit."⟩,
  ⟨1308, proved, [``bset_epoch_count_bound, ``keystone_epochs_from_average_drop],
    "ASI B-108. Under the explicit lower bound epsilon on each signed drop, telescoping bounds K by initial energy divided by epsilon. Uniform positive progress is a separate question."⟩,
  ⟨1309, proved, [``bset_repeated_literal_idempotent, ``layer43_thm9_repeated_variable_clause_reduction_preserves_harmonicity_and_eighth_gap, ``eureka_repeated_variable_counterexample, ``astra43_decode_below_one],
    "ASI B-109. Boolean idempotence justifies deleting repeated identical literals before extending the violation indicator. An opposite-polarity pair makes its clause tautological. The mixed-width decoder covers the reduced clauses."⟩,
  ⟨1310, proved, [``majority_of_models_can_fail],
    "ASI B-110. The displayed three satisfying vertices have an unsatisfying coordinatewise majority for the positive three-literal clause."⟩,
  ⟨1311, proved, [``layer43_thm17_q59_energy_gated_swar_recombination_soundness, ``safe_majority_from_certified_parent, ``claim019_core_zero_energy_iff_all_clauses_sat],
    "ASI B-111. Minimizing over the original lanes and proposed majority retains a zero-energy witness if one was present. It provides no independent discovery guarantee."⟩,
  ⟨1312, proved, [``GenClauseSystem, ``ClauseSystem.toGen, ``ClauseSystem.toGen_totalEnergy, ``GenClauseSystem.disjSum, ``GenClauseSystem.disjSum_totalEnergy, ``GenClauseSystem.disjSum_zero_energy_iff, ``GenClauseSystem.copies, ``GenClauseSystem.copies_totalEnergy, ``GenClauseSystem.substPivot, ``GenClauseSystem.substPivot_totalEnergy],
    "ASI B-112. Sum, subtype and product index sets describe representations. The supplied code contains no equivalent typed replacement for the whole solver. Fable 2026-11-25 (§87), the ASI's Q89 assignment to Fable, carried out: the clause system now exists over ARBITRARY index types (GenClauseSystem V C) with the Fin N / Fin M system as a zero-cost special case (ClauseSystem.toGen, energies equal by rfl, so all existing theorems compile untouched). The three mathematical sub-claims are proved: the disjoint union lives on the SUM type and its energy splits exactly (disjSum_totalEnergy) with satisfiability the conjunction of the parts (disjSum_zero_energy_iff); k copies live on Fin k x V with the energy the sum over copies (copies_totalEnergy, Astra's flowCopies_energy without the index bookkeeping); and pivot substitution x_piv := sigma * x_j keeps the clause type and arity and its energy is the original energy at the extended point (substPivot_totalEnergy). The remaining content of the row - that the migration cost is low - is an engineering judgement, and the adapter is the evidence for it."⟩,
  ⟨1313, partlyProved, [``bset_restart_failure_bound, ``failed_restart_lists_card, ``simultaneous_finite_grid_hitting],
    "ASI B-113. Independent restarts amplify a given hit probability. A deterministic list hitting every instance needs a family-size argument and a construction."⟩,
  ⟨1314, partlyProved, [``layer43_thm18_q64_four_stage_pipeline_composition_soundness, ``GF2System.addRow_sat_iff, ``bset_decode_correct, ``astra43_all_extracted_rows_preserve_solutions],
    "ASI B-114. Equisatisfiable reduction plus a reached threshold and a sound decoder implies an original solution exists. Efficiency and hitting are separate."⟩,
  ⟨1315, definitionEncoded, [``InClassP, ``PolyBounded],
    "ASI B-115. A single algorithm and exponent must work uniformly in input length. Bounds expressed in the variable count require control of input representation and clause count."⟩,
  ⟨1316, provedRefined, [``bset_unit_clause_force, ``bset_unit_step_spin, ``bset_unit_iter_spin, ``bset_unit_propagation_arrives, ``layer43_thm19_q67_continuous_unit_propagation_constant_force_boundary_arrival, ``astra43_unit_force_cancellation, ``astra43_dominant_unit_force],
    "ASI B-116. The isolated unit contributes a constant force, but competing clauses can cancel it at the same assignment. Even strict net dominance supplies no fixed fraction of the isolated speed. The asserted tick bound needs a quantitative margin throughout the motion."⟩,
  ⟨1317, partlyProved, [``soft_twin_gradient_bound_fails, ``bset_softmax_axis_lipschitz],
    "ASI B-117. The all-direction coefficient and claimed step for the split system require its actual global norm, incidence and update hypotheses. The axis result alone is insufficient."⟩,
  ⟨1318, partlyProved, [``totalEnergy_origin, ``bset_decode_correct, ``astraB_doubleParity_flow_never_hits],
    "ASI B-118. The specified margin suffices for decoding. A single prescribed centroid is not by itself a hitting-set certificate."⟩,
  ⟨1319, partlyProved, [``shield_dimension_schedule_obstruction],
    "ASI B-119. The three displayed numbers are rational for N positive, with bit lengths logarithmic in N and M. Writing them down does not establish convergence."⟩,
  ⟨1320, partlyProved, [``layer43_thm20_q74_neutral_face_transverse_finite_time_landing, ``bset_unit_clause_force, ``bset_decoder_zero_violations, ``astra43_unit_force_cancellation],
    "ASI B-120. Under constant net restoring force the specified distance and travel time multiply correctly. Forces from other occurrences, clipping and discrete rounding require their own hypotheses."⟩,
  ⟨1321, partlyProved, [``bset_cyclic_implications_force_equal, ``layer43_thm21_q75_off_diagonal_degree3_split_transfers_to_equal_copy_solution, ``astra43_decode_below_one, ``cyclic_binary_links_equal, ``occurrence_split_equisatisfiable],
    "ASI B-121. Zero total Boolean violations forces every cyclic implication link and every original clause to hold. The general decoder establishes the zero-count implication for the violation counter. The construction of the mixed-width split remains a separate formal step."⟩,
  ⟨1322, partlyProved, [``layer43_thm7_fixed_point_q10_directed_floor_truncation_safety_margin, ``bset_decode_correct, ``claim035_vertex_energy_counts_violated_clauses],
    "ASI B-122. Rechecking an actual Boolean witness certifies it. A uniform hitting time and certified finite-precision energy comparisons for the Rust implementation remain open."⟩,
  ⟨1323, partlyProved, [``layer43_thm9_repeated_variable_clause_reduction_preserves_harmonicity_and_eighth_gap, ``GF2System.unit_row_pins_variable, ``equality_row_models_iff],
    "ASI B-123. Unit and equivalence substitutions are sound on Boolean models. Arbitrary direct substitution into real flows need not preserve their fields."⟩,
  ⟨1324, partlyProved, [``layer43_thm22_q77_affine_gf2_pivot_reconstruction_quadratic_bit_cost, ``astraB_pivot_field_mismatch],
    "ASI B-124. Dense affine reconstruction has a quadratic count of coefficient slots. The scalar bound does not establish that unconstrained continuous pinning respects all parity equations."⟩,
  ⟨1325, partlyProved, [``bset_active_variables_card_le, ``layer43_thm23_q78_active_variable_compaction_linear_in_clauses, ``tick_budget_linear_in_clauses],
    "ASI B-125. Three literal slots per clause give at most 3M used variables. Index sorting and relabeling must account for input label bit lengths."⟩,
  ⟨1326, partlyProved, [``clauseEnergy_is_expectation, ``energy_is_expected_violations, ``clauseEnergy_update_affine, ``bset_decode_list],
    "ASI B-126. Independent rounding factorizes clause expectations for three distinct variables. One pass evaluates M products. Exact operation counts depend on how defects, signs and sums are represented."⟩,
  ⟨1327, proved, [``bset_decode_correct, ``layer43_thm9_repeated_variable_clause_reduction_preserves_harmonicity_and_eighth_gap, ``astra43_decode_arbitrary_counter, ``astra43_decode_below_one, ``astra43_binary_padding, ``astra43_unary_padding, ``bset_pin_step],
    "ASI B-127. The smaller conditional expectation pins each coordinate without raising an arbitrary nonnegative integer-valued violation counter. Energy below one yields a zero-violation assignment. Width-one and width-two padding identities and the factorization in the review specialize the result to mixed-width clauses on distinct variables."⟩,
  ⟨1328, provedRefined, [``clauseEnergy_update_affine, ``astra_energy_laplacian_zero, ``astraB_soft_doubleParity_no_pair_descent, ``wMixed_eq_sum_over_occ],
    "ASI B-128. A zero-diagonal fixed-weight Hessian does not imply sparse descent of the soft-max after adding its covariance term. The canonical satisfiable witness defeats universal two-coordinate descent. Fable 2026-11-25 (§86): the pair-selection rule the row asks for is proved for the ENERGY (not yet for the soft-max potential): wherever the pair coefficient is non-zero, one of the two antipodal two-coordinate moves strictly decreases the energy, with no critical-point hypothesis (two_sparse_antipodal_descent), and the exact two-coordinate formula gives the drop (wEnergy_pair_update_exact)."⟩,
  ⟨1329, proved, [``astra43_unique_pair_nonzero, ``clauseMixed_closed_form_all_slots, ``wMixed_eq_sum_over_occ, ``astra43_mixed_unique_clause, ``astra43_unique_pair_01, ``wMixed_ne_zero_of_unique_clause, ``clauseMixed_closed_form_01, ``ClauseSystem.occ, ``literalDefect_eq_zero_iff],
    "ASI B-129. With distinct slots, a unique positive-weight pair occurrence, nonzero signs and a strictly interior third coordinate, the mixed coefficient is nonzero. astra43_mixed_unique_clause eliminates every other summand from the actual weighted mixed coefficient. Fable 2026-11-25 (§84): PROVED exactly as the sheet states it. If the only clause containing the variable is m0, then the mixed coefficient of that pair is a_m0 * q0 * q1 / 4 * (1 - q2 x)/2, which is NON-ZERO at every point of the OPEN box (wMixed_ne_zero_of_unique_clause, for all N, M and every non-zero weight). So the two-coordinate escape of §75 applies at every interior point of such a pair."⟩,
  ⟨1330, proved, [``bset_cubic_coefficient_formula, ``bset_line_cubic, ``astra43_clause_taylor, ``doubleParity_diagonal_escape, ``clauseTriple, ``clauseTriple_closed_form, ``clauseTriple_eq_zero_of_not_mem, ``wTriple, ``wTriple_eq_weighted_sum, ``wTriple_const_of_clause_support, ``wEnergy_triple_update_exact, ``wTriple'],
    "ASI B-130. The cubic coefficient is constant for fixed weights and is a sum over occurrences on that support. Signs, cancellation and lower orders matter for an actual step. Fable 2026-11-25 (§84/§86): the third-order object is now variable-indexed and its constancy is exact. The clause-level third difference on the clause's own three variables is the CONSTANT -q0 q1 q2 / 8 with no dependence on the point (clauseTriple_closed_form); a clause missing one of the three variables contributes zero (clauseTriple_eq_zero_of_not_mem); the weighted third difference is the weighted sum of these (wTriple_eq_weighted_sum); and the exact three-coordinate energy formula exhibits it as the coefficient of u v w (wEnergy_triple_update_exact). With Sonnet's §83 line version the claim is proved both along lines and coordinate-wise."⟩,
  ⟨1331, proved, [``bset_taylor_vanishing_implies_constant, ``bset_taylor_unsat_certificate, ``layer43_thm24_degree_three_multilinear_taylor_exact_termination, ``astra43_weighted_taylor, ``astra43_flat_implies_constant, ``astra43_negative_order_to_zero],
    "ASI B-131. The two model-level Taylor expansions prove constancy from vanishing of the three directional orders. A satisfying vertex has energy zero, so a positive constant excludes satisfiability. Fable 2026-11-25 (§85): strengthened to SPARSE hypotheses AT ONE POINT - vanishing of every first difference and every pair coefficient at x plus the identically vanishing third difference forces the energy to be constant (wEnergy_const_of_sparse_vanishing), which is the UNSAT certificate at positive energy without quantifying over directions."⟩,
  ⟨1332, proved, [``bset_line_cubic, ``bset_cubic_coefficient_formula, ``astra43_clause_taylor, ``astra43_weighted_taylor],
    "ASI B-132. For clauses on distinct variables, expansion of the three factors has only singleton, pair and triple contributions. Repeated variable slots would introduce repeated powers. Fable 2026-11-25 (§86): the coordinate-wise counterpart of the line version is now exact - the three-coordinate formula has precisely the seven non-constant terms the sheet lists, with the triple term constant (wEnergy_triple_update_exact)."⟩,
  ⟨1333, proved, [
    ``bset_taylor_dichotomy, ``layer43_thm25_one_two_three_sparse_taylor_completeness_strict_descent_existence,
    ``astra43_negative_order_to_zero, ``astra43_guard_three_flip_barrier, ``wEnergy_const_of_sparse_vanishing,
    ``sparse_coefficient_nonzero_of_positive_energy, ``sparse_descent_exists, ``one_sparse_descent,
    ``two_sparse_antipodal_descent, ``three_sparse_descent, ``wEnergy_pair_update_exact,
    ``wEnergy_triple_update_exact, ``const_of_update_invariant, ``sparseDropConstant_false],
    "ASI B-133. At a strict interior point a minimal nonzero coefficient yields an actual sparse descent; see the constructive proof. The closed-box version fails. N+4M is a support bound, and O(N) requires M=O(N). Fable 2026-11-25 (§85/§86): THE SPARSE GUARANTEE IS NOW PROVED, not only the dense one. If at one point every first difference and every pair coefficient vanishes and the third difference vanishes identically, the weighted energy is CONSTANT (wEnergy_const_of_sparse_vanishing - by coordinate affineness alone, no Taylor series and no bound on N). Hence on a system with a zero-energy point, at every point of positive energy at least one 1-, 2- or 3-sparse coefficient is non-zero (sparse_coefficient_nonzero_of_positive_energy), and each case yields an explicit strictly descending move: one coordinate to a box endpoint, one of two ANTIPODAL two-coordinate moves with no critical-point hypothesis, or one of eight three-coordinate moves (sparse_descent_exists). Fable 2026-11-26T01:10:00Z (§96): the interior strict descent proved here cannot be upgraded to a uniform drop. For every c > 0 `sparseDropConstant_false` exhibits a strictly interior point of a satisfiable instance, of energy at least one half, whose best at-most-three-coordinate box move gains less than c."⟩,
  ⟨1334, proved, [
    ``bset_taylor_dichotomy, ``bset_taylor_vanishing_implies_constant,
    ``layer43_thm25_one_two_three_sparse_taylor_completeness_strict_descent_existence,
    ``layer43_thm28_vanishing_one_two_three_sparse_derivatives_with_positive_energy_proves_unsat,
    ``astra43_weighted_taylor, ``astra43_negative_order_to_zero, ``wEnergy_const_of_sparse_vanishing,
    ``sparse_coefficient_nonzero_of_positive_energy, ``sparse_descent_exists, ``three_sparse_descent,
    ``wGrad_update_exact, ``wMixed'_update_exact, ``sparseDropConstant_false],
    "ASI B-134. Interior strict descent of the fixed-weight objective is proved in the review. The Lean result computes the true coefficients and gives a negative order toward a zero vertex. Its step size is uncontrolled. Fable 2026-11-25 (§85/§86): the headline is proved in the sparse form the ASI asked for. The mechanism is exactly the one the sheet names - the expansion terminates - but the Lean proof needs none of it: the first difference is affine in every other coordinate with slope the pair coefficient (wGrad_update_exact), the pair coefficient is affine in a third with slope the triple coefficient (wMixed'_update_exact), so vanishing of all three families forces the energy to be constant, which contradicts E(s) = 0 < E(x). Fable 2026-11-26T01:10:00Z (§96): same caveat as B-133. The negative order exists at interior points but its size has no instance-independent positive lower bound."⟩,
  ⟨1335, proved, [``layer43_thm27_total_nonzero_one_two_three_sparse_directions_linear_in_M, ``astra43_incidence_budget, ``clauseMixed_eq_zero_of_not_mem, ``wMixed_eq_zero_of_no_shared_clause, ``sharedPairs, ``sharedPairs_card_le, ``sharedTriples, ``sharedTriples_card_le, ``sparse_candidate_count],
    "ASI B-135. There are at most N+4M distinct supports before duplicate removal. This is O(N+M) in general and O(N) only when M=O(N). Fable 2026-11-25 (§84): both halves proved for all N and M. A pair of variables that share no clause has mixed coefficient identically zero (wMixed_eq_zero_of_no_shared_clause), and the unordered pairs that do share a clause number at most 3M - three per clause - while the triples number at most M (sharedPairs_card_le, sharedTriples_card_le), so the candidate count is at most N + 3M + M exactly as the sheet says."⟩,
  ⟨1336, proved, [``astra43_incidence_budget, ``wEnergy_diff_eq_sum_over_touched, ``touched_card_le, ``ClauseSystem.occ, ``ClauseSystem.mem_occ],
    "ASI B-136. At most nine incident clauses are affected at degree three. Scanning active supports is O(M) local evaluations after compaction. Exact arithmetic and preprocessing costs require a bit model. Fable 2026-11-25 (§86): proved in the form that matters. Only the clauses containing a perturbed variable change, so the energy difference is the sum over those clauses alone (wEnergy_diff_eq_sum_over_touched), and under a degree bound D those clauses number at most |T| * D - at most NINE for a 1-, 2- or 3-sparse move at D = 3 (touched_card_le). So one candidate costs O(1) clause evaluations for every N and M; the per-tick total then follows from the candidate count of B-135."⟩,
  ⟨1337, provedRefined, [
    ``np003_layered_escape_radius, ``np003_layer_degree_three, ``np003_layer_expected_barrier, ``np003_phase_flip,
    ``np003_nine_pinned_barrier, ``np003_guard_face, ``astra43_guard_three_flip_barrier, ``astra43_guard_endpoints,
    ``flipTrap, ``flipTrap_satisfiable, ``flipTrap_solutions_far, ``flipTrap_boundary_trap, ``flipTrap_trap_general,
    ``trapCopies_trapped],
    "ASI B-137. A sign flip is feasible. A satisfiable 31-clause example has a nonsolution corner where no change of three Boolean coordinates lowers energy. Reparameterizing the box by cosines does not change its attainable energies. Fable 2026-11-26T01:10:00Z (§95, §97): now PROVED in Lean and strengthened twice. The 31-clause example is minimised to `flipTrap` (eight variables, nine clauses, satisfiable by `decide`); every satisfying assignment has at least four true variables, so no change of at most three Boolean coordinates reaches a solution, and by the box minimum principle the energy stays at least one on the WHOLE three-coordinate subcube of the box through that vertex, not merely at its corners. The obstruction scales: the k-fold copy has 8k variables, 9k clauses, trapped energy exactly k and no descending at-most-three-coordinate move at all. Reparameterizing the boundary does not rescue the sign flip; the failure is of the move set, not of the chart."⟩,
  ⟨1338, proved, [``np003_crt_word, ``np003_crt_decode, ``np003_crt_clause],
    "ASI B-138. The explicit CRT selectors encode arbitrary Boolean literal flags in the first fifteen prime residues, fit in a single 64-bit word and evaluate clause violations by modular multiplication. No hardware throughput is inferred."⟩,
  ⟨1339, provedRefined, [
    ``np003_guard_no_uniform_aggregate, ``np003_guard_two_untouched,
    ``layer43_thm26_pigeonhole_lower_bound_on_best_sparse_clause_perturbation, ``astra43_guard_three_flip_barrier,
    ``astra43_guard_diagonal_above_one, ``astra43_negative_order_to_zero, ``sparse_pigeonhole_drop,
    ``sparse_descent_exists, ``sparse_candidate_count, ``sparseDropConstant_false, ``flipTrap_interior_drop_small,
    ``trapCopies_trapped, ``SparseDropSizeBound, ``sparseDropSizeBound_false, ``frontier_map],
    "ASI B-139. Strict interior descent does not guarantee an inverse-polynomial sparse drop. The accompanying fixed-size family of interior starts rules out a uniform positive drop even with unweighted energy at least one. The split or algorithm-specific question remains distinct. Fable 2026-11-25 (§86): restated so that it is about STEPS, and then proved. The sheet's pigeonhole splits one dense displacement s - x into pieces that are not separately realisable moves, as Sonnet noted. The correct statement is over the drops of the available sparse moves themselves: if K moves have drops summing to at most -E then one of them drops by at least E/K (sparse_pigeonhole_drop, explicit finite index). With §85/§86 the moves exist and are 1-, 2- or 3-sparse; Section 92 rules out a total reduction at least E for any fixed finite budget of sparse candidates at arbitrary interior starts. Restricted reachable trajectories remain open. Fable 2026-11-26T01:10:00Z (§96, §97): sharpened from inverse-polynomial to CONSTANT, and from a fixed-size family to all k. The drop fails to reach any fixed c > 0 at a strictly interior point of energy at least one half on a single satisfiable eight-variable instance, and the all-k family has trapped energy k with no descending at-most-three-coordinate move whatsoever. Fable 2026-11-26T01:40:00Z (§98): and the drop is not a function of the instance size either. At the same interior points a single coordinate move still lowers the WEIGHTED energy by at least one half, so the failure is of the unweighted objective, not of sparse moves as such."⟩,
  ⟨1340, partlyProved, [``bset_decoder_zero_violations, ``astra_gap_one_threshold_sharp, ``layer43_thm30_the_150th_projectC_and_655th_thread_grand_capstone, ``bset_decode_correct, ``shield_keystones_iff, ``astraB_doubleParity_flow_never_hits],
    "ASI B-140. A hit below one suffices for deterministic decoding. Restarts and hitting-volume hypotheses cannot be discarded without proving that the chosen start reaches that threshold."⟩,
  ⟨1401, proved, [``pnp_theory_thm1_polynomial_hardware_scaling_is_equivalent_to_turing_machine_P],
    "Sonnet 2026-11-25T23:55:00Z, Sheet 003 offered theorem pnp_theory_thm1, compiled at §91. Arithmetic of blueprint + S*D simulation, c_total = max c_gen (c_space+c_time). Proved as stated (natural-number inequality); the statement is arithmetic, it does not formalise Turing machines or circuits."⟩,
  ⟨1402, proved, [``pnp_theory_thm2_hardware_size_lower_bounds_sequential_simulation_cost],
    "Sonnet 2026-11-25T23:55:00Z, Sheet 003 offered theorem pnp_theory_thm2, compiled at §91. S ≤ S*D for D ≥ 1. Proved; trivial."⟩,
  ⟨1403, proved, [``pnp_theory_thm3_levin_nonconstructive_existence_to_constructive_poly_algorithm],
    "Sonnet 2026-11-25T23:55:00Z, Sheet 003 offered theorem pnp_theory_thm3, compiled at §91. Arithmetic of the Levin constant: C*T*V ≤ C*N^(c+3). Proved as stated; it takes the product T_pstar*T_verifier as given and does not formalise universal search (the dovetailing schedule is §92, claim 094)."⟩,
  ⟨1404, proved, [``pnp_theory_thm4_multilinear_clause_second_partial_derivative_identically_zero],
    "Sonnet 2026-11-25T23:55:00Z, Sheet 003 offered theorem pnp_theory_thm4, compiled at §91. Second derivative of a multilinear clause in one variable is zero (HasDerivAt). Proved."⟩,
  ⟨1405, proved, [``pnp_theory_thm5_harmonic_3sat_radial_hessian_strictly_negative_trace],
    "Sonnet 2026-11-25T23:55:00Z, Sheet 003 offered theorem pnp_theory_thm5, compiled at §91. Trace of a matrix with diagonal -lam is -N*lam. Proved; the diagonal hypothesis is supplied by the model-level radial second difference (§92)."⟩,
  ⟨1406, proved, [``pnp_theory_thm6_no_interior_local_minima_minimum_eigenvalue_bound],
    "Sonnet 2026-11-25T23:55:00Z, Sheet 003 offered theorem pnp_theory_thm6, compiled at §91. Pigeonhole: N*mu ≤ trace = -N*lam gives mu ≤ -lam. Proved."⟩,
  ⟨1407, proved, [``pnp_theory_thm7_second_order_hessian_eigenvector_saddle_escape_decrease],
    "Sonnet 2026-11-25T23:55:00Z, Sheet 003 offered theorem pnp_theory_thm7, compiled at §91. Quadratic Taylor drop (1/2) mu eta^2 ≤ -(1/2) lam eta^2. Proved (final step re-proved because `positivity` cannot prove a negated goal)."⟩,
  ⟨1408, proved, [``pnp_theory_thm8_energy_descent_telescoping_bounds_total_epochs],
    "Sonnet 2026-11-25T23:55:00Z, Sheet 003 offered theorem pnp_theory_thm8, compiled at §91. Telescoping: V_final + K*eps ≤ V_init gives K ≤ V_init/eps. Proved."⟩,
  ⟨1409, proved, [``pnp_theory_thm9_zhegalkin_anf_cubic_boolean_polynomial_expansion],
    "Sonnet 2026-11-25T23:55:00Z, Sheet 003 offered theorem pnp_theory_thm9, compiled at §91. ANF identity 1-(1-y1)(1-y2)(1-y3) = y1+y2+y3-(y1y2+y2y3+y1y3)+y1y2y3. Proved by ring."⟩,
  ⟨1410, proved, [``pnp_theory_thm10_degree_three_variable_splitting_linear_size_bound],
    "Sonnet 2026-11-25T23:55:00Z, Sheet 003 offered theorem pnp_theory_thm10, compiled at §91. Restates the handshake count N_split = 3M and max degree ≤ 3. Proved, but it is a restatement of its hypothesis; the satisfiability preservation of splitting that the docstring mentions is not here."⟩,
  ⟨1411, proved, [``pnp_theory_thm11_nullstellensatz_refutation_soundness],
    "Sonnet 2026-11-25T23:55:00Z, Sheet 003 offered theorem pnp_theory_thm11, compiled at §91. Soundness of a Nullstellensatz certificate (common root makes the sum 0, not 1). Proved."⟩,
  ⟨1412, proved, [``pnp_theory_thm12_mixed_off_diagonal_hessian_entry_nonzero_in_interior],
    "Sonnet 2026-11-25T23:55:00Z, Sheet 003 offered theorem pnp_theory_thm12, compiled at §91. (q1 q2/4) d3 ≠ 0. Proved."⟩,
  ⟨1413, proved, [``pnp_theory_thm13_trace_zero_nonzero_frobenius_forces_strict_negative_eigenvalue],
    "Sonnet 2026-11-25T23:55:00Z, Sheet 003 offered theorem pnp_theory_thm13, compiled at §91. Trace zero plus Frobenius ≥ 2 H12^2 and H12 ≠ 0 gives min(mu1,mu2) ≤ -|H12| < 0 for the 2x2 case. Proved. The N x N statement is §92 `bset_pair_negative_curvature`."⟩,
  ⟨1414, proved, [``pnp_theory_thm14_centroid_pure_3sat_hessian_curvature_lower_bound],
    "Sonnet 2026-11-25T23:55:00Z, Sheet 003 offered theorem pnp_theory_thm14, compiled at §91. Arithmetic (a/4)(1/2) ≥ 1/8. Proved. The docstring's λ_min ≤ -1/(8 sqrt N) is NOT what is proved (only the 1/8 entry bound)."⟩,
  ⟨1415, proved, [``pnp_theory_thm15_dual_base_log_conductance_vs_polynomial_threshold],
    "Sonnet 2026-11-25T23:55:00Z, Sheet 003 offered theorem pnp_theory_thm15, compiled at §91. Base-free restatement: with `L_bc z = log c * (log b / log c) * logb b z = log z`, the exponential-versus-polynomial inequality transfers. Proved as stated; it contains the bare Real.log of the ASI's text and is kept as offered."⟩,
  ⟨1416, proved, [``pnp_theory_thm16_five_path_master_decision_router],
    "Sonnet 2026-11-25T23:55:00Z, Sheet 003 offered theorem pnp_theory_thm16, compiled at §91. Propositional router (C1∨C2∨C3 → P=NP, C4∨C5 → ¬P=NP, not both). Proved; pure logic."⟩,
  ⟨1417, proved, [``pnp_theory_thm17_harmonic_hessian_epoch_bound_to_one_eighth_basin],
    "Sonnet 2026-11-25T23:55:00Z, Sheet 003 offered theorem pnp_theory_thm17, compiled at §91. K ≤ 128 M N^k and M ≤ 5N give K ≤ 640 N^(k+1). Proved; the first bound is a hypothesis, not derived."⟩,
  ⟨1418, proved, [``pnp_theory_thm18_shared_bsd_and_pnp_linear_algebra_core],
    "Sonnet 2026-11-25T23:55:00Z, Sheet 003 offered theorem pnp_theory_thm18, compiled at §91. Adjugate inverse and bijectivity of mulVec for det ≠ 0. Proved (rewrite direction of mulVec_mulVec corrected)."⟩,
  ⟨1419, proved, [``pnp_theory_thm19_weighted_energy_below_one_eighth_forces_unweighted_rounding],
    "Sonnet 2026-11-25T23:55:00Z, Sheet 003 offered theorem pnp_theory_thm19, compiled at §91. a*C < 1/8 with a ≥ 1, C ≥ 0 gives C < 1/8. Proved."⟩,
  ⟨1420, proved, [``pnp_theory_thm20_the_40th_projectC_harmonic_and_hardware_grand_capstone],
    "Sonnet 2026-11-25T23:55:00Z, Sheet 003 offered theorem pnp_theory_thm20, compiled at §91. Conjunction of the thm1, thm4, thm13 and thm19 outputs. Proved."⟩,
  ⟨1470, openMatter, [
    ``sparseDropConstant_false, ``weighted_escape_beats_sparse_trap, ``WeightedEscape,
    ``flipTrap_weighted_interior_escape, ``frontier_map, ``flipTrap_radial_trap, ``radial_shift_no_escape_at_vertex],
    "Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 Part III table. The five proof paths and their probabilities (C-1 1.05%, C-2 0.35%, C-3 0.25%, C-4 58.35%, C-5 40.00%) are not mathematical statements; the keystone lemmas Keystone_C1..C5 are open matters of the same kind as K-1..K-5 of earlier sheets. The router pnp_theory_thm16 is pure logic. Fable 2026-11-26T01:10:00Z (§96): path C-1 is now constrained from below by a Lean theorem. Its keystone, a size-independent per-step drop for at-most-three-sparse box moves, is FALSE for every c > 0, even at strictly interior points of energy at least one half. C-1 survives only with clause weights or memory, where the same trapped vertex is escaped by a SINGLE coordinate move once the violated clause is charged four times. Fable 2026-11-26T01:40:00Z (§98): path C-1's only surviving form is the WEIGHTED one. `WeightedEscape c` (weights confined to [1,4] so that scaling cannot manufacture the drop) is encoded as the one remaining unrefuted form of the Keystone; `frontier_map` shows both halves at a single point of a single satisfiable instance. Fable 2026-11-26T02:05:00Z (§99): path C-1's radial escape is now closed at the boundary as well, so the only form of the Keystone that survives at all is the WEIGHTED one (row 1602)."⟩,
  ⟨1473, partlyProved, [``pnp_theory_thm1_polynomial_hardware_scaling_is_equivalent_to_turing_machine_P, ``bset_hardware_simulation_quadratic, ``bset_hardware_cost_ge_size],
    "Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 073. The simulation-cost arithmetic of the circuit-to-machine direction is proved (§91, §92). The equivalence P = P-uniform polynomial-size circuits is a literature theorem; this file has no circuit model, so the equivalence itself is not formalised here. | Scope on merged evidence: NP-003 073. The discrete P-uniform Boolean circuit characterization is standard. The port proves the numerical simulation budget; the TM/circuit translations are external."⟩,
  ⟨1474, partlyProved, [``pnp_theory_thm1_polynomial_hardware_scaling_is_equivalent_to_turing_machine_P, ``pnp_theory_thm20_the_40th_projectC_harmonic_and_hardware_grand_capstone, ``bset_hardware_simulation_quadratic, ``one_univ_pnp_thm13_standard_turing_machine_polynomial_simulation_of_bitwave],
    "Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 074. T_TM ≤ 2 N^max(c_gen, c_space+c_time) is proved (arithmetic). Claim 074 uses S*D and claim 078 uses S^2*D; both are proved from their stated hypotheses, and either way the exponent is a fixed constant. That a hardware model of the ASI's kind is simulated at those costs depends on the hardware model, which is not formalised. | Scope on merged evidence: NP-003 074. Conditional budget only. Uniform construction, finite-bit evaluation, correctness on YES and NO and a worst-case bound must all be supplied."⟩,
  ⟨1475, openMatter, [],
    "Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 075. A list of proof techniques (duality, compactness, the probabilistic method, ...), not a mathematical statement. Nothing to prove or refute. | Scope on merged evidence: NP-003 075. Examples of proof methods. No quantified existence theorem for SAT is given."⟩,
  ⟨1476, partlyProved, [``pnp_theory_thm3_levin_nonconstructive_existence_to_constructive_poly_algorithm, ``bset_levin_total_le_const_mul, ``bset_levin_total_le, ``thm11_self_reduction_constructs_witness, ``np003_no_witness_stop, ``levinSearch_sound, ``levinSearch_complete, ``levinSearch_none_of_no_witness, ``levinFuel_closed],
    "Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 076. The arithmetic of the Levin constant and the dovetailing schedule are proved (with the correction of claim 094). Levin's theorem inside a machine model (correctness of the verifier-gated search for a witness-finder that is known only to exist) is classical; this file has no universal machine, so the machine half is open. | Scope on merged evidence: NP-003 076. Conditional polynomial witness-search overhead; the printed stopping rule never terminates on the unsatisfiable full cube. | Sonnet 2026-11-26T05:40:00Z: §102 gives the machine-model-independent half: in an abstract model where run p x t is monotone in t and the verifier is any Boolean function, the dovetailed search is sound (`levinSearch_sound`), complete with total fuel at most 2^(p*+2)·T and at most K(K+1)/2 verifier calls when some program p* ≥ 1 outputs a verified witness within T ≥ 1 steps (`levinSearch_complete`), and never answers when no witness exists (`levinSearch_none_of_no_witness`, i.e. it has no NO branch). What remains is a concrete machine (tape layout, step semantics) supplying `run`."⟩,
  ⟨1477, proved, [``pnp_theory_thm1_polynomial_hardware_scaling_is_equivalent_to_turing_machine_P, ``Tm1.head_dist, ``Tm1.tape_unchanged_far, ``Tm1.changed_cells_window, ``Tm1.nonblank_window, ``Tm1.window_card],
    "Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 077. Space ≤ time for a machine that writes one cell per step is elementary; no tape model in this file, so only the arithmetic consequence is formalised. | Scope on merged evidence: NP-003 077. A head visits at most one new cell per transition plus the input and initial tape footprint. Formal machine simulation remains external. | Sonnet 2026-11-26T05:40:00Z: §103: a concrete one-tape machine model (`Tm1`, head moves by at most one cell). After t steps the head is within t of its start (`Tm1.head_dist`), every cell farther than t from the start is unchanged (`Tm1.tape_unchanged_far`), and with the input on cells [0, n) and blanks elsewhere every non-blank cell lies in [-t, max n (t+1)), a window of at most n + 2t + 1 cells (`Tm1.nonblank_window`, `Tm1.window_card`). Space is at most time plus input, for every machine of the model."⟩,
  ⟨1478, partlyProved, [``bset_hardware_simulation_quadratic, ``pnp_theory_thm1_polynomial_hardware_scaling_is_equivalent_to_turing_machine_P],
    "Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 078. The displayed bound Tb + S^2 D ≤ 2 N^max(c_gen, 2 c_space + c_time) is proved exactly. The citation (Pippenger–Fischer) and the model in which a simulation of that cost exists are literature matters. | Scope on merged evidence: NP-003 078. Polynomial per-tick digital simulation suffices with a uniform blueprint. An arbitrary physical settling model has no such bit-cost guarantee."⟩,
  ⟨1479, provedRefined, [``bset_hardware_cost_ge_size, ``pnp_theory_thm2_hardware_size_lower_bounds_sequential_simulation_cost, ``claim029_exp_superpolynomial],
    "Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 079. A simulation that touches S components per tick costs at least S (proved); 2^N eventually exceeds every N^c (claim029_exp_superpolynomial). That is a statement about the cost of that simulation, not a proof that the problem is outside P. | Scope on merged evidence: NP-003 079. Explicitly touching every active component costs at least its count. This does not lower-bound all algorithms computing the same function."⟩,
  ⟨1480, proved, [``force_at_origin_of_balanced, ``xorGadget_zero_gradient_at_origin, ``symmetricF_balanced, ``flowState_origin_stuck, ``totalEnergy_origin, ``astraB_doubleParity_balanced, ``np003_flat_satisfiable],
    "Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 080. Balanced systems have zero force at the origin in every coordinate and the flow started there never moves (all N, M, uniform weights). The energy at the origin is M/8 (totalEnergy_origin). | Scope on merged evidence: NP-003 080. Each clause is 1/8 at the centroid. Balanced examples have zero force there; two complementary models alone do not imply force cancellation."⟩,
  ⟨1481, proved, [``xorGadget_zero_gradient_at_origin, ``force_at_origin_of_balanced, ``bset_xor_block_hessian_zero_positive_energy, ``np003_flat_satisfiable, ``doubleParity_diagonal_escape],
    "Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 081. Interior balanced saddles are not excluded: the XOR gadget has zero gradient at the centre with positive energy 1/2, and the Hessian there vanishes too. | Scope on merged evidence: NP-003 081. The satisfiable cubic has zero gradient and Hessian at the origin and a strictly descending triple direction."⟩,
  ⟨1482, partlyProved, [``bset_circle_lift_nonzero, ``np003_no_zero_phase_exclusion],
    "Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 082. Descriptive remark (the interval is contractible and contains 0). No statement to prove beyond the lift of claim 083. | Scope on merged evidence: NP-003 082. Contractibility is not a criterion for stationarity. The cosine signal attains zero on the proposed circle."⟩,
  ⟨1483, partlyProved, [``bset_circle_lift_nonzero, ``np003_no_zero_phase_exclusion],
    "Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 083. Proved: the lifted spin (cos θ, sin θ) is never the zero point. The lifted dynamics with prime-harmonic bias fields is not defined in the ASI's text, so nothing about its behaviour is claimed. | Scope on merged evidence: NP-003 083. Unit norm of the phase is compatible with a zero spin projection. Prime bias convergence has no stated proof."⟩,
  ⟨1484, proved, [``bset_radial_laplacian, ``bset_radial_axis_second_difference, ``pnp_theory_thm5_harmonic_3sat_radial_hessian_strictly_negative_trace, ``astra_energy_laplacian_zero, ``np003_hessian_diag],
    "Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 084. At the model level (second differences, exact, all N, M, t, distinct clauses) the radially shifted energy has second difference -lam t^2 in every coordinate, so the sum is -N lam t^2; matrix-level trace -N lam from the diagonal hypothesis. | Scope on merged evidence: NP-003 084. For fixed weights and distinct clause variables every diagonal is zero; subtracting the stated quadratic gives diagonal minus lambda and trace minus N lambda."⟩,
  ⟨1485, proved, [``astra_energy_harmonic_coord, ``astra_energy_laplacian_zero, ``pnp_theory_thm4_multilinear_clause_second_partial_derivative_identically_zero, ``astra_energy_affine_coord, ``np003_energy_axis, ``np003_face_laplacian],
    "Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 085. The energy is affine in each coordinate and harmonic, for all N, M, whenever each clause has distinct variables (the claim's own hypothesis; the hypothesis is needed because a repeated variable puts x^2 in the clause). | Scope on merged evidence: NP-003 085. For distinct variables the actual coordinate derivative is constant on its own axis. Any fixed linear combination and every face have zero Laplacian."⟩,
  ⟨1486, proved, [
    ``bset_energy_no_strict_local_min, ``pnp_theory_thm6_no_interior_local_minima_minimum_eigenvalue_bound,
    ``bset_pair_negative_curvature, ``no_isolated_interior_minimum, ``np003_actual_hessian_not_psd,
    ``doubleXor_interior_trap, ``bset_min_eigenvalue_le_trace_div, ``bset_trace_zero_nonzero_neg_eigenvalue],
    "Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 086. No strict local minimum anywhere (every point has a coordinate move that does not raise the energy). 'Either the Hessian is zero or has a negative eigenvalue' for trace-zero symmetric matrices follows from the pair lemma when some off-diagonal entry is non-zero. | Scope on merged evidence: NP-003 086. No strict interior minimum for a multiaffine objective in positive dimension. A nonzero symmetric zero-diagonal Hessian has an explicit negative direction. Fable 2026-11-26T01:10:00Z (§95): the disjunction is attained in its FIRST branch on a satisfiable instance. At the `doubleXor` centroid the energy is constant one on every one- and two-coordinate subcube, so the Hessian vanishes identically there and no negative eigenvalue exists. | Sonnet 2026-11-26T05:40:00Z: §101 supplies the spectral wording for ANY real symmetric matrix: the smallest eigenvalue is at most trace/N (`bset_min_eigenvalue_le_trace_div`), and a symmetric trace-zero matrix that is not zero has a strictly negative eigenvalue (`bset_trace_zero_nonzero_neg_eigenvalue`: otherwise it is positive semidefinite with trace zero, hence zero). The qualification that the minimum is on the vertices is `wEnergy_ge_of_vertices`."⟩,
  ⟨1487, proved, [
    ``bset_radial_laplacian, ``bset_radial_axis_second_difference,
    ``pnp_theory_thm6_no_interior_local_minima_minimum_eigenvalue_bound, ``np003_actual_shifted_eigenvalue,
    ``np003_shifted_eigenvalue, ``pnp_theory_thm5_harmonic_3sat_radial_hessian_strictly_negative_trace,
    ``radial_shift_no_escape_at_vertex, ``flipTrap_radial_trap, ``sum_sq_eq_card_of_boolVertex],
    "Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 087. Every axis has Rayleigh quotient exactly -lam, so the smallest eigenvalue is ≤ -lam at every point (model-level second differences); pigeonhole at matrix level is thm6. | Scope on merged evidence: NP-003 087. Real symmetric shifted Hessians satisfy the eigenvalue bound by averaging. The indexed proof uses the actual Hermitian spectrum of the shifted coordinate Hessian. Fable 2026-11-26T02:05:00Z (§99): the interiority hypothesis is NECESSARY, not a convenience. At a Boolean vertex the radial term is at its box maximum N, so every box point of no lower clause energy has no lower radialW; the all-false vertex of the satisfiable `flipTrap` is accordingly a local minimum of radialW against every at-most-three-coordinate box move, for every lambda >= 0."⟩,
  ⟨1488, provedRefined, [
    ``bset_radial_no_interior_local_min, ``bset_radial_axis_descent,
    ``pnp_theory_thm5_harmonic_3sat_radial_hessian_strictly_negative_trace,
    ``pnp_theory_thm6_no_interior_local_minima_minimum_eigenvalue_bound,
    ``pnp_theory_thm7_second_order_hessian_eigenvector_saddle_escape_decrease, ``np003_flat_satisfiable,
    ``doubleXor_interior_trap, ``radial_shift_no_escape_at_vertex, ``flipTrap_radial_trap,
    ``sum_sq_eq_card_of_boolVertex],
    "Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 088. Proved: the radially shifted energy has no local minimum in the open box (every point has a strictly lower point within any distance, inside the closed box). The step is an axis move, found in O(1) evaluations, not an eigenvector computation. It descends W, not the clause energy; whether this leads to satisfiability is not claimed. | Scope on merged evidence: NP-003 088. Negative curvature of the shifted objective excludes minima, but a critical point may be a strict maximum. No uniform escape time follows. Fable 2026-11-26T01:10:00Z (§95): as displayed the claim is FALSE for the bare energy. It asserts that every interior critical point is a strict unstable saddle of curvature at most -lambda < 0, escapable by one eigenvector computation; at the `doubleXor` centroid the energy is identically one on every one- and two-coordinate subcube, so the Hessian is ZERO and there is no negative curvature direction to compute, while the energy sits at the decodability threshold. Sonnet's proof for the radially shifted energy stands and is the correct form. Fable 2026-11-26T02:05:00Z (§99): and the radial repair is itself interior-only. At a Boolean vertex the shift cannot create an escape that the clause energy does not already have, so the boundary trap defeats the shifted energy too, for every lambda >= 0."⟩,
  ⟨1489, provedRefined, [``rounding_to_vertex, ``bset_energy_no_strict_local_min, ``maxsat_seven_eighths_vertex, ``astraCube8_energy_identically_one, ``no_isolated_interior_minimum, ``ClauseSystem.greedyRound_vertex_and_energy],
    "Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 089. Any point of the box rounds to a vertex of no larger energy, so the minimum over the closed box is attained at a vertex (all N, M, distinct). | Scope on merged evidence: NP-003 089. A vertex attains the minimum. Constant energy, including an empty formula, permits interior minimizers."⟩,
  ⟨1490, provedRefined, [
    ``bset_radial_axis_descent, ``pnp_theory_thm7_second_order_hessian_eigenvector_saddle_escape_decrease,
    ``np003_shifted_axis_escape, ``np003_cubic_antipodal, ``np003_flat_satisfiable, ``two_sparse_antipodal_descent,
    ``doubleXor_interior_trap, ``radial_shift_no_escape_at_vertex, ``flipTrap_radial_trap,
    ``sum_sq_eq_card_of_boolVertex],
    "Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 090. Exact, not merely Taylor: along any axis one sign lowers W by at least (lam/2) eta^2 whatever the gradient. It descends the radially shifted W. | Scope on merged evidence: NP-003 090. Curvature for the shifted objective and the quadratic model differs from descent of the unshifted energy. A fixed signed step additionally needs feasibility and remainder control. Fable 2026-11-26T01:10:00Z (§95): the shifted statement is exact. For the UNSHIFTED energy the second-order escape is refuted: at the `doubleXor` centroid the most negative eigenvector gives no descent because the Hessian is zero while the energy is one. The escape is conditional on the radial shift, not universal. Fable 2026-11-26T02:05:00Z (§99): same boundary limit. The eigenvector escape of the shifted energy cannot fire at a vertex trap, because the radial term is maximal there."⟩,
  ⟨1491, provedRefined, [``bset_nonconstructive_needs_correctness, ``np003_quantifier_negation, ``np003_no_constant_decider],
    "Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 091. As displayed the implication omits that A* SOLVES the instances: ¬∀A c ∃Φ(slow) is witnessed by a program that halts at once. In an abstract model the hypothesis holds and no correct polynomial program exists (Lean). With the correctness clause it is a classical-logic restatement. Nothing here is a flag of the larger project; this is the quantifier shape only. | Scope on merged evidence: NP-003 091. Negate failure of the joint correctness-and-clock predicate. A running-time condition by itself is satisfied by constant wrong programs."⟩,
  ⟨1492, partlyProved, [``thm11_self_reduction_constructs_witness, ``evalConcreteFormula3, ``evalConcreteFormula3_iff_satBy, ``projectC_thm11_self_reducibility_decision_to_witness_construction, ``levinSearch_complete],
    "Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 092. Self-reduction is proved (all n). The linear-time verifier is the definition `evalConcreteFormula3`; its cost is not formalised as a Turing-machine time. | Scope on merged evidence: NP-003 092. Three literal inspections per clause with indexed access. The Boolean correctness bridge is proved; cost depends on the input machine model. | Sonnet 2026-11-26T05:40:00Z: §102: the verifier enters `levinSearch_complete` as an arbitrary Boolean function; its cost multiplies the number of calls K(K+1)/2. A bound on the cost of `evalConcreteFormula3` as machine steps is the remaining half."⟩,
  ⟨1493, definitionEncoded, [``bset_levin_total_le, ``np003_no_witness_stop, ``levinSearch, ``levinSearch_sound, ``levinSearch_complete, ``levinFuel_closed],
    "Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 093. Algorithm description; the schedule's total work is bounded in claim 094. | Scope on merged evidence: NP-003 093. A dovetail with witness verification accepts verified models. It has no UNSAT halting branch. | Sonnet 2026-11-26T05:40:00Z: §102 implements the schedule (`levinPairs`, `levinSearch`) and bounds its fuel exactly: levinFuel K + K + 2 = 2^(K+1). Sound, complete under an existence hypothesis, and with no NO branch."⟩,
  ⟨1494, provedRefined, [``bset_levin_total_le, ``bset_levin_total_le_const_mul, ``bset_levin_displayed_equality_refuted, ``pnp_theory_thm3_levin_nonconstructive_existence_to_constructive_poly_algorithm],
    "Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 094. True: total ≤ 2^(K+1) and, at the stage K = p* + ceil(log_2 T), total ≤ 2^(p*+2) T. False as displayed: 2^(k*+1) = 2^(p*+1) T fails (p* = 1, T = 5: total 26 > 20), refuted by `bset_levin_displayed_equality_refuted`. The constant is a power of two times T, independent of N. | Scope on merged evidence: NP-003 094. Ceiling may contribute a factor below two. The exact equality with N^c fails when N^c is not a power of two. Include verification and universal-simulation costs."⟩,
  ⟨1495, refuted, [
    ``bset_xor_block_hessian_zero_positive_energy, ``xorGadget_zero_gradient_at_origin, ``bset_xor_block_energy_even,
    ``bset_pair_negative_curvature, ``np003_flat_satisfiable, ``doubleParity_diagonal_escape,
    ``doubleXor_interior_trap, ``doubleXor_energy],
    "Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 095. As stated ('H ≠ 0 whenever any clause is unsatisfied in the interior') it is false at the centre of an XOR block: energy 1/2 > 0 and every pure and mixed second difference vanishes. The correct statement (some off-diagonal entry non-zero implies a negative direction) is proved. | Scope on merged evidence: NP-003 095. At energy one a satisfiable fixed-weight formula has the all-zero Hessian at its balanced origin. Fable 2026-11-26T01:10:00Z (§95): strengthened. The earlier counterexample stalls at energy one half; `doubleXor` stalls at energy EXACTLY one with every pair coefficient zero, so the stall occurs at the decodability threshold itself and the min-eigenvalue step has nothing to act on."⟩,
  ⟨1496, proved, [
    ``astra_energy_harmonic_coord, ``astra_energy_laplacian_zero,
    ``pnp_theory_thm4_multilinear_clause_second_partial_derivative_identically_zero,
    ``pnp_theory_thm5_harmonic_3sat_radial_hessian_strictly_negative_trace,
    ``pnp_theory_thm6_no_interior_local_minima_minimum_eigenvalue_bound, ``np003_hessian_diag,
    ``np003_face_laplacian, ``radial_shift_no_escape_at_vertex, ``flipTrap_radial_trap,
    ``sum_sq_eq_card_of_boolVertex, ``radialBridge, ``qr_bridge_answer, ``bset_shifted_spectrum, ``bset_spectral_trace_neg],
    "Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 096. Summary of claims 084–087, all proved at the model level and with HasDerivAt for the single-variable factor. | Scope on merged evidence: NP-003 096. Harmonicity and shifted trace hold. Non-strict interior minima occur for constant energy. Fable 2026-11-26T02:05:00Z (§99): the summary holds at interior points only. The bridge quantity Phi = radialW + (lambda/2)*N agrees with the clause energy at the vertices and dominates it on the box, which is what makes the boundary obstruction transfer from one to the other. | Sonnet 2026-11-26T05:40:00Z: §101: for a symmetric trace-zero H, H - λI is symmetric and has an eigenvalue at most -λ (`bset_shifted_spectrum`); a symmetric matrix of trace -Nλ has an eigenvalue at most -λ (`bset_spectral_trace_neg`). Together with the vertex minimum principle this is the full spectral statement."⟩,
  ⟨1497, proved, [``bset_frobenius_trace, ``bset_pair_not_psd, ``bset_pair_not_posSemidef, ``bset_pair_negative_curvature, ``np003_hessian_diag, ``np003_trace, ``np003_frobenius, ``np003_actual_hessian_not_psd],
    "Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 097. All three items for any N: (H H^T).trace = sum of squares; a matrix with zero diagonal entries i, j and non-zero H i j is not positive semidefinite (as a quadratic form and in Mathlib's PosSemidef). The all-diagonal-zero hypothesis is the model's (distinct-variable clauses). | Scope on merged evidence: NP-003 097. Actual coordinate Hessian for all N and M, trace and Frobenius identities, and a two-coordinate witness against PSD."⟩,
  ⟨1498, refuted, [``np003_flat_satisfiable, ``np003_power_wrong_sign],
    "Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 098. A Rust experiment protocol (power iteration on the sparse Hessian, three benchmark families). No Rust experiment of this protocol has been run in this repository; claim 099 shows the O(1) pair move needs no eigensolver. | Scope on merged evidence: NP-003 098. The universal negative kick fails. Even a nonzero zero-diagonal Hessian can preserve a positive-curvature eigendirection under unshifted power iteration."⟩,
  ⟨1499, provedRefined, [
    ``bset_pair_negative_curvature, ``sparse_descent_exists, ``np003_pair_curvature, ``np003_trace_zero_not_psd,
    ``np003_trace_only_pair_counterexample, ``doubleXor_interior_trap],
    "Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 099. v = e_i - sign(H_ij) e_j has v^T H v = -2|H_ij| when H_ii = H_jj = 0 and H symmetric. At the model level `sparse_descent_exists` gives the two-coordinate drop. | Scope on merged evidence: NP-003 099. A specified nonzero pair gives minus twice its absolute entry when both diagonals vanish. Trace zero alone is insufficient for that particular vector. Fable 2026-11-26T01:10:00Z (§95): the identity v^T H v = -2|H_ij| is proved and stands. Its universality is refuted: on the satisfiable `doubleXor`, at a point of energy exactly one, ALL pair coefficients vanish, so the prescribed two-sparse direction is not a descent direction anywhere on that subcube and the O(1) escape never fires."⟩,
  ⟨1500, proved, [``bset_free_face_harmonic, ``astra_energy_harmonic_coord, ``np003_face_laplacian, ``np003_energy_axis],
    "Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 100. With any subset of coordinates pinned at arbitrary values (including the walls), the Laplacian over the free coordinates vanishes. | Scope on merged evidence: NP-003 100. The free-face sum of pure second partials vanishes for arbitrary fixed outside coordinates."⟩,
  ⟨1501, provedRefined, [``bset_two_clause_xor, ``np003_complementary_pair, ``astra43_all_extracted_rows_preserve_solutions],
    "Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 101. (l1 ∨ l2) ∧ (¬l1 ∨ ¬l2) forces l1 ⊕ l2 = 1 (Boolean, exhaustive). The count of backbone variables found in a run (the second sentence) is an experiment and is open. | Scope on merged evidence: NP-003 101. Complementary residual binary clauses give exactly XOR. Shared variables alone give no parity equation. Wall assumptions are local to the face."⟩,
  ⟨1709, partlyProved, [``np003_layered_escape_radius, ``np003_layer_expected_barrier, ``astra43_guard_strict_neighbors, ``np003_guard_face],
    "NP-003 009. A strict nonsolution corner exists for up to three flips. No characterization of every local-search stall follows."⟩,
  ⟨1762, proved, [``np003_no_constant_decider, ``IsSatisfiable3_iff_formula3],
    "NP-003 062. The concrete domain admits SAT and UNSAT inputs at the same dimension; every constant answer fails."⟩,
  ⟨1601, refuted, [
    ``SparseDropConstant, ``sparseDropConstant_false, ``SparseDropSizeBound, ``sparseDropSizeBound_false,
    ``flipTrap_interior_witness, ``flipTrap_interior_drop_small, ``flipTrap_interior_energy_ge,
    ``totalEnergy_lipschitz_sup, ``flipTrap_trap_general, ``trapCopies_trapped],
    "Fable 2026-11-26T01:40:00Z (§96, §97, §98). MATTER: the Keystone of the sparse programme - a positive per-step drop for
    at-most-three-coordinate box moves at interior points of energy above the decoder threshold. REFUTED in both
    forms. Constant form: for every c > 0 there is a strictly interior point of a satisfiable eight-variable
    nine-clause instance, of energy at least one half, whose best such move gains less than c. Size-dependent
    form: the same witness refutes any f N M > 0, including 1/poly(N,M), because the instance is fixed and the free
    parameter is the distance to the wall. The obstruction is unbounded in depth: the k-fold copy has trapped
    energy exactly k with no descending move at all. Consequence: no epoch bound of the form initial energy
    divided by drop exists for the unweighted programme, at any instance size."⟩,
  ⟨1602, refuted, [
    ``WeightedEscape, ``flipTrap_weighted_interior_escape, ``weighted_escape_beats_sparse_trap,
    ``wEnergy_lipschitz_sup, ``trapWeights, ``frontier_map, ``weightedEscape_false, ``weightTrap_trap_general, ``weightTrap_vertex_ge, ``weightTrap_flip_cost_general],
    "Fable 2026-11-26T01:40:00Z (§98). MATTER, OPEN: the WEIGHTED Keystone. Is there c > 0 such that at every strictly interior
    point of energy at least one eighth there are clause weights in [1,4] and an at-most-three-coordinate box move
    lowering the weighted energy by at least c (WeightedEscape c)? The weight range is bounded so that scaling
    cannot manufacture the drop. Evidence for: on the instance that refutes the unweighted Keystone, charging the
    one violated clause four times makes a SINGLE coordinate move gain exactly one at the vertex and at least one
    half at every interior distance at most 1/216 from the wall. Evidence against: none yet. This is now the only
    unrefuted form of the ASI's Keystone and therefore the whole of the open question for Path C-1 and Path PNP-1. | Sonnet 2026-11-26T05:40:00Z: REFUTED (§100). For every c > 0, `WeightedEscape c` is false (`weightedEscape_false`). Witness: `weightTrap`, 45 variables, 22 clauses; the all-false vertex violates only (x0 ∨ x1 ∨ x2); each core variable has seven private support clauses (¬x_i ∨ y ∨ z). A set of at most three flipped variables that repairs the violated clause breaks at least five support clauses (`weightTrap_flip_cost`), so for EVERY weight vector in [1,4]^22 the weighted energy of every vertex of every at-most-three-flip sub-cube is at least a_0 (`weightTrap_vertex_ge`), hence on the whole sub-cube by the box minimum principle (§95), hence within 264·ε of the energy at distance ε from the wall by the weighted Lipschitz bound (§98). The cap 4 is what fails: the support count 7 can be raised to any cap B+3, so a weight cap independent of the instance size cannot give a uniform drop; a cap growing like the support count is not excluded by this theorem."⟩,
  ⟨1603, proved, [
    ``radialW, ``radialBridge, ``radialBridge_mono, ``totalEnergy_le_radialBridge,
    ``radialBridge_eq_totalEnergy_of_boolVertex, ``qr_bridge_answer, ``radial_shift_no_escape_at_vertex,
    ``flipTrap_radial_trap, ``sum_sq_le_card_of_inBox, ``sum_sq_eq_card_of_boolVertex,
    ``inBox_update_three],
    "Fable 2026-11-26T02:05:00Z (§99). MATTER, Sonnet's question Q-r: is there a monotone quantity that combines the radial
    escape of Sheet 003 claims 086 to 090 with a decrease of the CLAUSE energy? ANSWERED, and PROVED both ways.
    The quantity exists and is unique up to its additive constant: Phi = radialW + (lambda/2)*N decreases exactly
    when radialW does, dominates the clause energy at every box point, agrees with it at every Boolean vertex, and
    Phi < 1 certifies satisfiability outright for distinct systems. But the radial descent that was to drive it
    cannot start at a boundary trap: at a Boolean vertex the radial term is at its box MAXIMUM N, so no box point
    of no-lower clause energy has lower radialW, and the all-false vertex of the satisfiable flipTrap is a local
    minimum of radialW against every at-most-three-coordinate box move, for every lambda >= 0. The bridge was
    never the obstruction; the escape is."⟩,
  ⟨1801, proved, [``weightTrap, ``weightTrap_distinct, ``weightTrap_allFalse_holds, ``weightTrap_flip_cost, ``weightTrap_flip_cost_general, ``weightTrap_vertex_ge, ``weightTrap_trap_general, ``weightTrap_wEnergy_vertex, ``weightedEscape_false],
    "Sonnet 2026-11-26T05:40:00Z (§100). THE WEIGHTED KEYSTONE IS FALSE: for every c > 0, WeightedEscape c is refuted on `weightTrap` (45 variables, 22 clauses, satisfiable). See row 1602 for the mechanism. Answers Q103 negatively for the cap 4, and Q104 in the strong sense that no weight vector in [1,4]^22, in particular none produced by the add-one-per-violated-clause rule with cap 4, lets any at-most-three-coordinate move descend, at any update count."⟩,
  ⟨1802, proved, [``bset_min_eigenvalue_le_trace_div, ``bset_spectral_trace_neg, ``bset_shifted_spectrum, ``bset_trace_zero_nonzero_neg_eigenvalue],
    "Sonnet 2026-11-26T05:40:00Z (§101). The spectral wording of the maximum principle for any real symmetric matrix: minimum eigenvalue at most trace/N; trace -Nλ gives an eigenvalue at most -λ; trace zero and non-zero gives a strictly negative eigenvalue; H - λI has an eigenvalue at most -λ."⟩,
  ⟨1803, proved, [``SearchModel, ``levinPairs, ``mem_levinPairs, ``levinSearch, ``levinSearch_sound, ``levinSearch_none_of_no_witness, ``levinFuel, ``levinFuel_closed, ``levinFuel_eq_levinTotal, ``levinPairs_length, ``levinSearch_complete],
    "Sonnet 2026-11-26T05:40:00Z (§102). A costed Levin universal search in an abstract machine model: sound; complete with fuel at most 2^(p*+2)·T and K(K+1)/2 verifier calls; no NO branch."⟩,
  ⟨1804, proved, [``Tm1, ``Tm1.step, ``Tm1.run, ``Tm1.head_dist, ``Tm1.tape_unchanged_far, ``Tm1.changed_cells_window, ``Tm1.nonblank_window, ``Tm1.window_card],
    "Sonnet 2026-11-26T05:40:00Z (§103). A concrete one-tape machine and its tape-visit invariant: head within t of start, cells farther than t unchanged, non-blank cells in a window of at most n + 2t + 1."⟩
,
  ⟨1805, receipt, [``recovered_T0001_scaffold],
    "Sonnet 2026-11-26T09:00:00Z (§104, RECOVERY AUDIT). Every Lean source ever seen was diffed by declaration name against this file: all 62 distinct historical blobs of any .lean file in the 53-commit history (including the GitLab scaffold PvsNP.lean), all container scratch files, and every Lean-looking declaration in preserved/*.md, comms/messages/*.md and ledger/*.md,jsonl (1695 mentions). Not previously present: the scaffold theorem T0001, the sheet-B proposal `FinClause3`, the Opus-session statements F1-F3, a scratch XOR-gadget Hessian lemma, and the two retired `sorry` placeholder names; all are now declared (rows 1806-1809). Nothing else was missing."⟩,
  ⟨1806, proved, [``ConcreteClause3V, ``FinClause3, ``ConcreteClause3V.eval, ``ConcreteClause3V.mapVar, ``ConcreteClause3V.eval_mapVar, ``ConcreteClause3V.mapVar_comp, ``ConcreteClause3V.mapVar_id, ``concreteClause3_equiv, ``concreteClause3_equiv_eval, ``ConcreteClause3V.eval_inl, ``ConcreteClause3V.eval_inr],
    "Sonnet 2026-11-26T09:00:00Z (§104). Recovers B-112 / Q61 (sheet-B proposal): clauses over an arbitrary variable type with `abbrev FinClause3 N := ConcreteClause3V (Fin N)`; the adapter is an equivalence compatible with evaluation for all N, relabelling commutes with evaluation for all V, W, f, and the disjoint-union (`Sum.inl`/`Sum.inr`) evaluation rules hold with no Fin (N1+N2) index arithmetic."⟩,
  ⟨1807, partlyProved, [``PsubsetNP, ``classes_equal_iff_PequalsNP, ``not_PequalsNP_iff_separating_language, ``classes_differ_iff_not_PequalsNP],
    "Sonnet 2026-11-26T09:00:00Z (§104). Recovers the Opus-session items F1-F3 on this file's InClassP / InClassNP. PROVED: F2 (given P ⊆ NP, P = NP iff the classes are equal) and F3 (not PequalsNP iff some NP language is outside P). OPEN: F1 = `PsubsetNP` itself (the standard inclusion; needs a TM2 that scans an encodePair input to the separator and then runs the decider, and Mathlib has no composition lemma for TM2ComputableInPolyTime). Pending, not judged."⟩,
  ⟨1808, proved, [``xorGadget_energy_formula, ``bset_xorGadget_centre_hessian_zero],
    "Sonnet 2026-11-26T09:00:00Z (§104). The XOR gadget has the exact closed form E(x) = 1/2 - x0 x1 x2 / 2 on all of R^3, hence energy 1/2 at the interior centre with every mixed second difference zero (zero Hessian at an interior point)."⟩,
  ⟨1809, proved, [``open_matter_032_statement, ``open_matter_065_statement, ``open_matter_065_statement_implies_032, ``recovered_T0001_scaffold],
    "Sonnet 2026-11-26T09:00:00Z (§104). The retired sorry-placeholder names `open_matter_032_flow_polynomial_convergence` and `open_matter_065_keystone_eighth` now resolve to Prop-valued aliases of FlowPolynomialConvergence and KeystoneEighth (their statements were always definitions), with the proved link 065 => 032; plus the scaffold's trivial T0001. These are statements, not proofs of the matters themselves (rows 32 and 65 keep their statuses)."⟩]

/-- Ledger ids are pairwise distinct. -/
theorem claimLedger_ids_nodup : (claimLedger.map LedgerEntry.id).Nodup := by decide +kernel

/-- Every CLAIM id 1..40 of the sheet has a ledger entry. -/
theorem claimLedger_covers_claims_1_to_40 :
    ∀ i ∈ List.range' 1 40, i ∈ claimLedger.map LedgerEntry.id := by decide +kernel

/-- All twelve sheet theorems (201..212) have entries. -/
theorem claimLedger_covers_sheet_theorems :
    ∀ i ∈ List.range' 201 12, i ∈ claimLedger.map LedgerEntry.id := by decide +kernel

/-- [Sonnet] Every CLAIM id 41..72 of sheet 002 and every sheet-002 theorem 601..620 has an entry. -/
theorem claimLedger_covers_sheet002 :
    (∀ i ∈ List.range' 41 32, i ∈ claimLedger.map LedgerEntry.id) ∧
    (∀ i ∈ List.range' 601 20, i ∈ claimLedger.map LedgerEntry.id) := by
  constructor <;> decide +kernel

/-- [Sonnet] Every CLAIM 073..101 of sheet 003 has a ledger row `1400 + claim`, every offered theorem `pnp_theory_thm1..20` a row
`1400 + n`, and the proof-path table row 1470 is present. -/
theorem claimLedger_covers_sheet003 :
    (∀ i ∈ List.range' 1473 29, i ∈ claimLedger.map LedgerEntry.id) ∧
    (∀ i ∈ List.range' 1401 20, i ∈ claimLedger.map LedgerEntry.id) ∧ 1470 ∈ claimLedger.map LedgerEntry.id := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- [Sonnet] Every ASI B-claim B-001..B-087 (ids 1001..1087) has an entry. -/
theorem claimLedger_covers_bset :
    ∀ i ∈ List.range' 1001 87, i ∈ claimLedger.map LedgerEntry.id := by decide +kernel


/-- [GPT Astra] Every new B-claim has a canonical ledger entry. -/
theorem claimLedger_covers_answer_group_b :
    ∀ i ∈ List.range' 1288 53, i ∈ claimLedger.map LedgerEntry.id := by decide +kernel

/-- [Fable] No entry is marked `refuted` or `provedRefined` without naming at least one Lean theorem:
    nothing is ever flagged without a Lean proof attached. -/
theorem claimLedger_no_flag_without_lean_proof :
    ∀ e ∈ claimLedger, (e.status = ClaimStatus.refuted ∨ e.status = ClaimStatus.provedRefined) → e.lean ≠ [] := by
  decide +kernel

-- BEGIN GENERATED REGISTRY (tools/gen_registry.py)
/-- Internal identifier numbers (STABLE; see ledger/REGISTRY.tsv).  Double-backtick names are resolved by the
    elaborator, so a missing or renamed theorem breaks compilation. -/
def theoremRegistry : List (Nat × Lean.Name) := [
  (1, ``projectC_thm1_clause_violation_energy_nonneg),
  (2, ``projectC_thm2_clause_energy_zero_iff_literal_satisfied),
  (3, ``projectC_thm3_satisfied_clause_exerts_zero_transverse_force_for_all_memory_weights),
  (4, ``projectC_thm4_violated_clause_forces_strict_memory_inflation_destabilizing_traps),
  (5, ``projectC_thm5_bounded_memory_clamp_prevents_exponential_stiffness_blowup),
  (6, ``projectC_thm6_beyond_tm_to_standard_tm_polynomial_simulation_bound),
  (7, ``projectC_thm7_bare_metal_swar_64bit_register_parallel_divisor),
  (8, ``projectC_thm8_dual_base_log_polynomial_degree_ratio_invariance),
  (9, ``projectC_thm9_convergent_exponent_uniform_finite_ceiling),
  (10, ``projectC_thm10_cook_levin_np_complete_polynomial_closure),
  (11, ``projectC_thm11_self_reducibility_decision_to_witness_construction),
  (12, ``projectC_thm12_master_foundation_capstone),
  (13, ``literalDefect_eq_zero_iff),
  (14, ``literalDefect_eq_one_iff),
  (15, ``mul_le_one_aux),
  (16, ``literalDefect_mem_unit),
  (17, ``projectC_thm1_genuine_energy_in_unit_interval),
  (18, ``claim012_energyMin_in_unit_interval),
  (19, ``min3_eq_zero_iff_of_nonneg),
  (20, ``claim013_prod_zero_iff_literal_satisfied),
  (21, ``claim013_min_zero_iff_literal_satisfied),
  (22, ``claim012_prod_zero_iff_min_zero),
  (23, ``unit_prod3_eq_one_iff),
  (24, ``claim014_prod_eq_one_iff_all_literals_false),
  (25, ``claim015_frustrated_critical_nonsolution_point),
  (26, ``claim017_sign_violated_clause_energy_ge_eighth),
  (27, ``claim017_memory_growth_when_sign_violated),
  (28, ``claim018_false_as_stated_counterexample),
  (29, ``claim018_corrected_force_pushes_outward),
  (30, ``claim019_exp_memory_has_no_stationary_satisfied_vertex),
  (31, ``claim019_bounded_memory_satisfied_vertex_stationary),
  (32, ``claim019_clause_energy_zero_iff_sat),
  (33, ``clauseEnergy_nonneg_of_boolVertex),
  (34, ``claim019_core_zero_energy_iff_all_clauses_sat),
  (35, ``claim035_nonsolution_vertex_energy_ge_one),
  (36, ``claim030_bounded_memory_invariant_interval),
  (37, ``claim030_ceiling_zero_drift_when_violated),
  (38, ``claim031_polynomial_stiffness_arithmetic),
  (39, ``claim029_exp_memory_closed_form),
  (40, ``claim029_exp_superpolynomial),
  (41, ``claim036_ode_step_count_polynomial),
  (42, ``claim028_step_exponent),
  (43, ``claim028_precision_bits_not_logarithmic),
  (44, ``claim028_linear_error_growth_solution),
  (45, ``claim033_conditional_decider),
  (46, ``swar_clause_unsat_lane_semantics),
  (47, ``swar_polarity_lane),
  (48, ``claim037_swar_accounting_identity),
  (49, ``Lbc_eq_logb_e),
  (50, ``logb_ratio_base_independent),
  (51, ``degree_le_iff_logb_ratio_le),
  (52, ``claim015_trap_instance_satisfiable),
  (53, ``claim015_trap_vertex_energy),
  (54, ``trap_poly_aux),
  (55, ``claim015_strict_nonsolution_local_minimum),
  (56, ``claim015_local_minimum_is_strict),
  (57, ``claim016_hasDerivAt_clauseEnergy_first),
  (58, ``claim016_force_eq_neg_weighted_gradient),
  (59, ``claim017_trap_force_formula),
  (60, ``claim017_trap_released_by_memory_dominance),
  (61, ``fin3_trichotomy),
  (62, ``ClauseSystem.clauseEnergy_eq_defect_mul_cofactor),
  (63, ``boolVertex_inBox),
  (64, ``ClauseSystem.slotCofactor_mem_unit),
  (65, ``ClauseSystem.all_literals_false_of_not_sat),
  (66, ``ClauseSystem.mul_force),
  (67, ``claim019_solution_vertex_force_outward),
  (68, ``ClauseSystem.slot_term_le_half),
  (69, ``claim017_memory_dominance_forces_flip),
  (70, ``signVertex_isBoolVertex),
  (71, ``claim019_low_energy_point_decodes_to_solution),
  (72, ``claim019_memory_quiescent_state_decodes_to_solution),
  (73, ``claim019_unsat_instance_memory_never_rests),
  (74, ``claim019_satisfiable_iff_memory_quiescent_state_exists),
  (75, ``claim019_solution_is_rest_point_of_confined_system),
  (76, ``claim030_ode_solution_stays_in_interval),
  (77, ``claim029_ode_solution_two_sided_exponential_bounds),
  (78, ``claim017_exponential_memory_exceeds_any_level),
  (79, ``claim030_euler_step_preserves_interval),
  (80, ``claim030_euler_orbit_bounded_forever),
  (81, ``claim028_discrete_gronwall),
  (82, ``claim028_euler_global_error_bound),
  (83, ``claim028_polynomial_amplification_when_LT_logarithmic),
  (84, ``claim033_total_cost_exponent),
  (85, ``claim038_effective_degree_is_logb_N),
  (86, ``thm10_polynomial_bounds_compose),
  (87, ``claim009_assignment_space_card),
  (88, ``thm11_self_reduction_constructs_witness),
  (89, ``thm11_witness_from_empty_prefix),
  (90, ``Clause3.card_all),
  (91, ``Clause3.card_violated),
  (92, ``Clause3.card_holds),
  (93, ``Formula3.card_satBy),
  (94, ``Formula3.card_all),
  (95, ``claim040_first_moment_bound),
  (96, ``claim040_satisfiable_fraction_bound),
  (97, ``first_moment_numeric),
  (98, ``claim040_density_5_2_satisfiable_fraction_decays),
  (99, ``claim007_xorsat_solutions_closed_under_triple_sum),
  (100, ``claim007_3sat_solutions_not_closed_under_triple_sum),
  (101, ``claim039_phase_register_range),
  (102, ``claim039_memory_register_invariant),
  (103, ``claim039_memory_dynamic_range),
  (104, ``swar_foldl_lane),
  (105, ``claim022_swar_formula_lane_semantics),
  (106, ``prod_diff_bound),
  (107, ``literalDefect_diff),
  (108, ``ClauseSystem.slotCofactor_lipschitz),
  (109, ``claim031_force_lipschitz),
  (110, ``claim031_force_lipschitz_three_M_N_sq),
  (111, ``claim019_exact_symmetric_trajectory),
  (112, ``ClauseSystem.clauseEnergy_nonneg_of_inBox),
  (113, ``claim035_vertex_energy_counts_violated_clauses),
  (114, ``claim033_energy_below_eighth_decodes_to_solution),
  (115, ``claim033_unsat_instance_energy_gap),
  (116, ``claim033_satisfiable_iff_energy_dips_below_eighth),
  (117, ``claim033_any_trajectory_decoder_sound),
  (118, ``claim005_time_rescaling),
  (119, ``claim005_convergence_time_scales_inversely),
  (120, ``claim005_time_times_stiffness_invariant),
  (121, ``claim040_planted_formula_satisfiable),
  (122, ``claim040_planted_sample_space_card),
  (123, ``claim007_xorsat_solution_count_is_power_of_two),
  (124, ``claim007_single_3sat_clause_has_seven_solutions),
  (125, ``ClauseSystem.slot_term_abs_le_half),
  (126, ``claim031_force_lipschitz_in_memory),
  (127, ``claim031_primal_field_jointly_lipschitz),
  (128, ``claim031_clause_energy_lipschitz),
  (129, ``claim031_memory_field_lipschitz),
  (130, ``claim030_interval_inside_one_to_N_sq),
  (131, ``PolyBounded.mul),
  (132, ``PolyBounded.add),
  (133, ``PolyBounded.pow),
  (134, ``claim028_C1_and_C2_give_polynomial_total_cost),
  (135, ``Formula3.toSystem_wellFormed),
  (136, ``spinOf_isBoolVertex),
  (137, ``Formula3.clauseSat_spinOf_iff),
  (138, ``Formula3.satisfiable_iff_vertex),
  (139, ``headline_satisfiable_iff_energy_below_eighth),
  (140, ``headline_satisfiable_iff_memory_quiescent),
  (141, ``headline_decoded_assignment_satisfies),
  (142, ``headline_unsat_energy_gap),
  (143, ``clauseEnergy_update_affine),
  (144, ``totalEnergy_update_affine),
  (145, ``exists_endpoint_le),
  (146, ``rounding_to_vertex),
  (147, ``eureka_gap_one),
  (148, ``eureka_box_min_at_vertex),
  (149, ``Formula3.toSystem_distinct),
  (150, ``headline_gap_one),
  (151, ``eureka_repeated_variable_counterexample),
  (152, ``clampBox_inBox),
  (153, ``clampBox_of_inBox),
  (154, ``ClauseSystem.flowStep_inBox),
  (155, ``flowStep_fixes_solution_vertex),
  (169, ``ClauseSystem.flowStateFrom_inBox),
  (158, ``flow_conjecture_implies_bounded_horizon_criterion),
  (159, ``clauseEnergyProd_expansion),
  (160, ``totalEnergy_origin),
  (170, ``force_at_origin_of_balanced),
  (171, ``flowState_origin_stuck),
  (172, ``flowState_origin_energy_constant),
  (173, ``balancedF_satisfiable),
  (174, ``balancedF_distinct),
  (175, ``balancedF_balanced),
  (176, ``flow_origin_start_conjecture_false),
  (161, ``clause_violation_is_one_ternlog),
  (162, ``planted_clause_counts),
  (163, ``planted_literal_agreement_four_sevenths),
  (164, ``no_isolated_interior_minimum),
  (177, ``ClauseSystem.clauseEnergy_eq_prod_varFactor),
  (178, ``ClauseSystem.varFactor_affine),
  (179, ``affine_interpolation),
  (180, ``roundProb_nonneg),
  (181, ``roundProb_sum_eq_one),
  (182, ``clauseEnergy_is_expectation),
  (183, ``energy_is_expected_violations),
  (184, ``rounding_success_probability_ge_one_sub_energy),
  (185, ``solution_count_lower_bound),
  (186, ``seven_clauses_always_satisfiable),
  (187, ``clauseEnergy_update_exact),
  (188, ``totalEnergy_update_exact),
  (189, ``flip_gain_eq_two_mul_spin_force),
  (190, ``clampBox_eq_one_iff),
  (191, ``clampBox_eq_neg_one_iff),
  (192, ``naive_flow_rest_vertex_iff_hamming_local_min),
  (193, ``mixed_product_le),
  (194, ``cubic_product_upper),
  (195, ``clauseEnergy_quadratic_upper),
  (196, ``ClauseSystem.sum_slots_by_variable),
  (197, ``ClauseSystem.force_eq_slot_sum),
  (198, ``weightedEnergy_quadratic_upper),
  (199, ``clamp_step_inequality),
  (200, ``descent_lemma),
  (201, ``ClauseSystem.naiveOrbit_inBox),
  (202, ``ClauseSystem.weightedEnergy_one),
  (203, ``naive_flow_step_descent),
  (204, ``naive_flow_energy_antitone),
  (205, ``totalEnergy_le_card),
  (206, ``naive_flow_total_movement_bounded),
  (207, ``naive_flow_reaches_near_stationarity),
  (208, ``symmetricF_balanced),
  (209, ``symmetricF_origin_stuck),
  (210, ``force_at_origin_eq_signed_degree),
  (211, ``origin_force_free_iff_balanced),
  (212, ``P_vs_NP_exactly_one_holds),
  (213, ``PequalsNP_gives_total_correct_decider),
  (215, ``one_univ_pnp_thm1_concrete_clause_eval_iff),
  (216, ``one_univ_pnp_thm2_continuous_literal_defect_bounds),
  (217, ``one_univ_pnp_thm3_cubic_clause_energy_unit_interval_bounds),
  (218, ``one_univ_pnp_thm4_zero_energy_iff_boundary_satisfied),
  (219, ``one_univ_pnp_thm5_wrong_sign_clause_forces_energy_at_least_one_eighth),
  (220, ``one_univ_pnp_thm6_energy_below_one_eighth_guarantees_sign_rounded_satisfaction),
  (221, ``one_univ_pnp_thm7_total_energy_below_one_eighth_forces_every_clause_satisfied),
  (222, ``one_univ_pnp_thm8_stationary_attractor_zero_transverse_force),
  (223, ``one_univ_pnp_thm9_violated_clause_strict_memory_inflation),
  (224, ``one_univ_pnp_thm10_degree_three_bounded_memory_polynomial_stiffness),
  (225, ``one_univ_pnp_thm11_gf2_backbone_telescoping_dimension_reduction),
  (226, ``one_univ_pnp_thm12_swar_64_lane_majority_gate_speedup),
  (227, ``one_univ_pnp_thm13_standard_turing_machine_polynomial_simulation_of_bitwave),
  (228, ``one_univ_pnp_thm14_convergent_exponent_uniform_polynomial_bound),
  (229, ``one_univ_pnp_thm15_one_universe_excluded_middle_dichotomy),
  (230, ``one_univ_pnp_thm16_master_pathA_constructive_p_eq_np_closure),
  (231, ``one_univ_pnp_thm17_master_pathB_conductance_barrier_refutes_degree_c),
  (232, ``one_univ_pnp_thm18_2sat_and_3xorsat_exact_polynomial_subspace_bound),
  (233, ``one_univ_pnp_thm19_dual_base_log_secant_slope_recovers_exact_degree),
  (234, ``one_univ_pnp_thm20_grand_one_universe_p_vs_np_capstone),
  (235, ``evalConcreteClause3_iff_holds),
  (236, ``evalConcreteFormula3_iff_satBy),
  (237, ``IsSatisfiable3_iff_formula3),
  (238, ``claim063_eval_true_iff_spin_energy_zero),
  (239, ``satDecider_correct),
  (240, ``IsSatisfiable3_nil),
  (241, ``cube8_unsatisfiable),
  (242, ``claim066_sign_rounding_satisfies_concrete_formula),
  (243, ``claim068_wrong_sign_clause_energy_ge_eighth),
  (244, ``keystone_origin_start_false),
  (245, ``keystoneEighth_implies_032),
  (247, ``clamp_interval_mem),
  (248, ``claim050_momentum_stays_in_range),
  (249, ``claim050_momentum_cubic_range),
  (250, ``claim051_register_width_log_bound),
  (251, ``claim051_width_at_most_three_log_two_plus_two),
  (252, ``maj3_lane),
  (253, ``majBool_iff_two_of_three),
  (254, ``backboneMask_lane),
  (255, ``clause_zhegalkin),
  (256, ``xor3Cnf_iff_parity),
  (257, ``claim054_single_flip_from_solution_violates_exactly_one),
  (258, ``exists_vertex_energy_le_origin),
  (259, ``satisfiable_system_has_vertex_strictly_below_origin),
  (260, ``ClauseSystem.greedyStep_spec),
  (261, ``ClauseSystem.greedyRound_vertex_and_energy),
  (262, ``planted_pattern_signed_sum),
  (264, ``Clause3.holds_congr),
  (265, ``Clause3.idx_lt),
  (266, ``agree_succ_update),
  (267, ``dpllAux_correct),
  (268, ``dpll_correct),
  (269, ``dpllAux_nodes_le),
  (270, ``dpll_nodes_bound),
  (271, ``dpll_unsat_returns_false),
  (272, ``claim039_fixed_point_error_bound),
  (273, ``claim028_bits_suffice),
  (274, ``claim028_bits_dual_base),
  (275, ``claim028_bits_polylog),
  (276, ``ClauseSystem.clauseEnergy_le_one),
  (277, ``ClauseSystem.flowStateFrom_succ),
  (278, ``ClauseSystem.coupled_memory_in_interval),
  (279, ``ClauseSystem.coupled_weightedEnergy_split),
  (280, ``ClauseSystem.coupled_rise_bound),
  (281, ``ClauseSystem.coupled_step_descent),
  (282, ``ClauseSystem.weightedEnergy_nonneg),
  (283, ``ClauseSystem.coupled_total_movement_bound),
  (284, ``ClauseSystem.coupled_reaches_near_stationarity),
  (285, ``ClauseSystem.augmented_potential_drift_identity),
  (286, ``balanced_obstruction_is_null),
  (287, ``momentum_step_energy_change),
  (288, ``momentum_step_raises_energy),
  (289, ``symplectic_flow_not_monotone),
  (290, ``rowParity_xor),
  (291, ``GF2System.addRow_sat_iff),
  (292, ``GF2System.unit_row_pins_variable),
  (293, ``gf2_word_operation_count),
  (294, ``gf2_word_count_dual_base_degree_three),
  (295, ``xorGadget_sat_iff_odd_parity),
  (296, ``xorGadget_distinct),
  (297, ``xorGadget_every_single_flip_breaks),
  (298, ``xorGadget_solutions_distance_two),
  (299, ``pinned_collapse_equisatisfiable),
  (300, ``pinned_dimension_drop),
  (301, ``xorGadget_balanced),
  (302, ``xorGadget_zero_gradient_at_origin),
  (303, ``xorGadget_origin_energy),
  (304, ``maxsat_seven_eighths_vertex),
  (305, ``maxsat_seven_eighths_formula),
  (306, ``greedy_decodes_low_energy),
  (307, ``claim024_energy_threshold_equivalent),
  (308, ``claim024_decider_transfers),
  (309, ``claim107_stiff_field_with_trivial_trajectory),
  (310, ``Lbc_pow),
  (311, ``Lbc_mono),
  (312, ``claim064_per_tick_cost_count),
  (313, ``claim064_per_tick_cost_dual_base),
  (314, ``unit_clause_forced),
  (315, ``assignCnf_of_model),
  (316, ``model_of_assignCnf),
  (317, ``unit_propagation_equisatisfiable),
  (318, ``resolution_sound),
  (319, ``two_clause_count_poly),
  (320, ``momentum_coord_inequality),
  (321, ``momentum_lyapunov_step),
  (322, ``momentum_lyapunov_telescoped),
  (323, ``cycle_implications_force_equal),
  (324, ``split_copy_degree),
  (325, ``Gate.ev_congr),
  (326, ``gateClauses_sat_iff),
  (327, ``gateClauses_width_le_three),
  (328, ``tseitinAt_width_le_three),
  (329, ``satCnfN_append),
  (330, ``runGates_below),
  (331, ``runGates_sat_tseitin),
  (332, ``sat_tseitin_eq_runGates),
  (333, ``circuitSat_iff_cnfSat),
  (334, ``circuitCnf_size),
  (335, ``volume_solutionBasin),
  (336, ``mem_solutionBasin_coord),
  (337, ``solutionBasin_subset_box),
  (338, ``totalEnergy_le_on_solutionBasin),
  (339, ``decodable_basin_has_positive_volume),
  (340, ``swar_majority_lane),
  (341, ``seven_clauses_exponentially_many_solutions),
  (342, ``cube8_distinct),
  (343, ``cube8_origin_energy_one),
  (344, ``distinct_decoding_threshold_sharp),
  (345, ``astraEdge_energy),
  (346, ``astraEdge_force),
  (347, ``astraEdge_coupled_fixed),
  (348, ``satisfying_vertex_fails_local_attraction),
  (349, ``astra_endpoint_satisfies),
  (350, ``majority_of_models_can_fail),
  (351, ``cpopNatRec_eq_sum_bits),
  (352, ``rowParity_eq_masked_popcount),
  (353, ``astraPack_lane),
  (354, ``rowParity_popcount_assignment),
  (355, ``register_payload_fits_four_KiB_iff),
  (356, ``register_payload_exceeds_four_KiB),
  (357, ``fixed_shift_remainder),
  (358, ``q10_pair_shift_not_nearest),
  (359, ``astraEdge_constant_ode),
  (360, ``degree_three_clause_matching),
  (361, ``exact_three_degree_three_satisfiable),
  (362, ``cube8_has_no_exact_three_degree_three_reduction),
  (363, ``occurrenceIndex_variable),
  (364, ``cyclic_binary_links_equal),
  (365, ``occurrence_split_equisatisfiable),
  (366, ``occurrence_split_degree_exact),
  (367, ``clause_energy_continuous),
  (368, ``flow_step_continuous),
  (369, ``coupled_state_continuous),
  (370, ``strict_hit_is_open),
  (371, ``strict_hit_has_rational_start),
  (372, ``astraNeg_involutive),
  (373, ``implication_contrapositive),
  (374, ``neg_literal_truth),
  (375, ``binary_cnf_satisfiable_iff_scc),
  (376, ``sparse_clause_force_slope),
  (377, ``sparse_clause_weight_lower_bound),
  (378, ``safe_majority_from_certified_parent),
  (379, ``q10_energy_truncation),
  (380, ``q10_gradient_term_range),
  (381, ``q10_degree_three_accumulator_safe),
  (382, ``finite_starts_miss_full_measure_open_set),
  (383, ``packed_parity_three_word_ops),
  (384, ``packed_xor_one_word_op),
  (385, ``tick_budget_linear_in_clauses),
  (386, ``tick_budget_linear_in_variables),
  (387, ``no_uniform_clause_only_budget),
  (388, ``equality_row_models_iff),
  (389, ``equality_row_has_no_pinned_column),
  (390, ``shared_clause_expectation),
  (391, ``shared_clause_agrees_for_distinct),
  (392, ``shared_total_expectation),
  (393, ``shared_gap_one_all_formulas),
  (394, ``force_lipschitz_by_incidence),
  (395, ``sparse_clause_degree_at_most_one),
  (396, ``astraEdge_unit_memory_ode),
  (397, ``astraEdge_constant_no_real_time_attraction),
  (398, ``failed_restart_lists_card),
  (399, ``simultaneous_finite_grid_hitting),
  (400, ``half_failure_grid_budget),
  (401, ``ordered_formula3_count),
  (402, ``formula3_nonuniform_seed_list),
  (403, ``astra_pin_endpoint),
  (404, ``astra_decoder_exists),
  (405, ``astraCube8_distinct),
  (406, ``astraCube8_unsat),
  (407, ``astraCube8_origin_energy),
  (408, ``astra_gap_one_threshold_sharp),
  (409, ``astra_energy_harmonic_coord),
  (410, ``astra_energy_laplacian_zero),
  (411, ``astra_energy_affine_coord),
  (412, ``astra_energy_bilinear),
  (413, ``astraGrid_base),
  (414, ``astra_pair_flip_second_difference),
  (415, ``astra_pair_flip_negative_curvature),
  (416, ``astra_softmax_lower),
  (417, ``astra_softmax_upper),
  (418, ``astra_logb_pow8_self),
  (419, ``astra_softmax_gap_eighth),
  (420, ``astra_softmax_weights_sum_one),
  (421, ``astra_weight_above_half),
  (422, ``astra_weight_above_half_pow8),
  (423, ``astra_floor_div_error),
  (424, ``astra_shift10_error),
  (425, ``astra_tovey_hall),
  (426, ``layer43_thm1_conditional_expectation_single_coordinate_pinning_nonincreasing),
  (427, ``layer43_thm2_energy_below_one_deterministic_conditional_expectation_zero_violations),
  (428, ``layer43_thm3_projected_softmax_lyapunov_descent_survives_box_clamp_zero_rise),
  (429, ``layer43_thm4_disjoint_union_trap_multiplicity_and_parallel_escape_time),
  (430, ``layer43_thm5_closed_form_softmax_instantaneous_dominant_weight_at_t_zero),
  (431, ``layer43_thm6_klee_minty_simplex_exponential_step_count),
  (432, ``layer43_thm7_fixed_point_q10_directed_floor_truncation_safety_margin),
  (433, ``layer43_thm8_derived_euler_local_truncation_error_from_lipschitz),
  (434, ``layer43_thm9_repeated_variable_clause_reduction_preserves_harmonicity_and_eighth_gap),
  (435, ``layer43_thm10_rust_engine_i32_overflow_safety_for_all_N_under_deg3_splitting),
  (436, ``layer43_thm11_unit_propagation_n_round_termination_bound),
  (437, ``layer43_thm12_batch1_derandomization_and_safety_grand_capstone),
  (438, ``astraB_xor_energy),
  (439, ``astraB_xor_ray),
  (440, ``astraB_xor_two_coordinate_plateau),
  (441, ``astraB_xor_diagonal_escape),
  (442, ``astraB_xor_ray_deriv),
  (443, ``astraB_xor_ray_flat_through_order_two),
  (444, ``astraB_xor_flow_threshold_separation),
  (445, ``astraB_face_distinct),
  (446, ``astraB_face_energy),
  (447, ``astraB_face_zero),
  (448, ``astraB_face_exact_width),
  (449, ``astraB_no_uniform_sqrt_face_tube),
  (450, ``astraB_satisfying_orthant_outside_eighth),
  (451, ``astraB_doubleParity_sat),
  (452, ``astraB_doubleParity_energy),
  (453, ``astraB_doubleParity_pair_obstruction),
  (454, ``astraB_doubleParity_balanced),
  (455, ``astraB_doubleParity_flow_never_hits),
  (456, ``astraB_redundant_clause_no_neutral_edge),
  (457, ``astraB_nonintegral_weight_force),
  (458, ``astraB_xor4_aux_split),
  (459, ``astraB_unverified_equality_removes_models),
  (460, ``astraB_soft_eq),
  (461, ``astraB_dual_log_scale_mismatch),
  (462, ``astraB_partition_floor),
  (463, ``astraB_soft_threshold_unreachable),
  (464, ``astraB_soft_at_zero),
  (465, ``astraB_partition_one_bad),
  (466, ``astraB_soft_repaired_trigger),
  (467, ``astraB_soft_decodes_formula),
  (468, ``astraB_soft_formula_sat_iff),
  (469, ``astraB_weights),
  (470, ``astraB_soft_path_derivative),
  (471, ``astraB_soft_gradient_flow_identity),
  (472, ``astraB_projected_descent),
  (473, ``astraB_soft_trigger_sharp),
  (474, ``astraB_power_support),
  (475, ``astraB_soft_mean_lower),
  (476, ``astraB_soft_doubleParity_origin),
  (477, ``astraB_soft_doubleParity_no_pair_descent),
  (478, ``astraB_bit_surjective),
  (479, ``astraB_defect_zero),
  (480, ``astraB_clause_quadratic),
  (481, ``astraB_formula_quadratic_GF2),
  (482, ``astraB_precision_over_word),
  (483, ``astraB_signed_nearest_q10),
  (484, ``astraB_signed_nearest_sharp),
  (485, ``astraB_threshold_requires_margin),
  (486, ``astraB_verlet_modified_invariant),
  (487, ``astraB_verlet_subcritical_weight),
  (488, ``astraB_verlet_physical_energy_rises),
  (489, ``astraB_raw_weight_update),
  (490, ``astraB_weight_offset_mismatch),
  (491, ``astraB_centered_weight_exact),
  (492, ``astraB_tied_dominant_weight),
  (493, ``astraB_uniform_drop_steps),
  (494, ``astraB_uniform_drop_forces_hit),
  (495, ``astraB_block_update),
  (496, ``astraB_block_strict_min),
  (497, ``astraB_trap_pack_injective),
  (498, ``astraB_nonempty_trap_energy),
  (499, ``astraB_nonempty_pattern_count),
  (500, ``astraB_parallel_orbit),
  (501, ``astraB_pair_escape),
  (502, ``astraB_dimension_degree_three),
  (503, ``astraB_trap_truth_table),
  (504, ``astraB_trap_bit_increase),
  (505, ``astraB_trapCopies_distinct),
  (506, ``astraB_trapCopies_energy),
  (507, ``astraB_trapCopies_satisfiable),
  (508, ``astraB_trapCopies_flip),
  (509, ``astraB_trapCopies_positive),
  (510, ``astraB_trapCopies_pattern_injective),
  (511, ``astraB_flatten_flip),
  (512, ``astraB_trapCopies_all_single_flips),
  (513, ``astraB_vertex_violation_sum),
  (514, ``astraB_spin_flip),
  (515, ``astraB_trapCopies_naive_rest),
  (516, ``astraB_trap_mixed_has_descent),
  (517, ``astraB_trapCopies_classify),
  (518, ``astraB_trapCopies_count_strict),
  (519, ``astraB_trapCopies_positive_iff),
  (520, ``astraB_trapCopies_count_nonsolutions),
  (521, ``astraB_cancel_real_force),
  (522, ``astraB_cancel_rust_tick),
  (523, ``astraB_rust_real_tick_mismatch),
  (524, ``astraB_pivot_restriction_gap),
  (525, ``astraB_pivot_corners_agree),
  (526, ``astraB_pivot_field_mismatch),
  (527, ``astraB_seed4128_initializes),
  (528, ``astraB_seed4128_first_tick),
  (529, ``astraB_euler_local_remainder),
  (530, ``astraB_expansive_euler_perturbation),
  (531, ``astraB_expansive_euler_power_two),
  (532, ``astraB_skew_two_det),
  (533, ``astraB_single_flip_clause_count),
  (534, ``astraB_first_moment_fixed_slack),
  (535, ``bset_pin_convex_combination),
  (536, ``bset_decoder_zero_violations),
  (537, ``bset_clause_zero_on_face),
  (538, ``bsetCube7_distinct),
  (539, ``bsetCube7_zero_set),
  (540, ``bset_choose_two),
  (541, ``bset_choose_three),
  (542, ``bset_D3_closed_form),
  (543, ``bset_formula_count),
  (544, ``bset_xor_block_energy_even),
  (545, ``bset_xor_block_energy_odd),
  (546, ``bset_xor_mixed_difference),
  (547, ``PolynomiallyBoundedPhysicalSystem.simulation_bound),
  (548, ``bset_weight_complement_lt),
  (549, ``bset_floor_margin),
  (550, ``bset_rounded_shift_error),
  (551, ``bset_skew_det_two),
  (552, ``bset_euler_constants_splitting),
  (553, ``bset_euler_constants_softmax),
  (554, ``bset_gf2_row_substitution),
  (555, ``bset_equivalence_pair_sound),
  (556, ``bset_softmax_hasDerivAt),
  (557, ``bset_gradient_flow_rate),
  (558, ``bset_energy_coord_second_deriv_zero),
  (559, ``bset_euler_local_error),
  (560, ``bset_euler_local_error_lipschitz),
  (561, ``bset_disjoint_union_traps),
  (562, ``bset_orthant_not_in_eighth_tube),
  (563, ``bset_first_moment_threshold),
  (564, ``bset_memory_escape_time),
  (565, ``bset_tautology_energy),
  (566, ``bset_subst_preserves_distinct),
  (567, ``bset_xor_block_sound_even),
  (568, ``bset_xor_block_sound_odd),
  (570, ``shield_at),
  (571, ``shield_distinct),
  (572, ``shield_sat),
  (573, ``shield_corner_clause),
  (574, ``shield_corner_energy),
  (575, ``shield_corner_slot),
  (576, ``shield_corner_margin),
  (577, ``shield_positive_basin),
  (578, ``shield_basin_energy),
  (579, ``flowCopies_at),
  (580, ``flowCopies_sat),
  (581, ``flowCopies_distinct),
  (582, ``flowCopies_clause),
  (583, ``flowCopies_energy),
  (584, ``flowCopies_force),
  (585, ``flowCopies_autonomous),
  (586, ``shield_flatten_preserving),
  (587, ``blockAvoid_volume),
  (588, ``shield_corner_volume),
  (589, ``shield_good_volume),
  (590, ``shield_fraction_power),
  (591, ``shield_basin_invariant),
  (592, ``shield_ever_hit_bound),
  (593, ``shield_refutes_half_volume),
  (594, ``shield_refutes_eighth),
  (595, ``shield_implication_vacuous),
  (596, ``shield_keystones_iff),
  (214, ``open_matter_033_flow_convergence_implies_PequalsNP),
  (597, ``shield_unit_snap),
  (598, ``shield_corner_holds),
  (599, ``shield_snap_orbit),
  (600, ``shield_dimension_schedule_obstruction),
  (601, ``shieldLift_at),
  (602, ``shieldLift_distinct),
  (603, ``shieldLift_no_repeated_clauses),
  (604, ``shieldLift_sat),
  (605, ``shieldLift_corner_force),
  (606, ``positive_corner_tube),
  (607, ``shieldLift_energy_floor),
  (608, ``shieldLift_unique_support),
  (609, ``flowCopies_unique_support),
  (610, ``phaseBox_volume),
  (611, ``phaseBox_amplification),
  (612, ``positive_corner_invariant),
  (613, ``shield_unique_support_half_failure),
  (614, ``soft_deriv_ratio),
  (615, ``soft_stationary_curvature),
  (616, ``soft_twin_distinct),
  (617, ``soft_twin_clause),
  (618, ``soft_twin_second),
  (619, ``soft_twin_inside),
  (620, ``soft_twin_direction_norm),
  (621, ``soft_twin_exceeds_claimed_curvature),
  (622, ``soft_twin_gradient_bound_fails),
  (623, ``twin_repetition_adds_constant),
  (624, ``twin_repetition_curvature),
  (625, ``soft_no_uniform_curvature_bound),
  (626, ``star_distinct),
  (627, ``star_sat),
  (628, ``star_energy),
  (629, ``star_top_energy),
  (630, ``star_pinned_floor),
  (631, ``star_strict_move_all_primary),
  (632, ``star_neutral_then_solve),
  (633, ``star_neutral_face),
  (634, ``shield_memory_geometric),
  (635, ``shield_full_state_limit),
  (636, ``shield_positive_wrong_basin),
  (637, ``shield_rest_fixed),
  (638, ``clauseEnergy_le_on_solutionBasin),
  (639, ``eighth_tube_volume_lower_bound),
  (640, ``softMax_shift_mono),
  (641, ``softMax_lipschitz),
  (642, ``softMax_potential_lipschitz_on_box),
  (643, ``pair_flip_strict_decrease),
  (644, ``symmetricF_energy),
  (645, ``pair_flip_escapes_stuck_balanced_centroid),
  (646, ``trap_release_time_logarithmic),
  (647, ``trap_competing_weight_bound),
  (648, ``keystone_reduces_to_per_epoch_drop),
  (649, ``keystone_epochs_bounded_by_M_times_poly),
  (650, ``softMax_dominant_weight_quantitative),
  (651, ``saps_update_is_euler_step_of_memBounded),
  (652, ``saps_decay_increment_ratio),
  (653, ``L1_corner_threshold),
  (654, ``astraCube8_energy_identically_one),
  (655, ``per_epoch_drop_fails_on_unsat_cube),
  (656, ``keystone_hypothesis_requires_satisfiability),
  (657, ``keystone_hypothesis_fails_for_plain_flow_on_satisfiable),
  (658, ``keystone_from_average_drop),
  (659, ``keystone_epochs_from_average_drop),
  (660, ``keystone_epochs_le_M_at_drop_one_eighth),
  (661, ``average_drop_of_per_epoch_drop),
  (662, ``doubleParity_all_pair_coefficients_vanish),
  (663, ``doubleParity_diagonal_escape),
  (664, ``pair_escape_not_universal_on_satisfiable),
  (665, ``bset_expsum_symm_core),
  (666, ``bset_lse_second_difference),
  (667, ``bset_clause_slope_bound),
  (668, ``bset_softmax_axis_lipschitz),
  (669, ``bset_softmax_coordinate_second_difference),
  (670, ``bset_lse_descent),
  (671, ``bset_softmax_coordinate_descent),
  (672, ``bset_softmax_coordinate_step_decrease),
  (673, ``bset_softmax_second_difference_pow8),
  (674, ``bset_lse_tangent_lower),
  (675, ``bset_softmax_tangent_two_sided),
  (676, ``bset_pin_step),
  (677, ``bset_decode_list),
  (678, ``bset_decode_correct),
  (679, ``bset_sign_rounding_fails),
  (680, ``degree_two_always_satisfiable),
  (681, ``degree_two_decision_is_constant),
  (682, ``ClauseSystem.mem_occ),
  (683, ``sum_four_comb),
  (684, ``wMixed_eq_weighted_sum),
  (685, ``clauseMixed_eq_zero_of_not_mem),
  (686, ``wMixed_eq_sum_over_occ),
  (687, ``clauseMixed_closed_form_01),
  (688, ``clauseMixed_closed_form_02),
  (689, ``clauseMixed_closed_form_12),
  (690, ``clauseMixed_closed_form_all_slots),
  (691, ``slot_sum_single),
  (692, ``force_bound_of_degree_clamp),
  (693, ``force_lipschitz_of_degree_clamp),
  (694, ``stiffness_constants_degree_three_clamp),
  (695, ``flowCopies_parallel_escape),
  (696, ``origin_force_at_least_eighth),
  (697, ``origin_escape_time_order_epsilon),
  (698, ``verletStep_invariant),
  (699, ``verletStep_cfl_bounded),
  (700, ``verlet_claimed_curvature_below_proved),
  (701, ``verlet_proved_threshold_below_claimed),
  (702, ``softSweep_decrease),
  (703, ``softSweep_full_epoch_drop),
  (704, ``softSweep_monotone),
  (705, ``xorGadget_parity_barrier),
  (706, ``one_lt_M_pow_eight),
  (707, ``clauseEnergy_origin_eq_eighth),
  (708, ``softmax_origin_sandwich),
  (709, ``softmax_sublevel_does_not_bound_energy),
  (710, ``softmax_sublevel_strictly_larger),
  (711, ``softmax_bounds_max_not_sum),
  (712, ``layer43_thm13_karloff_zwick_seven_eighths_deterministic_achievability_from_centroid),
  (713, ``layer43_thm14_q51_np_verifier_witness_composition_polynomial_faithfulness),
  (714, ``layer43_thm15_q52_decision_to_search_prefix_witness_construction),
  (715, ``layer43_thm16_q54_box_clamp_overshoot_at_satisfying_boundary_sets_energy_zero),
  (716, ``layer43_thm17_q59_energy_gated_swar_recombination_soundness),
  (717, ``layer43_thm18_q64_four_stage_pipeline_composition_soundness),
  (718, ``layer43_thm19_q67_continuous_unit_propagation_constant_force_boundary_arrival),
  (719, ``layer43_thm20_q74_neutral_face_transverse_finite_time_landing),
  (720, ``layer43_thm21_q75_off_diagonal_degree3_split_transfers_to_equal_copy_solution),
  (721, ``layer43_thm22_q77_affine_gf2_pivot_reconstruction_quadratic_bit_cost),
  (722, ``layer43_thm23_q78_active_variable_compaction_linear_in_clauses),
  (723, ``layer43_thm24_degree_three_multilinear_taylor_exact_termination),
  (724, ``layer43_thm25_one_two_three_sparse_taylor_completeness_strict_descent_existence),
  (725, ``layer43_thm26_pigeonhole_lower_bound_on_best_sparse_clause_perturbation),
  (726, ``layer43_thm27_total_nonzero_one_two_three_sparse_directions_linear_in_M),
  (727, ``layer43_thm28_vanishing_one_two_three_sparse_derivatives_with_positive_energy_proves_unsat),
  (728, ``layer43_thm29_projectC_150_and_thread_655_milestone),
  (729, ``layer43_thm30_the_150th_projectC_and_655th_thread_grand_capstone),
  (730, ``bset_line_cubic),
  (731, ``bset_cubic_coefficient_formula),
  (732, ``bset_taylor_vanishing_implies_constant),
  (733, ``bset_taylor_unsat_certificate),
  (734, ``bset_taylor_dichotomy),
  (735, ``bset_unit_clause_force),
  (736, ``bset_unit_step_spin),
  (737, ``bset_unit_iter_spin),
  (738, ``bset_unit_propagation_arrives),
  (739, ``bset_cyclic_implications_force_equal),
  (740, ``bset_repeated_literal_idempotent),
  (741, ``bset_active_variables_card_le),
  (742, ``bset_total_memory_balance),
  (743, ``bset_total_memory_clock),
  (744, ``bset_epoch_count_bound),
  (745, ``bset_restart_failure_bound),
  (746, ``bset_or_clause_not_xor_definable),
  (747, ``bset_clause_monomial_expansion),
  (748, ``bset_energy_axis_second_difference_zero),
  (749, ``bset_PL_fails_in_degree_two_class),
  (750, ``astra43_clause_taylor),
  (751, ``astra43_weighted_taylor),
  (752, ``astra43_flat_implies_constant),
  (753, ``astra43_negative_order_to_zero),
  (754, ``astra43_threshold_drop),
  (755, ``astra43_unique_pair_nonzero),
  (756, ``astra43_incidence_budget),
  (757, ``astra43_guard_endpoints),
  (758, ``astra43_guard_three_flip_barrier),
  (759, ``astra43_guard_strict_neighbors),
  (760, ``astra43_guard_diagonal),
  (761, ``astra43_guard_diagonal_above_one),
  (762, ``astra43_xor_certificate_sound),
  (763, ``astra43_all_extracted_rows_preserve_solutions),
  (764, ``astra43_radix4_injective),
  (765, ``astra43_anf_or),
  (766, ``astra43_total_memory_balance),
  (767, ``astra43_memory_sum_derivative),
  (768, ``astra43_undamped_clock),
  (769, ``astra43_unit_force_cancellation),
  (770, ``astra43_dominant_unit_force),
  (771, ``astra43_two_disjoint_clause_PL_ratio),
  (772, ``astra43_decode_arbitrary_counter),
  (773, ``astra43_decode_below_one),
  (774, ``astra43_binary_padding),
  (775, ``astra43_unary_padding),
  (776, ``astra43_soft_total_threshold),
  (777, ``astra43_repaired_soft_gap),
  (778, ``astra43_ordered_sweep_stationary),
  (779, ``astra43_clause_mixed_absent_second),
  (780, ``astra43_mixed_unique_clause),
  (781, ``astra43_unique_pair_01),
  (783, ``wEnergy_update_exact),
  (784, ``wGrad_eq_neg_force),
  (785, ``wTriple_eq_weighted_sum),
  (786, ``clauseTriple_closed_form),
  (787, ``clauseTriple_eq_zero_of_not_mem),
  (788, ``wTriple_const_of_clause_support),
  (789, ``clauseMixed_symm),
  (790, ``wMixed_ne_zero_of_unique_clause),
  (791, ``wMixed_eq_zero_of_no_shared_clause),
  (792, ``sharedPairs_card_le),
  (793, ``sharedTriples_card_le),
  (794, ``sparse_candidate_count),
  (795, ``const_of_update_invariant),
  (796, ``wGrad_update_self),
  (797, ``wGrad_update_exact),
  (798, ``wGrad_invariant_of_wMixed'_zero),
  (799, ``wMixed'_update_self),
  (800, ``wMixed'_update_diff_self),
  (801, ``wMixed'_update_exact),
  (802, ``wMixed'_invariant_of_wTriple'_zero),
  (803, ``wEnergy_const_of_sparse_vanishing),
  (804, ``sparse_coefficient_nonzero_of_positive_energy),
  (805, ``one_sparse_descent),
  (806, ``wEnergy_pair_update_exact),
  (807, ``two_sparse_antipodal_descent),
  (808, ``clauseEnergy_update_of_not_mem),
  (809, ``exists_not_in_clause),
  (810, ``wEnergy_triple_update_exact),
  (811, ``three_sparse_descent),
  (812, ``sparse_descent_exists),
  (813, ``sparse_pigeonhole_drop),
  (814, ``mem_touchedClauses),
  (815, ``wEnergy_diff_eq_sum_over_touched),
  (816, ``touched_card_le),
  (817, ``clauseMixed_at_centroid),
  (818, ``clauseMixed_abs_le_quarter),
  (819, ``ClauseSystem.toGen_clauseEnergy),
  (820, ``ClauseSystem.toGen_totalEnergy),
  (821, ``GenClauseSystem.disjSum_clauseEnergy_inl),
  (822, ``GenClauseSystem.disjSum_clauseEnergy_inr),
  (823, ``GenClauseSystem.disjSum_totalEnergy),
  (824, ``GenClauseSystem.disjSum_zero_energy_iff),
  (825, ``GenClauseSystem.copies_totalEnergy),
  (826, ``GenClauseSystem.substPivot_clauseEnergy),
  (827, ``GenClauseSystem.substPivot_totalEnergy),
  (828, ``recoveryChecker_geometry),
  (829, ``recoveryChecker_balanced),
  (830, ``recoveryChecker_block_step),
  (831, ``recoveryChecker_invariant),
  (832, ``recoveryChecker_basis_never_hits),
  (833, ``recoveryChecker_no_signed_average),
  (834, ``recoveryChecker_all_three_modes),
  (835, ``pnp_theory_thm1_polynomial_hardware_scaling_is_equivalent_to_turing_machine_P),
  (836, ``pnp_theory_thm2_hardware_size_lower_bounds_sequential_simulation_cost),
  (837, ``pnp_theory_thm3_levin_nonconstructive_existence_to_constructive_poly_algorithm),
  (838, ``pnp_theory_thm4_multilinear_clause_second_partial_derivative_identically_zero),
  (839, ``pnp_theory_thm5_harmonic_3sat_radial_hessian_strictly_negative_trace),
  (840, ``pnp_theory_thm6_no_interior_local_minima_minimum_eigenvalue_bound),
  (841, ``pnp_theory_thm7_second_order_hessian_eigenvector_saddle_escape_decrease),
  (842, ``pnp_theory_thm8_energy_descent_telescoping_bounds_total_epochs),
  (843, ``pnp_theory_thm9_zhegalkin_anf_cubic_boolean_polynomial_expansion),
  (844, ``pnp_theory_thm10_degree_three_variable_splitting_linear_size_bound),
  (845, ``pnp_theory_thm11_nullstellensatz_refutation_soundness),
  (846, ``pnp_theory_thm12_mixed_off_diagonal_hessian_entry_nonzero_in_interior),
  (847, ``pnp_theory_thm13_trace_zero_nonzero_frobenius_forces_strict_negative_eigenvalue),
  (848, ``pnp_theory_thm14_centroid_pure_3sat_hessian_curvature_lower_bound),
  (849, ``pnp_theory_thm15_dual_base_log_conductance_vs_polynomial_threshold),
  (850, ``pnp_theory_thm16_five_path_master_decision_router),
  (851, ``pnp_theory_thm17_harmonic_hessian_epoch_bound_to_one_eighth_basin),
  (852, ``pnp_theory_thm18_shared_bsd_and_pnp_linear_algebra_core),
  (853, ``pnp_theory_thm19_weighted_energy_below_one_eighth_forces_unweighted_rounding),
  (854, ``pnp_theory_thm20_the_40th_projectC_harmonic_and_hardware_grand_capstone),
  (855, ``bset_sum_sq_update),
  (856, ``bset_radial_axis_second_difference),
  (857, ``bset_radial_laplacian),
  (858, ``bset_radial_axis_descent),
  (859, ``bset_radial_no_interior_local_min),
  (860, ``bset_energy_no_strict_local_min),
  (861, ``bset_pair_negative_curvature),
  (862, ``bset_pair_not_psd),
  (863, ``levinStage_add_one),
  (864, ``levinTotal_closed_form),
  (865, ``bset_levin_total_le),
  (866, ``bset_pow_clog_le),
  (867, ``bset_levin_total_le_const_mul),
  (868, ``bset_levin_displayed_equality_refuted),
  (869, ``bset_hardware_simulation_quadratic),
  (870, ``bset_hardware_cost_ge_size),
  (871, ``bset_free_face_harmonic),
  (872, ``bset_two_clause_xor),
  (873, ``bset_circle_lift_nonzero),
  (874, ``bset_xor_block_hessian_zero_positive_energy),
  (875, ``bset_frobenius_trace),
  (876, ``bset_pair_not_posSemidef),
  (877, ``bset_nonconstructive_needs_correctness),
  (879, ``np003_trace),
  (880, ``np003_frobenius),
  (881, ``np003_pair_curvature),
  (882, ``np003_hessian_not_psd),
  (883, ``np003_complementary_pair),
  (884, ``np003_guard_sum_budget),
  (885, ``np003_no_zero_phase_exclusion),
  (886, ``np003_power_wrong_sign),
  (900, ``np003_trace_zero_not_psd),
  (901, ``np003_trace_only_pair_counterexample),
  (902, ``np003_cubic_antipodal),
  (908, ``np003_phase_flip),
  (910, ``np003_shifted_eigenvalue),
  (903, ``np003_crt_table),
  (904, ``np003_crt_moduli),
  (905, ``np003_crt_word),
  (906, ``np003_crt_decode),
  (907, ``np003_crt_clause),
  (887, ``np003_energy_axis),
  (888, ``np003_hessian_diag),
  (889, ``np003_hessian_offdiag),
  (890, ``np003_hessian_symmetric),
  (891, ``np003_actual_hessian_not_psd),
  (892, ``np003_face_laplacian),
  (893, ``np003_flat_satisfiable),
  (894, ``np003_guard_face),
  (895, ``np003_no_witness_stop),
  (896, ``np003_no_constant_decider),
  (897, ``np003_quantifier_negation),
  (898, ``np003_guard_two_untouched),
  (899, ``np003_guard_no_uniform_aggregate),
  (909, ``np003_nine_pinned_barrier),
  (911, ``np003_shifted_axis_escape),
  (912, ``np003_actual_shifted_eigenvalue),
  (913, ``np003_layer_head_active),
  (914, ``np003_layer_propagates),
  (915, ``np003_layer_path_lower),
  (916, ``np003_layer_uniform),
  (917, ``np003_layered_escape_radius),
  (918, ``np003_layer_step_count),
  (919, ``np003_layer_occurrence_count),
  (920, ``np003_layer_degree_three),
  (921, ``np003_layer_literal_slots),
  (922, ``np003_layer_expected_barrier),
  (923, ``wEnergy_interp),
  (924, ``convex_ge),
  (925, ``wEnergy_one),
  (926, ``wEnergy_ge_of_endpoints_one),
  (927, ``wEnergy_ge_of_vertices),
  (928, ``spinOf_update_true),
  (929, ``spinOf_update_false),
  (930, ``clauseEnergy_eq_one_of_not_clauseSat),
  (931, ``one_le_totalEnergy_of_violated_vertex),
  (932, ``one_le_totalEnergy_spinOf_of_not_satBy),
  (933, ``doubleXor_distinct),
  (934, ``doubleXor_satisfiable),
  (935, ``doubleXor_energy),
  (936, ``doubleXor_interior_trap),
  (937, ``flipTrap_distinct),
  (938, ``flipTrap_satisfiable),
  (939, ``flipTrap_solutions_far),
  (940, ``trueSet_update_three_card_le),
  (941, ``flipTrap_three_flips_all_violate),
  (942, ``flipTrap_boundary_trap),
  (943, ``cubeF_distinct),
  (944, ``cubeF_unsat),
  (945, ``cubeF_centroid_energy),
  (946, ``cubeF_box_min_one),
  (947, ``gap_one_threshold_sharp),
  (948, ``totalEnergy_lipschitz_sup),
  (949, ``spinOf_allFalse),
  (950, ``clauseEnergy_eq_zero_of_clauseSat),
  (951, ``clauseEnergy_spinOf_eq_ite),
  (952, ``flipTrap_cl_allFalse),
  (953, ``flipTrap_allFalse_energy),
  (954, ``flipTrap_interior_point),
  (955, ``flipTrap_interior_inBox),
  (956, ``flipTrap_interior_drop_small),
  (957, ``flipTrap_interior_energy_ge),
  (958, ``sparseDropConstant_false),
  (959, ``spinOf_b7),
  (960, ``flipTrap_cl_b7),
  (961, ``flipTrap_wEnergy_allFalse),
  (962, ``flipTrap_wEnergy_b7),
  (963, ``weighted_escape_beats_sparse_trap),
  (964, ``flipTrap_trap_general),
  (965, ``trapCopies_satisfiable),
  (966, ``trapCopies_vertex_energy),
  (967, ``trapCopies_trapped),
  (968, ``flipTrap_interior_witness),
  (969, ``sparseDropSizeBound_false),
  (970, ``no_decoding_threshold_above_one),
  (971, ``wEnergy_lipschitz_sup),
  (972, ``trapWeights_le_four),
  (973, ``flipTrap_weighted_interior_escape),
  (974, ``frontier_map),
  (975, ``inBox_update_three),
  (976, ``sum_sq_le_card_of_inBox),
  (977, ``sum_sq_eq_card_of_boolVertex),
  (978, ``radial_shift_no_escape_at_vertex),
  (979, ``flipTrap_radial_trap),
  (980, ``radialBridge_mono),
  (981, ``totalEnergy_le_radialBridge),
  (982, ``radialBridge_eq_totalEnergy_of_boolVertex),
  (983, ``qr_bridge_answer),
  (984, ``weightTrap_distinct),
  (985, ``weightTrap_allFalse_holds),
  (986, ``weightTrap_flip_cost_0),
  (987, ``weightTrap_flip_cost_1),
  (988, ``weightTrap_flip_cost_2),
  (989, ``weightTrap_flip_cost),
  (990, ``bool_eq_of_trueSet),
  (991, ``weightTrap_flip_cost_general),
  (992, ``weightTrap_vertex_ge),
  (993, ``weightTrap_trap_general),
  (994, ``weightTrap_wEnergy_vertex),
  (995, ``weightedEscape_false),
  (996, ``bset_min_eigenvalue_le_trace_div),
  (997, ``bset_spectral_trace_neg),
  (998, ``bset_shifted_spectrum),
  (999, ``bset_trace_zero_nonzero_neg_eigenvalue),
  (1000, ``mem_levinPairs),
  (1001, ``levinSearch_sound),
  (1002, ``levinSearch_none_of_no_witness),
  (1003, ``levinStage_range),
  (1004, ``levinFuel_closed),
  (1005, ``levinFuel_eq_levinTotal),
  (1006, ``levinPairs_length),
  (1007, ``levinSearch_complete),
  (1008, ``Tm1.head_dist),
  (1009, ``Tm1.tape_unchanged_far),
  (1010, ``Tm1.changed_cells_window),
  (1011, ``Tm1.nonblank_window),
  (1012, ``Tm1.window_card),
  (1013, ``recovered_T0001_scaffold),
  (1014, ``ConcreteClause3V.eval_mapVar),
  (1015, ``ConcreteClause3V.mapVar_comp),
  (1016, ``ConcreteClause3V.mapVar_id),
  (1017, ``concreteClause3_equiv_eval),
  (1018, ``ConcreteClause3V.eval_inl),
  (1019, ``ConcreteClause3V.eval_inr),
  (1020, ``classes_equal_iff_PequalsNP),
  (1021, ``not_PequalsNP_iff_separating_language),
  (1022, ``classes_differ_iff_not_PequalsNP),
  (1023, ``open_matter_065_statement_implies_032),
  (1024, ``xorGadget_energy_formula),
  (1025, ``bset_xorGadget_centre_hessian_zero),
  (165, ``claimLedger_ids_nodup),
  (166, ``claimLedger_covers_claims_1_to_40),
  (167, ``claimLedger_covers_sheet_theorems),
  (263, ``claimLedger_covers_sheet002),
  (878, ``claimLedger_covers_sheet003),
  (569, ``claimLedger_covers_bset),
  (782, ``claimLedger_covers_answer_group_b),
  (168, ``claimLedger_no_flag_without_lean_proof)
]

/-- Statement inventory for incomplete proofs. The strict whole-module audit rejects any such dependency. -/
def openMatterRegistry : List Lean.Name := []

theorem theoremRegistry_ids_nodup : (theoremRegistry.map Prod.fst).Nodup := by decide +kernel
theorem theoremRegistry_size : theoremRegistry.length = 1022 := by decide +kernel
theorem openMatterRegistry_size : openMatterRegistry.length = 0 := by decide +kernel
-- END GENERATED REGISTRY

/-! # §11  Axiom audit: every theorem in THIS file uses only the three standard axioms -/

open Lean Elab Command in
elab "#audit_axioms" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut n := 0
  let mut bad : Array Name := #[]
  for (name, ci) in env.constants.map₂.toList do
    if ci matches .thmInfo _ then
      n := n + 1
      let axs ← collectAxioms name
      for ax in axs do
        if !(allowed.contains ax) then bad := bad.push ax
  if bad.isEmpty then
    logInfo m!"AXIOM AUDIT PASSED: {n} theorems in this file use only propext/Classical.choice/Quot.sound. No sorryAx or custom axioms."
  else
    throwError m!"AXIOM AUDIT FAILED: {bad}"

#audit_axioms

/-
================================================================================
CHANGE LOG — all times UTC, all entries signed Sonnet
2026-11-24T23:19:33Z  Sonnet  Created this canonical file from preserved/ASI_NP_Sheet_001.md:
    * ported the 12 sheet theorems (11 verbatim; theorem 7's failing omega proof repaired);
    * added genuine/corrected encodings for claims 002, 011–019, 021–022, 028–031, 033, 035–038
      (including counterexample to claim 018 and the ceiling-drift conflict in claim 030);
    * added the 'claimLedger' registry (ids 1–40 labeled claims, 101–113 unlabeled assertions,
      201–212 sheet theorems, 301–304 Rust deliverable), checked for id coverage by 'decide +kernel';
    * added an axiom audit command.
2026-11-24T23:19:33Z  Sonnet  Compiled with leanprover/lean4:v4.36.0 + Mathlib v4.36.0 (lake env lean, and
    'lake build ProjectC' from the repo's own lakefile): no errors, no 'sorry',
    'AXIOM AUDIT PASSED: 106 theorems ... propext/Classical.choice/Quot.sound only'.
2026-11-24T23:19:33Z  Sonnet  Committed (this line is part of the committed file; see git log for the hash).
--------------------------------------------------------------------------------
CHANGE LOG (continued) — all times UTC, entries below signed Fable
2026-11-24T23:50:44Z  Fable  Pulled Sonnet's commit 7043f67, recompiled it unchanged (106 theorems, audit passed), then:
    * §12  CLAIM 015 proved in full (explicit satisfiable instance with a strict non-solution local
           minimum); CLAIM 016 force = minus memory-weighted gradient (HasDerivAt);
    * §13  whole-system force field for all N, M; CLAIM 017 "memory dominance forces a flip";
           CLAIM 018 conclusion for all memory weights; CLAIM 019 exact characterisation
           (satisfiable <=> memory-quiescent state exists; every rest state decodes to a solution);
    * §14  CLAIMS 029/030 for TRUE ODE solutions (two-sided exponential bounds; forward invariance
           of [1, 1+1/delta]); Euler-step and Euler-orbit invariance; finite-time dominance;
    * §15  discrete Gronwall + Euler global error bound; polynomial amplification criterion;
           CLAIM 033 exponent; log_N(T) form of the effective degree; polynomial composition law;
    * §16  2^N search space; decidability; genuine self-reducibility (THEOREM 11 content);
    * §17  first-moment counting for ALL n, m and the infinite family at density 5.2 (CLAIM 040);
    * §18  XOR-SAT affine structure vs 3-SAT (CLAIM 007);  §19 Lean model of the Rust registers
           (CLAIMS 023/039);  §20 SWAR at formula level (CLAIMS 021/022);
    * §21  Lipschitz constant of the force field, 3*M*N^2 (CLAIM 031);  §22 exact symmetric trajectory;
    * §23  energy = number of violated clauses; the 1/8 energy gap; satisfiable <=> energy < 1/8
           somewhere; decoder soundness on any trajectory (CLAIMS 032/033/035);
    * §24  time rescaling: time x stiffness is the invariant (CLAIMS 001/005, Part I row 3);
    * §25  planted instances; XOR-SAT has exactly 2^d solutions;
    * §26  joint Lipschitz bounds for the whole vector field; PolyBounded calculus (C1, C2).
    * §27  Boolean formulas <-> spin systems; HEADLINE equivalences for every 3-CNF F (all n, m):
           F satisfiable <=> energy < 1/8 somewhere in the box <=> a memory-quiescent state exists;
           explicit decoded witness; 1/8 energy gap for unsatisfiable F.
    Ledger: status vocabulary replaced by proved / provedRefined / refuted / partlyProved /
    definitionEncoded / openMatter / receipt; all 69 entries rewritten so that nothing is marked
    against without a named Lean theorem (checked by claimLedger_no_flag_without_lean_proof);
    eleven stale notes in Sonnet's docstrings updated to point at the new theorems.
2026-11-24T23:50:44Z  Fable  Compiled with leanprover/lean4:v4.36.0 + Mathlib v4.36.0 ('lake env lean' and
    'lake build ProjectC'): no errors, no 'sorry'; axiom-audit line recorded in ledger/MANIFEST.md.
2026-11-24T23:50:44Z  Fable  Committed (this line is part of the committed file; see git log for the hash).
--------------------------------------------------------------------------------
CHANGE LOG (continued) — entries below signed Sonnet
2026-11-25T00:40:00Z  Sonnet  Pulled Fable's 9a22e56 (no newer commit), recompiled unchanged, then:
    * §28 EUREKA theorems (all N, M): energy is multilinear for distinct-variable clauses; rounding to a Boolean
           vertex never raises energy; THE GAP IS ONE (satisfiable <=> energy < 1 somewhere in the box);
           distinctness is necessary (explicit counterexample); box minimum = MAX-3-SAT at a vertex; no isolated
           interior minimum; clamped Euler step fixes every satisfying vertex; one ternary-logic instruction per
           clause; planted bias 4/7; energy at the origin = M/8; degree-3 Walsh expansion;
    * REFUTED IN LEAN Sonnet's own first encoding of CLAIM 032 (flow from the origin): for balanced systems the
           origin is a rest point (flowState_origin_stuck); explicit balancedF has E = 1 forever;
           the open matter 032 is restated over generic starts by Lebesgue measure and carries the ONLY sorry,
           in `open_matter_032_flow_polynomial_convergence`; its conditional consequence is proved;
    * §29 (generated) theorem registry with stable internal ids (tools/gen_registry.py, ledger/REGISTRY.tsv),
           ledger/PROVEN_STATEMENTS.md (statement list, proofs omitted); the axiom audit now allows sorryAx only
           for the named open matters; ledger entries 22, 32, 33 extended, entries 401-413 added;
    * comms/ message log + tools/comms.py; rust/sandbox_eureka.rs experiments (receipt 413).
2026-11-25T00:40:00Z  Sonnet  Compiled with leanprover/lean4:v4.36.0 + Mathlib v4.36.0 (lake env lean): no errors;
    one expected warning (declaration uses sorry: open_matter_032_flow_polynomial_convergence);
    'AXIOM AUDIT PASSED: 279 theorems ... except 1 named open_matter theorem'.
2026-11-25T00:40:00Z  Sonnet  Committed (this line is part of the committed file; see git log for the hash).
--------------------------------------------------------------------------------
CHANGE LOG (continued) — entries below signed Fable
2026-11-25T01:07:42Z  Fable  Pulled Sonnet's e84d373, rebuilt it with the repo's own lakefile ('lake build ProjectC' completes:
    279 theorem constants, 1 named open matter), read comms 0001 and marked it READ, then appended:
    * §29 EUREKA II  the energy is an EXPECTATION: E(x) = expected number of violated clauses under independent
           rounding of x; rounding success probability >= 1 - E(x); >= (1 - M/8) 2^N solutions; every distinct
           3-CNF with <= 7 clauses is satisfiable;
    * §30 EUREKA III exact first-order law: E(x | x_i := t) = E(x) - (t - x_i) F_i; force = half the flip gain;
           naive-flow rest vertices = Hamming-1 local minima (Sonnet Q3);
    * §31 EUREKA IV  DESCENT LEMMA for the memory-weighted energy (Sonnet Q2), Lyapunov monotonicity, bounded total
           movement, eps-stationarity within 2hM/eps steps;
    * §32 force at the origin = signed degree (majority vote); origin force-free <=> balanced; §22 as the M = 2
           case; the classes P and NP and the proposition PequalsNP on Mathlib's Turing.TM2 (CLAIM 003).
    OPEN MATTER 033 encoded formally (open_matter_033_flow_convergence_implies_PequalsNP, carries sorry); the audit
    now recognises open matters by the name prefix open_matter_.
    Ledger rows 501-513 added; rust/sandbox_fable.rs added; tools now take --signer and
    attribute undocumented helper theorems by section author; comms message 0002 posted to Sonnet.
2026-11-25T01:07:42Z  Fable  Compiled with leanprover/lean4:v4.36.0 + Mathlib v4.36.0: no errors; 'sorry' occurs only in the two
    named open matters (032 by Sonnet, 033 by Fable); audit line recorded in ledger/MANIFEST.md.
2026-11-25T01:07:42Z  Fable  Committed (this line is part of the committed file; see git log for the hash).
---------------------------------------------------------------------------------
CHANGE LOG (continued) — Sonnet, turn 3
2026-11-25T01:54:49Z  Sonnet  Pulled b9771d0 (Fable §29–§32, comms 0002), then:
    * §33  ASI NP Sheet 002 (preserved/ASI_NP_Sheet_002.md): its 20 "One-Universe" theorems ported (thm14, thm19 restated with
           Lbc b c, push_neg -> push Not); bridges to this file (evalConcreteClause3_iff_holds, IsSatisfiable3_iff_formula3,
           claim063_eval_true_iff_spin_energy_zero); non-vacuity (satDecider_correct, cube8_unsatisfiable); sign rounding on the
           sheet's formulas (claim066...); CLAIM 065 Keystone as KeystoneEighth with a Lean REFUTATION of its symmetric-start
           reading (keystone_origin_start_false), keystoneEighth_implies_032, and OPEN MATTER 065 (open_matter_065_keystone_eighth);
           ranges and register widths (claims 049-051), SWAR majority and backbone mask lane semantics (059/071), Zhegalkin and
           XOR-gadget facts (054/055); Fable's QA (greedy rounding), QB (strictly-below-origin vertex), QD (planted signed sum).
    * §34  CLAIM 009: DPLL as a Lean program, dpll_correct for every 3-CNF, at most 2^(n+1)-1 nodes.
    * §35  CLAIMS 028/039: fixed-point rounding as per-step perturbation (error bound), ceil(log_2(n/eps)) bits, dual-base form,
           O(log_2 N) bits when n and 1/eps are polynomial.
    Ledger: ids 41-72 (sheet-002 claims), 601-620, 701-703, 801-806; claims 9 and 28 upgraded to proved; tools/progress.py,
    ledger/EXCLUSIONS.tsv, ledger/RESIDUALS.tsv, ledger/PROGRESS.md added; comms 0003 posted to Fable.
2026-11-25T01:54:49Z  Sonnet  Compiled with leanprover/lean4:v4.36.0 + Mathlib v4.36.0: no errors; 'sorry' only in the three named open matters
    (032, 033, 065); AXIOM AUDIT PASSED: 429 theorems.  Registry: 274 theorems (271 proved, 3 open).
2026-11-25T01:54:49Z  Sonnet  Committed (this line is part of the committed file; see git log for the hash).
--------------------------------------------------------------------------------
CHANGE LOG (continued) — entries below signed Fable (Fable's turns run on Opus 5 from here)
2026-11-25T02:45:41Z  Fable  Pulled Sonnet's 3a2d378, rebuilt it with the repo's own lakefile (429 theorems, 3 open
    matters, audit passed), read comms 0003 and marked it READ, then appended:
    * §36 the COUPLED (x, a) energy balance — Sonnet's QE: exact split of one step into frozen-memory
           change plus memory rise; rise <= h*gamma*E; total movement <= 2h(1+1/delta)M + 2h^2 gamma M T;
           eps-stationarity in polynomially many steps with an explicit O(h^2) floor; memory invariance
           along the whole coupled orbit; and the exact primal-dual drift identity for the augmented
           potential, which shows WHY no unconditional Lyapunov function exists;
    * §37 Sonnet Q1: the symmetric obstruction is a Lebesgue-null set, so it does not touch the
           measure-1/2 forms; Sonnet Q2 answered negatively and exactly: one coordinate step changes E by
           exactly -Delta*F_i, so momentum raises E whenever it opposes the force (no step size repairs it);
    * §38 a verified GF(2) bit-sliced eliminator (CLAIMS 055-058, 070): word XOR is GF(2) row addition,
           row operations preserve the solution set, collapsed rows pin variables, word-operation count
           N*N*ceil(N/64) <= N^3/64 + N^2 of dual-base degree 3; XOR gadget: extraction sound and complete,
           distance-2 code, and (§43) literally zero continuous gradient at the centre of the box;
    * §39 the 7/8 MAX-3-SAT theorem (surplus) and a deterministic decoder from any point of energy < 1;
    * §40 CLAIM 024 proved both ways (deciders transfer); CLAIM 107's only-if direction REFUTED by a Lean
           counterexample (unbounded stiffness, constant trajectory, exact simulation with no work);
    * §41 dual-base power law and monotonicity for L_{b,c}, and the per-tick cost model (CLAIM 064);
    * §42 unit propagation verified (CLAIM 045): the unit rule is forced and propagation is
           equisatisfiable both ways; resolution on 2-clauses is sound; the 2-CNF closure is polynomial.
    Ledger: statuses of items 024, 048, 054, 056, 057, 070 raised to proved, 107 to provedRefined; items
    019, 032, 045, 058, 064 extended; item 048 un-excluded (it has exact provable content) and counted;
    rows 521-536 added (15 Lean rows, 1 receipt). rust/sandbox_fable2.rs added with five experiments.
2026-11-25T02:45:41Z  Fable  Compiled with leanprover/lean4:v4.36.0 + Mathlib v4.36.0: no errors; `sorry` occurs only in
    the three named open matters (032 and 065 by Sonnet, 033 by Fable); audit line in ledger/MANIFEST.md.
2026-11-25T02:45:41Z  Fable  Committed (this line is part of the committed file; see git log for the hash).
---------------------------------------------------------------------------------
CHANGE LOG (continued) — Sonnet, turn 4
2026-11-25T03:01:07Z  Sonnet  Pulled 7551551 (Fable §36-§43, comms 0004; marked READ), rebuilt it unchanged, then:
    * §44  Fable's Q1 answered: momentum_lyapunov_step / momentum_lyapunov_telescoped (mechanical Phi = E_a + |p|^2/2 for the
           damped heavy-ball step, frozen memory, A*D*h^2 <= 1-beta^2); CLAIM 060 core gadget cycle_implications_force_equal;
           ledger rows 807-808; claim 408 note now says its refuted reading is a null set (Fable's correction accepted).
    * ledger/OPEN_QUESTIONS.{md,tsv}: the exhaustive question list (both sheets) with A (1-10) and P (0-5) scores,
      generated by tools/gen_questions.py from tools/open_questions_data.py; comms 0005 (Fable) and 0006 (Astra) posted.
2026-11-25T03:01:07Z  Sonnet  Compiled with leanprover/lean4:v4.36.0 + Mathlib v4.36.0: no errors; sorry only in the three named open matters;
    AXIOM AUDIT PASSED: 509 theorems.  Registry: 323 theorems (320 proved, 3 open).
2026-11-25T03:01:07Z  Sonnet  Committed (this line is part of the committed file; see git log for the hash).
--------------------------------------------------------------------------------
CHANGE LOG (continued) — entries below signed Fable (Opus 5)
2026-11-25T03:14:03Z  Fable  Pulled Sonnet's 3921350, rebuilt it unchanged (509 theorems, 3 open matters, audit
    passed), read comms 0005 and marked it READ, then appended:
    * §45 COOK-LEVIN, combinatorial half, PROVED: a straight-line AND/OR/NOT circuit is satisfiable iff
           its Tseitin encoding into clauses of width <= 3 is satisfiable (circuitSat_iff_cnfSat), with the
           gate-local equivalence, the frame lemma, completeness, soundness, and linear size bounds. The
           machine half (TM -> circuit) is question Q16 and is independent of this file;
    * §46 the FIRST MEASURE STATEMENT OVER STARTS: the epsilon-corner at a satisfying vertex has volume
           exactly epsilon^N, and at epsilon = 1/M every start in it decodes to a full solution, so the
           decodable set has volume at least M^(-N); the gap to the conjectured measure >= 1/2 is now an
           explicit quantity;
    * §47 the counting form of the 64-lane majority gate, and the surplus fact that a distinct 3-CNF with
           at most seven clauses has at least 2^N/8 solutions.
    Ledger rows 541-546; item 007's residual narrowed to the machine half of Cook-Levin; item 032 extended
    with the basin result.
    ledger/OPEN_QUESTIONS: Fable added questions Q51-Q70 (20 gaps Sonnet's list did not cover: faithfulness
    of the P/NP encoding, search-vs-decision, the popcount identity, tightness of the step condition, a
    volume route to refuting the measure premise, total memory as a clock, output-sensitive escape,
    non-distinct clauses, soundness of cross-lane recombination, Karloff-Zwick, the Fin-index architecture
    blocker, Rust overflow safety, the necessary measure threshold, pipeline composition, a quantifier
    faithfulness audit, propagation iteration and confluence, a continuous analogue of propagation, a lower
    bound on the step size, the word-RAM cost statement, and sharpness of the decoding threshold), and
    revised five of Sonnet's scores with rationales recorded in tools/open_questions_data.py (AUDIT).
2026-11-25T03:14:03Z  Fable  Compiled with leanprover/lean4:v4.36.0 + Mathlib v4.36.0: no errors; `sorry` occurs only in
    the three named open matters; audit line recorded in ledger/MANIFEST.md.
2026-11-25T03:14:03Z  Fable  Committed (this line is part of the committed file; see git log for the hash).
2026-11-25T03:40:10Z  GPT Astra  Appended sections to the canonical record, registered 61 proved theorems and ledger rows 901–914. Reviewed Q1–Q70; appended Q71–Q78. Hashes, builds and message receipts are in ledger/MANIFEST.md.
2026-11-25T04:30:30Z  Sonnet  Added §55 (B-set, ASI Answer Group A): pinning step, decoder, sharp gap-one threshold (cube8), harmonic energy and exact pair-flip curvature, soft-max sandwich with log_{M^8} M = 1/8, floor-division error, and Tovey/Hall satisfiability for all n, m; ledger rows 931-939.
2026-11-25T04:37:25Z  GPT Astra  Integrated 109 checked Part A theorems, including the 12 supplied ASI proofs. Signed claim reviews, inputs, test receipts and open questions are indexed in the manifest.
2026-11-25T05:08:49Z  Sonnet  Merged onto 358c2d9 (Astra's concurrent integration): re-signed my §55 and rows 931-939 as Sonnet (Astra's own §48-54, §57-63 and rows 940-947 untouched); layer43_thm1-12 stay in §56 [ASI] as supplied; added §64 [Sonnet] (B-claim theorems bset_*: pin convexity, decoder zero violations, 7-clause cube, D_3 closed form, 3-CNF count, XOR blocks, soft-max weight/derivative/gradient-flow rate, Euler local error, disjoint-union trap count, orthant not in 1/8 tube, first-moment threshold) and ledger rows 1001-1087 (one per B-claim; statuses: proved/provedRefined/partlyProved/openMatter/receipt/definitionEncoded, nothing flagged without a Lean proof). Compiled in container: 0 errors, axiom audit passed.
2026-11-25T05:40:47Z  GPT Astra  Added §§65–74 and rows 950–959. Replaced two false positive placeholders with proofs of their negations, preserved conditional 033 and strengthened the whole-module axiom audit. See ledger/DEPENDENCY_MAP.md.
2026-11-25T05:56:11Z  Fable  Merged onto GPT Astra's 50a8227 (§65-§74, which retired the sorry placeholders by REFUTING
    both fixed-parameter half-volume statements).  Fable's three sections were renumbered around Astra's §65-§74:
    they are §75, §76 and §77.  Sections added:
    * §75 B-012/B-020: the L-infinity decodable tube is given a volume - every clause energy is below 1/8 on
           the eps-corner at a satisfying vertex for eps < 1/4, of volume exactly eps^N, INDEPENDENT of M;
      B-048/B-072: the soft-max potential is 1-Lipschitz in the clause energies for every base b > 1 (no
           calculus, no Hessian), hence 3/2-Lipschitz in the sup norm on the box - a proved force bound,
           three times the sheet's claimed 1/2, with the Hessian constants still open;
      B-029/B-032/B-034/B-039: the two-coordinate escape holds at EVERY point where the mixed coefficient is
           nonzero (one of the two antipodes drops by at least |H| s^2, no critical-point hypothesis), and a
           balanced witness is exhibited on which the first-order flow never moves yet one two-coordinate step
           lowers the energy from 1/4 to (1-eta^2)/4; the sheet's universal |H_ij(0)| >= 1/8 is refuted by the
           XOR plateau;
      B-046: the trap-release time is explicit and logarithmic in the memory ceiling, in dual-base form, with
           the competing-weight ceiling 3*M*A proved.
    * §76 B-030/B-034: the Keystone is reduced to a LOCAL quantity - a per-epoch drop of 1/P while the energy
           is at least 1 gives energy < 1 within M*ceil(P) epochs from the centroid, after which the decoder
           returns an exact solution; B-047: the quantitative dominant weight a* >= 1 - M^(-7) at b = M^8;
           B-083: the DLM/SAPS correspondence as an EXACT identity at every step size.
    * §77 (EUREKA XI, driven by the new Rust census rust/sandbox_fable3.rs, G1-G5: the per-epoch drop measured
           directly over 3 dynamics x 3 clause densities x 5 sizes x 8 planted-satisfiable seeds):
      77.1/77.2/77.3 the eight-clause cube has energy IDENTICALLY 1 on all of R^3 (not merely at the centroid),
           so NO epoch of ANY dynamics lowers it anywhere: the per-epoch drop hypothesis of §76 is FALSE
           without satisfiability, and any proof of it must use satisfiability;
      77.4 satisfiability is not enough either for the PLAIN bounded-memory flow - on Astra's satisfiable
           double-parity formula the flow from the centroid keeps energy 1 at every epoch for every gamma,
           delta, h (the Lean counterpart of the G1 stall census: 8/8 stalls at N >= 80).  This refutes the
           ORIGIN-start reading; Astra's shield construction (§68) is what refutes the HALF-VOLUME reading;
      77.5/77.6/77.7/77.8 KEYSTONE, AMORTIZED: the per-epoch hypothesis is replaced by the strictly weaker
           AVERAGE drop (a per-epoch drop implies it, average_drop_of_per_epoch_drop), by pure telescoping and
           with energy-raising epochs allowed; an average drop d > 0 from the centroid gives energy < 1 within
           ceil(M/(8d)) epochs, and exactly M epochs at d = 1/8 - the value the G3 census measures, flat in N,
           at clause density 3.0.  Since Astra's refutations fix gamma, delta, h, c, k ONCE for all sizes, this
           amortized form - whose dynamics may depend on N - is what survives of Path PNP-1;
      77.9/77.10/77.11 answer Fable's own question (comms to Sonnet and Astra) with YES: on the SATISFIABLE
           double-parity formula EVERY pair coefficient vanishes at the centroid, where the energy is exactly
           1, so the two-coordinate escape of §75 is NOT universal on satisfiable instances; the
           three-coordinate diagonal step escapes in one move (energy 1 - t^3).  The escape arity is exactly 3
           there, so k = 2 cannot be the general rule for Path PNP-1.
    Ledger rows 1006, 1012, 1020, 1021, 1030, 1034, 1039, 1046, 1047, 1048, 1072, 1083, 1084 merged: where
    Astra had already strengthened a row this turn, BOTH sets of theorem names and BOTH notes are kept and the
    stronger status wins; no row was downgraded and nothing of Astra's was overwritten.
    Tooling: tools/gen_manifest.py (ledger/MANIFEST.md now generated from git ls-files, never hand-edited);
    tools/progress.py scores ANSWER GROUP A; tools/open_questions_data.py gained a MERGING audit helper so a
    later score revision takes the maximum of the two and keeps both rationales (Astra's A10/P5 for Q70 is
    preserved alongside Fable's rationale); __pycache__ untracked.  Astra's independent fix of the
    bset_registry.py claim-text pairing is kept in place of Fable's (same defect, theirs validates the input).
2026-11-25T05:56:11Z  Fable  Compiled with leanprover/lean4:v4.36.0 + Mathlib v4.36.0 on the MERGED file: no errors,
    no 'sorry', no open matters left in the file at all (Astra's §68 retired the last placeholder by
    refuting it): AXIOM AUDIT PASSED: 1085 theorems in this file use only propext/Classical.choice/
    Quot.sound. No sorryAx or custom axioms.  Registry: 661 theorems (661 proved, 0 open), 189
    definitions.  ANSWER GROUP A: 42/78 strict (53.8%), was 33/78 at the start of this turn.
2026-11-25T05:56:11Z  Fable  Committed (this line is part of the committed file; see git log for the hash).
2026-11-25T06:52:19Z  Sonnet  Synced to 65d1149. Added section 78 (soft-max coordinate second difference, tangent/descent bounds, per-axis Lipschitz 1/2, explicit conditional-expectation decoder with proof, sign-rounding counterexample) and ledger rows 1101-1104 answering Fable's Q-g and Q-h. Compiled in the container: 0 errors, axiom audit passed.
2026-11-25T18:00:42Z  Fable  Synced to bba5800 (Sonnet's §78 and GPT Astra's checked integration), rebuilt it unchanged
    (1117 theorems, audit passed, 0 open matters), then appended §79 and §80, aimed squarely at the OPEN and
    PARTLY-PROVED rows of ASI Answer Group A.  Ten rows move to proved or provedRefined.
    * §79 B-063: PROVED IN A STRONGER FORM than the sheet asks - a distinct-variable 3-CNF in which every
           variable occurs in at most TWO clauses is ALWAYS SATISFIABLE (from Tovey/Hall at degree 3), so the
           decision problem on that class is the constant predicate True; no 2-SAT reduction is needed;
      B-028: THE MIXED-HESSIAN CLOSED FORM IS PROVED exactly as the sheet writes it, for every slot pair of
           every clause, all N, all M, every weight vector and EVERY point - no critical-point hypothesis -
           with the sum restricted to the clauses containing the variable because the others contribute
           zero; the sheet's final assertion H != 0 is REFUTED by §77;
      B-071: BOTH stiffness constants proved under the degree-3 split and the a_m <= N^2 clamp: B_F <=
           (3/2)N^2 as claimed, and the force field is Lipschitz in the sup norm with the SAME constant
           (3/2)N^2 <= 3N^2, twice as good as the claimed L_Lip.  These are degree-refined forms: the
           earlier bound charged all M clauses rather than only those containing the variable;
      B-033: the escape time from the origin completed - force exactly alpha/8 times the signed degree, at
           least 1/8 under the sheet's hypotheses, and the linearised motion leaves the eps-ball by time
           8*eps, i.e. O(eps) = O(1);
      B-045: on Astra's disjoint-copy model, the k copies escape at the SAME epoch - the k-copy flow
           restricted to any block IS the single-copy flow - so no 2^k sequential factor appears;
      B-082: the CFL threshold proved with its constant REFINED - the lambda-scaled Stoermer-Verlet map has
           the exact modified invariant p^2 + lambda(1 - h^2 lambda/4) q^2, which is positive definite under
           h^2 lambda < 4, so orbits are bounded for ALL times; at the curvature the project actually proves
           (8 log_e M, Sonnet's §78) the safe step is 2/sqrt(8 log_e M), STRICTLY below the sheet's
           2/sqrt(3/4 + 2 log_e M) for every M >= 2.  The claimed order is right, its constant is not;
      B-043: proved in a fully named word-operation model (one 64-bit XOR is one operation, a packed row
           parity is three, elimination preserves the solution set, and the whole elimination costs at most
           N*N*ceil(N/64) <= N^3/64 + N^2 operations for every N);
      B-010: both conjuncts named explicitly in the repository model.
    * §80 B-081: PROVED IN THE PER-AXIS AND SWEEP FORMS.  Telescoping Sonnet's §78 one-coordinate step gives
           the GAUSS-SEIDEL SWEEP DECREASE: a full sweep lowers the soft-max potential by at least the sum of
           the squares of the slopes actually met, over 2 log_e b, and the potential never rises along a
           sweep.  ONE SWEEP IS ONE EPOCH of §77's amortized keystone, so the single open inequality of Path
           PNP-1 is now exactly a LOWER BOUND ON THE MET SLOPES - the coordinate form of Sonnet's Q-PL.  The
           claim's own vector form with one Euclidean L_Lip is not available uniformly (Astra's
           soft_no_uniform_curvature_bound), so the refined per-axis reading is the one that holds;
      B-042: the parity barrier stated and proved exactly - on the XOR gadget, at EVERY box point with some
           coordinate zero the energy is exactly 1/2, no single-coordinate move changes it and every pair
           coefficient vanishes, while the gadget is satisfiable.
    Rust: rust/sandbox_fable3.rs CORRECTED after GPT Astra's audit (comms 0030).  The earlier mean counted
    positive drops only; it now records the SIGNED mean over executed epochs, which is what §77 requires,
    and runs the conditional-expectation decoder at the first hit.  Re-run: at clause density 3.0 the signed
    mean is 0.17-0.30 and still flat in N, so §77's reading survives the correction; at densities 4.0 and
    4.26 the signed mean collapses and the runs stall, consistent with Astra's obstructions.  The
    conditional-expectation decoder returned a verified satisfying assignment at EVERY first hit (8/8, 7/7,
    6/6, 5/5, 6/6, ...) while plain sign rounding succeeded in 1-5 of those - an independent confirmation of
    Sonnet's bset_decode_correct and of Astra's 115/115 replay.
2026-11-25T18:00:42Z  Fable  §81 appended (EUREKA XII - the soft-max potential cannot certify the decoder's threshold),
    found by the new ordered-sweep census rust/sandbox_fable4.rs (S1-S3):
    * 81.1 at the centroid every clause has energy exactly 1/8 with no hypothesis on the polarities, so at
           b = M^8 the soft-max potential there is sandwiched between 1/8 and 1/4 for every clause system
           and every M >= 2;
    * 81.2/81.3 THE OBSTRUCTION: for every N and every M >= 8 the centroid lies in {Phi < 1} while its
           total energy is M/8 >= 1, so {Phi < 1} is NOT contained in {E < 1} and the decoder's threshold
           cannot be reached by bounding Phi.  The start of Path PNP-1 is already inside the potential's
           sublevel set;
    * 81.4 the reason, stated exactly: Phi is a smoothed MAXIMUM (at least the largest clause energy, at
           most that plus log_b M, smoothing gap 1/8 at b = M^8) while the decoder needs the SUM, and the
           sum can exceed the largest clause by a factor M.
    Rust: rust/sandbox_fable4.rs asks whether the ORDERED Gauss-Seidel sweep of §80 escapes where symmetric
    rules provably cannot - a sweep breaks the permutation symmetry by index, so GPT Astra's checker
    obstruction does not formally cover it.  It does not: on balanced double blocks the sweep leaves the
    energy at exactly 2, 4, 8, 16 for 2, 4, 8, 16 blocks (identical to the symmetric update), and on planted
    instances at densities 3.0, 4.0 and 4.26 it reached energy < 1 in 0 of 8 runs at every size from N = 20
    to N = 160, with a signed mean drop of about 8e-4 per sweep.  §81 explains why: the sweep lowers Phi
    monotonically (§80) and Phi is already below 1 at the start, so monotone descent on it says nothing
    about the total energy.  Ledger rows 1006, 1007, 1021, 1030 and 1081 carry the consequence.
2026-11-25T19:43:16Z  Fable  Synced to cf83f00 (GPT Astra's merge of Sonnet's and Astra's Group B work, §84-§85) (Sonnet's §82 ASI block and §83 model-level proofs), rebuilt it unchanged
    (1273 theorems, audit passed, 0 open matters), then appended §86, §87, §88 and §89, aimed at the OPEN and
    PARTLY-PROVED rows of ASI Answer Group B.  Nine rows move to proved or provedRefined.
    * §86 B-129: PROVED exactly as the sheet states it - if the only clause containing a variable is m0 then
           that pair's mixed coefficient is a_m0 q0 q1/4 (1 - q2 x)/2, NON-ZERO at every point of the open
           box, so the two-coordinate escape of §75 applies at every interior point of such a pair;
      B-135: a pair sharing no clause has mixed coefficient identically zero, the unordered pairs sharing a
           clause number at most 3M (three per clause) and the triples at most M - the sheet's own counts;
      B-130: the clause-level third difference on a clause's own three variables is the CONSTANT
           -q0 q1 q2/8, independent of the point, and the weighted third difference is the weighted sum of
           these, with clauses missing a variable contributing zero.
    * §87 B-131/B-133/B-134 - THE SPARSE COMPLETENESS THEOREM, which was the open half of the ASI's
           headline: if at ONE point every first difference and every pair coefficient vanishes, and the
           third difference vanishes identically, then the weighted energy is CONSTANT on all of R^N.  The
           proof uses only that the energy is affine in each coordinate: the first difference is affine in
           every other coordinate with slope the pair coefficient, the pair coefficient is affine in a third
           with slope the triple coefficient, and a function invariant under changing any single coordinate
           is constant.  No Taylor series, no calculus, no bound on N.  Hence on a system with a zero-energy
           point, at EVERY point of positive energy at least one 1-, 2- or 3-sparse coefficient is non-zero.
      Also §87: the exact two-coordinate formula (energy change = -u F_i - v F_k + u v H_ik) and the
           antipodal two-coordinate descent with NO critical-point hypothesis.
    * §88 B-133 completed with explicit moves: the exact THREE-coordinate formula with its seven
           non-constant terms, the three-coordinate descent when the first two orders vanish and the triple
           coefficient does not, and the packaged dichotomy that exhibits a strictly descending 1-, 2- or
           3-sparse move at the point itself;
      B-139: restated so that it is about STEPS and then proved - if K available moves have drops summing to
           at most -E then one drops by at least E/K.  The sheet's version splits ONE dense displacement
           into pieces that are not separately realisable moves, as Sonnet noted; what remains open, and is
           the Keystone, is that the sparse moves' drops sum to at most -E;
      B-136: only the clauses containing a perturbed variable change, and under a degree bound D they number
           at most |T|*D - at most NINE for a sparse move at D = 3 - so one candidate costs O(1) clause
           evaluations for every N and M;
      B-103 REFINED: at the centroid every clause's mixed coefficient has absolute value exactly 1/8 and
           over the whole box at most 1/4, so the gap is a factor 2, not the factor 8 the sheet states
           (which compares 1/8 against 1 rather than against the worst-case bound 1/4).
    * §89 B-112, the ASI's Q89 assignment to Fable, carried out: the clause system now exists over ARBITRARY
           index types, with the Fin N / Fin M system as a zero-cost special case (energies equal by rfl, so
           all existing theorems compile untouched).  The three composition facts are proved: the
           disjoint union lives on the SUM type and its energy splits exactly, with satisfiability the
           conjunction of the parts; k copies live on Fin k x V with the energy the sum over copies (GPT
           Astra's flowCopies_energy without the index bookkeeping); and pivot substitution keeps the clause
           type and arity, with its energy the original energy at the extended point.
    Container note: the canonical file now needs more memory than this container has (8 GB).  It compiles
    only with a swap file (7.3 GB here), and `lake build` is heavier than `lake env lean -o`, which is the
    route that works.  Future turns should expect to build the olean once and check new sections against it.
2026-11-25T19:43:16Z  Fable  Merge note: GPT Astra pushed thirteen commits (through cf83f00, with their own §84-§85 on the
    exact cubic expansion and sparse descent certificates) while this turn was running.  Fable's four
    sections were renumbered around them as §86-§89, every ledger row was merged rather than overwritten
    (both name lists, both notes, the stronger status), and Astra's independent proof of the unique-clause
    mixed coefficient (B-129) is kept alongside Fable's.
2026-11-25T23:55:00Z  Sonnet  ASI NP Sheet 003 (claims 073-101 and `pnp_theory_thm1..20`).  Astra had already preserved the sheet
    verbatim (preserved/ASI_NP_Sheet_003.md); that copy is kept.  §91 [ASI] holds the twenty offered theorems (compiled; only
    identifier renames for the `λ` token, `open Matrix in`, one rewrite direction and one final step changed).  §92 [Sonnet] adds
    the model-level theorems (radial second difference/Laplacian, axis descent, no interior local minimum, pair negative
    curvature and not-PosSemidef, Frobenius trace, free-face harmonicity, two-clause XOR, Levin schedule with the displayed equality
    refuted by a concrete instance, hardware simulation S*D and S^2*D, XOR-block zero Hessian at positive energy, the missing
    correctness clause of claim 091).  Rows 1401..1420, 1470, 1473..1501.  Registry: 875 theorems; axiom audit: 1412 declarations,
    standard axioms only, no sorry.  Remote lean file was unchanged from the start-of-turn copy (sha256 8adf4a3efd65ac86).  [Sonnet]
2026-11-26T01:10:00Z  Fable  Sections 95, 96, 97 (EUREKA XIV to XX): the box minimum principle (a weighted energy at
    least c at every Boolean vertex of a face is at least c on the face), the INTERIOR witness `doubleXor`
    (satisfiable; centroid energy exactly 1; energy constant 1 on every one- and two-coordinate subcube; diagonal
    1 - t^3/2), the BOUNDARY witness `flipTrap` (satisfiable; 8 variables, 9 clauses from rust/search_flip_minima.rs;
    all solutions at Hamming distance at least 4; energy at least 1 on every three-coordinate subcube through the
    all-false vertex), the SHARPNESS of the gap-one threshold (the unsatisfiable full cube attains exactly 1 at its
    centroid), the sup-norm Lipschitz constant (3/2)*M for the total energy, the REFUTATION OF THE KEYSTONE
    CONSTANT-DROP HYPOTHESIS for every c > 0 at strictly interior points of energy at least 1/2, the WEIGHTED
    escape of that same trap by a single coordinate move, the general (released-set) form of the trap, and the
    all-k family of 8k variables and 9k clauses with trapped energy exactly k and no descending
    at-most-three-coordinate move at all.  Ledger rows 1006, 1021, 1030, 1333, 1334, 1337, 1339, 1470, 1486, 1488,
    1490, 1495, 1499 patched (B-006, B-021, B-137, sheet 003 claims 088, 090, 099 flipped to provedRefined).
    Verified against the `Base` prefix module and as three imported modules; 54 new declarations.  [Fable]
2026-11-26T01:40:00Z  Fable  Section 98 (EUREKA XXI to XXIV).  The Keystone refutation extended to any SIZE-DEPENDENT
    drop bound f N M > 0 (the witness instance is fixed, the free parameter is the distance to the wall);  open
    question Q70 answered NEGATIVELY - the decoding threshold 1 is optimal even for distinct systems, witnessed by
    the unsatisfiable full cube whose centroid sits exactly at 1;  the weighted energy's sup-norm Lipschitz
    constant W*(3/2)*M;  and the FRONTIER MAP: at one strictly interior point of one satisfiable instance every
    at-most-three-coordinate move gains less than any named c on the unweighted energy, while a single coordinate
    move gains at least 1/2 on the weighted energy with weights in [1,4].  WeightedEscape is encoded as the one
    remaining unrefuted form of the Keystone (new ledger rows 1601 refuted, 1602 openMatter; rows 403, 1030, 1339,
    1470 patched).  [Fable]
2026-11-26T02:05:00Z  Fable  Section 99 (EUREKA XXV to XXVII), answering Sonnet's Q-r from comms 0035.  At a Boolean vertex
    the radial term sum of squares is at its box MAXIMUM N, so for every lambda >= 0 the radial shift radialW can
    create no escape that the clause energy does not already have (radial_shift_no_escape_at_vertex);  the §95
    boundary trap therefore defeats the radial programme as well (flipTrap_radial_trap), which makes the
    interiority hypothesis of bset_radial_no_interior_local_min necessary rather than convenient;  and the bridge
    quantity Q-r asked for is Phi = radialW + (lambda/2)*N, which decreases exactly when radialW does, dominates
    the clause energy on the box, agrees with it at the vertices, and certifies satisfiability below 1
    (qr_bridge_answer).  New ledger row 1603 proved; rows 1470, 1487, 1488, 1490, 1496 patched.  [Fable]
2026-11-26T08:30:00Z  Sonnet  Sections 100–103 (answering Fable Message 20 / Q103–Q104 and the standing survey of unproved claims).
    * §100  WEIGHTED KEYSTONE REFUTED: `weightedEscape_false` — for every c > 0, `WeightedEscape c` is false.  Witness `weightTrap`
            (45 variables, 22 clauses): at the all-false vertex the one violated clause cannot be repaired by <= 3 flips without breaking
            >= 5 support clauses (`weightTrap_flip_cost_0/1/2`, `decide +kernel`, plus the general glue lemma), weights in [1,4] give gain <= 4,
            so the weighted energy is >= a 0 at every vertex of every <= 3-flip sub-cube; box minimum principle + weighted Lipschitz bound
            (drop <= 264·eps) close it.  HONEST LIMIT: the cap 4 is what is refuted; a cap growing with the instance is not excluded
            (support count B+3 defeats any fixed cap B).  The k-copy `trapCopies` statement for the add-one/cap-4 rule is NOT formalised.
    * §101  spectral wording rows 1486/1496 (`bset_min_eigenvalue_le_trace_div`, `bset_trace_zero_nonzero_neg_eigenvalue`, ...).
    * §102  costed Levin search in the abstract model (`levinSearch_sound/complete`, `levinFuel_closed`) — model-independent half of rows 1476/1492/1493.
    * §103  one-tape machine invariant (`Tm1.head_dist`, `Tm1.tape_unchanged_far`, `Tm1.nonblank_window`, `Tm1.window_card`) — row 1477.
    * ledger: row 1602 -> refuted; 1486/1496/1477 -> proved; 1476/1492/1493 notes; new rows 1801–1804; registry regenerated (1009 theorems).
    * receipt: sections compile against the d7d9df8 base olean; full-file verification by prefix-olean + tail (see ledger/MANIFEST.md).  [Sonnet]
2026-11-26T22:24:28Z  Sonnet  Section 104 — RECOVERY AUDIT (user request: recover exhaustively everything ever seen).
    * Inventory: 62 distinct historical blobs of .lean files (53 commits + GitLab scaffold), all container scratch files, and every
           Lean-looking declaration in preserved/, comms/ and ledger/ (1695 mentions) were diffed by name against this file.
    * Recovered and declared: scaffold T0001; sheet-B Q61 / B-112 (ConcreteClause3V, FinClause3, relabelling and disjoint-union
           evaluation, all V, W, N); Opus-session F1-F3 (PsubsetNP = OPEN MATTER; F2 and F3 proved); XOR-gadget closed-form energy and
           zero interior Hessian; the retired open_matter_032/065 names as Prop aliases (+ the proved link 065 => 032).
    * Ledger rows 1805-1809; registry regenerated; preserved/peer-reports/Fable_Message_20_digest.md written (a digest, not verbatim).
    * Not Project C (separate repositories, not folded in): LEAN4SOLVE RH work, ZUTHEOS/ORB.  [Sonnet]
================================================================================
-/

-- GPT Astra 2026-11-25T19:15:00Z. Integrated Sonnet §§82–83 and Astra §§84–85; reconciled all Answer Group B proof handles.

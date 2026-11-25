# [Sonnet] The exhaustive question list (data).  Scores are Sonnet's assessment, recorded with a rationale; any entity may revise
# a score by editing this file and re-running tools/gen_questions.py.
# A = how well the question is answered NOW, counting what is known in the literature (1 = nothing known ... 10 = fully answered).
# P = how fully OUR Lean material corresponds to a perfect proof at the fullest resolution (0 = not even formally stated ...
#     5 = perfect: complete, all N, no sorry).
Q = [
# (items, sheets, class, question, A, P, lean handle, why)
("032,104,105,19", "1+2", "Q", "Is there γ,δ,h and c,k such that for EVERY distinct satisfiable 3-CNF (n vars, m clauses) the bounded-memory flow reaches energy < 1 within c(n+m)^k+c steps from a set of starts of measure ≥ ½ of the box? (open_matter_032)", 2, 1, "FlowPolynomialConvergence; open_matter_032_flow_polynomial_convergence", "statement exact; only reductions and per-start lemmas exist"),
("065,072", "2", "Q", "Same, with the sheet's rounding threshold 1/8 in place of 1 (the Keystone, open_matter_065)? Does it imply the 032 form (YES, proved) and is it equivalent to it?", 2, 2, "KeystoneEighth; keystoneEighth_implies_032", "one direction proved; converse unknown"),
("032", "1+2", "Q", "Is the set of starts from which the flow stalls at a non-solution rest point or saddle of measure zero for every distinct satisfiable formula (stable-manifold / center-manifold statement in Lean)?", 2, 1, "balanced_obstruction_is_null (one point only)", "only the single symmetric point is proved null"),
("032", "1+2", "Q", "Near-balanced systems: if some variable has nonzero signed degree, is the escape time from an ε-ball around the origin O(L_{b,c}(1/ε)) for the linearised flow with a rate independent of N (sandbox: ln(1/ε)/(hλ), λ≈1.4)?", 3, 1, "origin_force_free_iff_balanced", "iff for rest point proved; rate only numerical"),
("032,033", "1+2", "Q", "Does a measure ≥ ½ (or ≥ 1/poly) polynomial-escape premise yield only a RANDOMISED algorithm (restarts); what is the exact Lean statement of 'NP ⊆ RP' it gives, and which randomised-TM model do we adopt since Mathlib has none?", 5, 0, "—", "amplification by restarts is standard; no randomised TM in Lean"),
("033,042", "1+2", "Q", "DERANDOMISATION: is there an explicit start set S_n of size poly(n), computable in poly time, such that the flow from some s ∈ S_n solves every satisfiable F? This is the exact gap between the flow and P = NP.", 1, 0, "open_matter_033_flow_convergence_implies_PequalsNP", "no candidate set known; equals a BPP=P-type question for this process"),
("033,042", "1+2", "Q", "Can a Turing.TM2 machine be written (and proved correct) that simulates the discrete flow at polynomial precision and decodes by sign rounding, so that FlowPolynomialConvergence → PequalsNP is a complete proof?", 4, 2, "claim028_euler_global_error_bound; claim039_fixed_point_error_bound; headline_decoded_assignment_satisfies", "all analytic ingredients proved; machine construction absent"),
("034", "1", "Q", "Does the bounded-memory flow take 2^{Ω(N)} steps on 1-RSB / expander 3-SAT families (exponential trapping)? Which explicit family and which Lean-checkable invariant (energy barrier, conductance) would prove it?", 1, 0, "—", "no formal statement of the family; no barrier"),
("034", "1", "Q", "Trap multiplicity: do disjoint unions of the proved strict-local-minimum gadget give 2^{cN} non-solution Hamming local minima (rest vertices of the naive flow) on SATISFIABLE formulas?", 4, 1, "claim015_strict_nonsolution_local_minimum; naive_flow_rest_vertex_iff_hamming_local_min", "single gadget proved; product construction not written"),
("034", "1", "Q", "Memory escape from a trap: with memory capped at N², is the escape time from the claim-015 trap polynomial (explicit bound in L_{b,c}(N²)/γ)?", 3, 2, "claim017_memory_dominance_forces_flip; claim017_trap_released_by_memory_dominance", "uncapped exponential law proved; capped quantitative bound absent"),
("005", "1", "Q", "Define B(N) and κ(N) precisely (precision and stiffness at the satisfiability transition) and decide whether they are polynomial or exponential at density 4.267.", 2, 1, "claim005_time_times_stiffness_invariant", "only the invariant L·T proved"),
("041,042", "2", "Q", "Can the physical premise (finite energy, finite density, bounded SNR ⇒ polynomial TM simulability) be made a formal hypothesis class in Lean (a stated resource model) so that 041 becomes a theorem about that class?", 2, 0, "—", "needs an agreed physical axiom set"),
("043", "1+2", "Q", "P vs NP itself (PequalsNP on Mathlib's Turing.TM2): prove or refute.", 1, 1, "PequalsNP; P_vs_NP_exactly_one_holds", "formal statement only"),
("006", "1", "Q", "Formalise the four barriers (relativization, natural proofs, algebrization, GCT) as Lean statements and state precisely which of them the flow approach evades or is blocked by.", 1, 0, "—", "none formalised"),
("006,069", "1+2", "Q", "Path P ≠ NP: give an explicit family Φ_N and a Lean-checkable obstruction (tropical, cohomological, degree, circuit) with S(Φ_N) > N^{2c} for every c.", 1, 1, "one_univ_pnp_thm17_master_pathB_conductance_barrier_refutes_degree_c", "only the arithmetic implication proved"),
("069", "2", "F", "Formalise 'a deterministic algorithm running in T(N) ≤ N^c steps corresponds to a Boolean circuit of size O(N^{2c})' on Mathlib's TM2 (the TM-to-circuit translation).", 9, 0, "—", "classical (Pippenger–Fischer); not in Mathlib"),
("044", "2", "F", "Formalise the 2^{Ω(N)} resolution/DPLL lower bound for Tseitin and 3-XORSAT formulas on expanders (Urquhart; Ben-Sasson–Wigderson).", 9, 0, "dpll_nodes_bound (upper bound only)", "literature proof exists; no Lean"),
("044", "2", "F", "Formalise the 1-RSB shattering of the 3-XORSAT solution space into exponentially many clusters at the stated density (rigorous for XORSAT: Ibrahimi–Kanoria–Kraning–Montanari).", 6, 0, "claim007_xorsat_solution_count_is_power_of_two", "affine structure proved; clustering not"),
("007", "1", "F", "Cook–Levin: NP-completeness of 3-SAT on Mathlib's TM2 (verifier-circuit encoding), as a Lean theorem.", 9, 0, "InClassNP; encodePair", "Fable has taken it; definitions only so far"),
("007", "1", "F", "NP-completeness of Subset-Sum (and of the four 'native substrates' of the sheet) in Lean, with polynomial reductions defined on TM2.", 9, 0, "—", "depends on Cook–Levin"),
("007", "1", "M", "In what formal sense is the 4-substrate 'bitwise basis' OPTIMAL? Provide a cost measure (word operations per variable?) and a theorem that no listed alternative beats it.", 1, 0, "—", "optimality not defined"),
("025", "1", "F", "Bournez–Graça–Pouly: polynomial-length ODE solutions with polynomial right-hand side characterise P; formalise the equivalence.", 9, 0, "claim028_euler_global_error_bound", "only the Euler direction partly"),
("045", "2", "F", "Aspvall–Plass–Tarjan: 2-SAT is satisfiable iff no variable shares an SCC with its negation in the implication graph; and the O(N+M) time bound. Formalise.", 9, 3, "unit_propagation_equisatisfiable; resolution_sound", "unit propagation done; SCC criterion absent"),
("046", "2", "F", "Kasteleyn / Valiant: counting perfect matchings of planar graphs by one Pfaffian (determinant); formalise.", 9, 0, "—", "no Pfaffian counting in Mathlib"),
("047", "2", "F", "Klee–Minty cube forces 2^N simplex steps; Karmarkar interior point is polynomial. Formalise at least the Klee–Minty step count.", 9, 0, "—", "not modelled"),
("039,049", "1+2", "F", "Define the exact integer (fixed-point, saturating) update of the Rust engine in Lean and prove it equals the Euler step plus rounding of size ≤ 2^{-F}/2 per coordinate, so claim039's bound applies verbatim.", 7, 2, "claim039_fixed_point_error_bound; claim028_bits_polylog", "abstract bound proved; concrete scheme not written"),
("039,028", "1", "F", "Local truncation error τ of one Euler step of THIS ODE in terms of the proved Lipschitz constants (so τ is not an input).", 7, 2, "claim031_primal_field_jointly_lipschitz", "Lipschitz proved; second-order term not"),
("060,064", "2", "F", "Degree-3 variable splitting on Formula3 (fresh copy per occurrence + cyclic implication links): prove equisatisfiability and maximum degree 3 for every formula.", 8, 2, "cycle_implications_force_equal; split_copy_degree", "cycle gadget proved; renaming construction on Formula3 not written"),
("064,052", "2", "F", "An instruction-level cost model for one tick, O(M·(L_{b,c}(N))²), on an agreed machine (word-RAM with log-cost): choose the model and prove the count.", 3, 1, "claim064_per_tick_cost_count; claim064_per_tick_cost_dual_base", "counting identity proved"),
("022,023,052,055", "1+2", "H", "Hardware statements (O(1) XOR/POPCNT, cycle counts, cache and branch behaviour): which formal hardware model (word-RAM, cache-oblivious) do we adopt so they become theorems?", 3, 0, "—", "model not chosen"),
("058", "2", "M", "After pivot substitution the flow lives on a reduced arity-2 system: does the reduced CONTINUOUS flow preserve rest points, the 1/8 gap and a descent lemma relative to the original flow?", 2, 1, "unit_propagation_equisatisfiable; GF2System.unit_row_pins_variable", "equisatisfiability proved; flow relation not"),
("054", "2", "M", "The XOR gadget has zero force at the centre and energy ½ < 1. For instances mixing planted XOR cores with 3-SAT, is the escape time still polynomial from generic starts, or does the parity barrier stall the flow?", 2, 2, "xorGadget_balanced; xorGadget_zero_gradient_at_origin", "gadget exact; family not analysed"),
("056", "2", "M", "Eigenvector extraction: do the top eigenvectors of the frustrated correlation matrix ⟨p_i p_j⟩ yield only TRUE implied parity equations (soundness), and how many are recovered (completeness)?", 1, 0, "—", "no formal statement"),
("049", "2", "M", "Momentum, moving memory: is there a mechanical Lyapunov function Φ(x,p,a) for the full coupled symplectic flow (rise term h·γ·E from §36 handled)? Frozen memory is done.", 4, 3, "momentum_lyapunov_step; momentum_lyapunov_telescoped; ClauseSystem.coupled_rise_bound", "frozen memory proved; moving memory not"),
("049", "2", "M", "Does the mechanical Lyapunov inequality survive the box projection (momentum reset or reflection at the clamp)? Currently the orbit staying in the box is a hypothesis.", 3, 2, "momentum_lyapunov_telescoped (hypothesis hbox)", "hypothesis, not theorem"),
("049", "2", "M", "True leapfrog/Verlet (time-reversible, symplectic) instead of damped symplectic Euler: Lyapunov threshold in h?", 3, 1, "—", "not attempted"),
("032,049", "1+2", "M", "Is there a memory law whose coupled energy rise is O(h²) instead of O(h), so the stationarity floor 2h²γM of §36 disappears without shrinking h with the accuracy?", 2, 1, "ClauseSystem.coupled_rise_bound", "O(h) rise proved sharp for the present law"),
("032", "1+2", "M", "(Fable QC) Is the memory flow the continuous-time limit of clause-weighting local search (SAPS/PAWS)? State and prove the h→0 correspondence.", 3, 1, "—", "not stated"),
("019", "1", "M", "Asymptotic stability: is every satisfying vertex a Lyapunov-stable, locally attracting rest point of the box-clamped flow, with a basin of explicit measure in n and m?", 4, 2, "claim019_satisfiable_iff_memory_quiescent_state_exists", "rest states = solutions proved; stability and basin not"),
("040", "1", "E", "The satisfiability threshold of random 3-SAT: existence of a sharp threshold (Friedgut) and a rigorous value (≈4.267 is numerical). Which bounds can we prove in Lean (first-moment upper bound 5.19 is proved; improve to 4.51)?", 6, 1, "claim040_density_5_2_satisfiable_fraction_decays", "upper bound only"),
("103", "1", "Q", "Does a basis change linearising 3-SAT (to GF(2) or another tractable class) exist? Existence of an efficient one would settle P vs NP-level questions.", 1, 0, "claim007_3sat_solutions_not_closed_under_triple_sum", "only the non-affineness of 3-SAT proved"),
("065,032", "2", "M", "Worst-case vs structured families: is KeystoneEighth false for some structured satisfiable family (Tseitin-with-charge, pigeonhole-with-hole, planted-XOR-core)? A refutation would be a Lean theorem; sandbox shows the solved fraction falls with N at fixed budget.", 2, 0, "—", "no family analysed in Lean"),
("065", "2", "M", "If the Keystone is true, what is its polynomial? Sandbox: median steps ≈ linear in N at density 3 but the solved fraction at fixed budget falls with N. Determine the exponent k empirically with certified-satisfiable instances, then conjecture a proof strategy.", 2, 0, "—", "receipts 536; uncertified instances flagged"),
("surplus", "1+2", "F", "Håstad: for every ε > 0, distinguishing a MAX-3-SAT instance with all clauses satisfiable from one with at most 7/8+ε satisfiable is NP-hard; our greedy origin rounding gives exactly 7/8. Formalise tightness (the PCP theorem is not in Lean: which statement is the right interface?).", 9, 1, "maxsat_seven_eighths_vertex", "7/8 achieved; hardness not formal"),
("surplus", "1+2", "M", "Is E_a(x) the expected number of violated clauses under the product distribution P(x_i = +1) = (1+x_i)/2 (proved) a basis for a conditional-expectation derandomisation that makes the flow's decoder DETERMINISTIC beyond 7/8? Where does it break?", 4, 3, "energy_is_expected_violations; greedy_decodes_low_energy", "decoder proved from E<1; pushing below 7/8 is open"),
("108", "1", "V", "'Better representation' (claim 008): give a precise comparison of encodings (e.g., poly-time reductions preserving a stated cost) in which the continuous interior encoding is provably better than the Boolean search tree, or state that it is not.", 1, 0, "—", "not a formal statement yet"),
("010", "1", "H", "The 'physical reality' premise (information transitions simultaneously, not as isolated guesses): which formal physical axioms (locality, finite propagation speed, finite density) should be assumed, and what precisely follows?", 1, 0, "claim017_memory_dominance_forces_flip", "dynamics proved; physics not"),
("101,106,111", "1", "V", "Credences and predictive accuracy: should they be formalised (a Bayesian model over hypotheses) or removed from the project; what data would fix the numbers?", 1, 0, "—", "currently excluded as non-propositions"),
("109,112", "1", "V", "External material cited by the sheet (BSD synergy repository, receipt rust-ok:32, Constitution §III): please supply it so it can be ledgered; until then nothing can be checked.", 1, 0, "—", "not in this repository"),
("020", "1", "V", "Register usage of conventional solvers (claim 020): is there a formal solver model (MiniSat/CaDiCaL state) in which the statement is checkable, or should it be dropped?", 1, 0, "dpll", "only the DPLL abstraction exists"),

# ===== [Fable] questions Q51-Q70, 2026-11-25 UTC: gaps that Sonnet's Q1-Q50 do not cover =====
("043,003", "1+2", "F", "FAITHFULNESS: is this file's InClassP / InClassNP equivalent to the standard definitions, and to the sheet's own boxed question (claim 043)? Our NP uses witness length <= |x|^k + k and a TM2ComputableInPolyTime verifier on the alphabet Option Bool. Prove equivalence with (a) nondeterministic poly-time TM acceptance and (b) poly-time-verifiable relations. Without this, a proof of PequalsNP might not be a proof of P = NP.", 7, 1, "InClassP; InClassNP; PequalsNP; encodePair", "standard but unformalised; the definitions exist, the equivalences do not"),
("033,042", "1+2", "F", "Does PequalsNP (a decision statement) give the SEARCH version in our formalisation? Combine it with thm11_self_reduction_constructs_witness to prove: P = NP implies every NP relation's witnesses are poly-time constructible.", 9, 1, "PequalsNP_gives_total_correct_decider; thm11_self_reduction_constructs_witness", "self-reduction proved abstractly; the link to the TM model is missing"),
("055,057,070", "2", "F", "Prove that rowParity equals the parity of the hardware primitive: rowParity row x = (Nat.popCount ((row &&& mask x).toNat)) % 2, so the Lean model matches POPCNT & 1 exactly rather than only in spirit.", 9, 2, "rowParity; rowParity_xor", "the additive semantics is proved; the popcount identity is not stated"),
("031,064", "1+2", "M", "Is the descent-lemma step condition h*A*D <= 2 tight? The sandbox sees no energy increase even at h = 128/D (sandbox_fable.rs E4b). Determine the true threshold and whether the box clamp is what saves it; a sharp condition would shrink every step-count bound in the file.", 3, 2, "descent_lemma; naive_flow_step_descent", "sufficient condition proved; no matching lower bound"),
("032,065", "1+2", "M", "The decodable basin at a solution vertex has volume exactly M^(-N) (proved). Is there a satisfiable family whose TOTAL decodable volume is at most 2^(-cN) times the box, i.e. can the measure >= 1/2 premise of 032/065 be REFUTED by a volume argument rather than by a dynamical one?", 2, 2, "decodable_basin_has_positive_volume; volume_solutionBasin", "lower bound proved for one corner; no upper bound for the union of basins"),
("032,017", "1+2", "M", "Is the total memory sum_m a_m monotone along the coupled flow until every clause is satisfied, so that it can serve as a CLOCK bounding the number of trap releases? If not, what is the exact rise/fall balance?", 2, 0, "claim030_euler_orbit_bounded_forever; ClauseSystem.augmented_potential_drift_identity", "memory is bounded; monotonicity not investigated"),
("032,065", "1+2", "M", "Output-sensitive escape: does the flow reach E < 1 in time proportional to the NUMBER OF VIOLATED CLAUSES at the start rather than to M? An output-sensitive bound would make the Keystone plausible for instances that start near a solution.", 1, 0, "claim035_vertex_energy_counts_violated_clauses", "no time bound of any kind is proved"),
("012,013,403", "1+2", "M", "Non-distinct clauses: multilinearity and the energy-as-expectation identity need three DISTINCT variables per clause. What is the correct expectation identity when a variable repeats, and does a gap theorem survive with a different constant? (eureka_repeated_variable_counterexample shows the constant 1 fails.)", 3, 1, "energy_is_expected_violations; eureka_repeated_variable_counterexample", "the distinct case is proved; the repeated case has a counterexample and no replacement"),
("059,071", "2", "M", "Cross-lane recombination (claim 059): is the bitwise-majority backbone plus pi-phase tunnel SOUND - can it destroy every solution of a satisfiable instance? Give an invariant-preserving variant or a counterexample.", 1, 0, "swar_majority_lane", "the majority gate is lane-exact; its effect on the solution set is unexamined"),
("surplus", "1+2", "F", "Karloff-Zwick: 7/8 is achievable for SATISFIABLE MAX-3-SAT and optimal there. Formalise the optimality for satisfiable instances, which is distinct from Hastad's inapproximability (Q44).", 8, 1, "maxsat_seven_eighths_vertex", "7/8 achieved in Lean; optimality for satisfiable instances not stated"),
("meta", "1+2", "M", "ARCHITECTURE: ClauseSystem is indexed by Fin N / Fin M, which blocks product and union constructions - trap multiplicity (Q9), degree-3 splitting (060/Q28) and the reduced arity-2 flow (058/Q31) all stall on index arithmetic. Should the file generalise to an arbitrary Fintype index, and what is the migration cost for the existing theorems?", 5, 0, "ClauseSystem; Formula3", "an engineering question with a definite answer; nobody has priced it"),
("049,039", "2", "F", "Overflow safety of the Rust engine: prove that one_universe_poly_bitwave_engine.rs cannot overflow i32 for any N (a_max = N^2 clamped to 65536, Q_ONE = 1024, products shifted by 9 and 10), or exhibit the smallest N at which it does.", 4, 0, "clamp_interval_mem; claim050_momentum_stays_in_range", "ranges are proved abstractly; the concrete arithmetic is unchecked"),
("032,033", "1+2", "M", "Is the measure >= 1/2 threshold in FlowPolynomialConvergence NECESSARY? Would measure >= 1/poly(n) give the same consequences (with poly repetitions), and what does measure >= 2^(-o(n)) give? State the exact trade-off between the measure premise and the number of restarts.", 5, 0, "FlowPolynomialConvergence; decodable_basin_has_positive_volume", "standard amplification, but the exact statement for this flow is unwritten"),
("041,049,070", "2", "M", "PIPELINE COMPOSITION: the engine runs GF(2) pinning, then a SWAR warm start, then the symplectic flow. Is the COMPOSITION correct - does each stage's postcondition imply the next stage's precondition - and what is the composed invariant?", 2, 1, "GF2System.unit_row_pins_variable; pinned_collapse_equisatisfiable; swar_majority_lane", "each stage has lemmas; no composed statement exists"),
("meta,043", "1+2", "V", "QUANTIFIER FAITHFULNESS AUDIT: for every sheet item, is our encoding's quantifier order the one the sheet intends (forall N exists c versus exists c forall N)? projectC_thm9 and one_univ_pnp_thm14 handle a varying c(N); which other items are sensitive, and does any encoding silently weaken a claim?", 4, 2, "projectC_thm9_convergent_exponent_uniform_finite_ceiling; one_univ_pnp_thm14_convergent_exponent_uniform_polynomial_bound", "two items handled explicitly; no systematic audit"),
("045", "2", "M", "Unit-propagation iteration: prove that repeated propagation terminates in at most n rounds with a decreasing measure, and that the closure is unique (independent of the order of the unit clauses chosen).", 8, 1, "unit_propagation_equisatisfiable; assignCnf", "one step is proved in both directions; iteration and confluence are not"),
("045,048", "1+2", "M", "Is there a CONTINUOUS analogue of unit propagation inside the flow: does a unit clause (or a clause with two literals pinned) drive its remaining variable to the satisfying boundary within O(1/h) steps, so that the flow provably subsumes propagation?", 2, 0, "unit_propagation_equisatisfiable; ClauseSystem.flowStep", "the discrete rule and the flow exist side by side with no bridge"),
("049,064", "2", "M", "Does the sheet's step size dt = Theta(N^(-3)) have a matching LOWER bound - is a larger step provably unsafe for this vector field - or is the choice merely sufficient? (See also Q54 on the descent condition.)", 2, 1, "claim031_force_lipschitz_three_M_N_sq; descent_lemma", "sufficiency proved; necessity unexamined"),
("059,071,012", "2", "F", "Sheet-002 theorem 12 counts SWAR majority operations. The lane-exact majority is now proved (swar_majority_lane); what remains is a formal word-RAM cost statement in which '5 register ops replace 320 scalar ops' is a theorem rather than an accounting identity.", 9, 2, "swar_majority_lane; one_univ_pnp_thm12_swar_64_lane_majority_gate_speedup", "mathematics proved; the cost model is the open part (see Q30)"),
("403,066", "1+2", "Q", "Is the decoding threshold 1 optimal for DISTINCT systems: is there a constant theta > 1 such that total energy < theta still forces a satisfying vertex? (eureka_repeated_variable_counterexample shows 1 is sharp without distinctness; with distinctness the question is open.) A larger threshold would widen every basin in the file.", 2, 1, "eureka_gap_one; eureka_repeated_variable_counterexample; decodable_basin_has_positive_volume", "threshold 1 proved sufficient; no sharpness example for distinct systems"),
]

# [Fable audit 2026-11-25 UTC] score revisions, applied by tools/gen_questions.py.  Sonnet's original
# numbers stay above; each revision records a rationale.  Keyed by question number.
AUDIT = {
  3: (None, 2, "[Fable audit] P 1 -> 2: a positive-measure decodable basin is now proved (decodable_basin_has_positive_volume), an ingredient for the complement statement"),
  5: (8, None, "[Fable audit] A 5 -> 8: amplification by independent restarts is textbook, so the QUESTION is well answered in the literature; the missing randomised TM model is what P = 0 already records"),
  19: (None, 2, "[Fable audit] P 0 -> 2: the combinatorial half is now fully proved (circuitSat_iff_cnfSat: Circuit-SAT reduces to 3-SAT exactly, width <= 3, linear size); only the machine half (Q16) remains"),
  23: (None, 2, "[Fable audit] P 3 -> 2: unit propagation is proved in both directions but the Aspvall-Plass-Tarjan criterion itself is absent, which is ingredients rather than main lemmas"),
  30: (6, None, "[Fable audit] A 3 -> 6: word-RAM and cache-oblivious models are standard and settled in the literature; only OUR choice of model is pending, which is a decision rather than an unknown"),
}

# GPT Astra · 2026-11-25T03:40:10Z. Stable question order; previous questions retained.
Q.extend([
    ('032,033,065', '1+2', 'M', 'At a polynomial tick horizon, what lower bound on the volume of starts hitting a threshold with a margin of at least 2^(-poly(input length)) survives rounding both the start and the trajectory?', 3, 2, 'strict_hit_is_open; strict_hit_has_rational_start', 'Qualitative openness supplies rational witnesses but no uniform margin or denominator.'),
    ('032,033,042,065', '1+2', 'M', 'Can a single computable triple of flow parameters be specified with a polynomial-time bit oracle, or can one prove that replacing the existential real parameters by such a triple preserves the half-volume bound for all input sizes?', 3, 2, 'FlowPolynomialConvergence; KeystoneEighth', 'The existing quantifiers permit arbitrary fixed reals. Approximating one successful finite run does not give one effective triple for all formulas.'),
    ('032,033,042', '1+2', 'M', 'What structural bound on the family of finite-horizon successful-start sets gives a polynomial-time constructible hitting set, and how does the construction use more than volume and openness?', 3, 2, 'finite_starts_miss_full_measure_open_set', 'Even full-volume relatively open subsets can avoid any prescribed finite list. The missing input to Q6 is a property of actual flow basins.'),
    ('019,104', '1', 'M', 'When neutral satisfying faces contain arbitrarily close rest states, which solution set or quotient should be the attracting object, and under which transverse nondegeneracy hypotheses does it attract a neighborhood?', 3, 2, 'satisfying_vertex_fails_local_attraction; astraEdge_constant_ode', 'The vertex-level assertion in Q39 has a counterexample. Attraction to a set is a different measurable target.'),
    ('032,060,064,065', '1+2', 'M', 'For the mixed binary/ternary split, which continuous energy and scaling of link strength or time transfers an escape or basin-volume bound back to the original formula, including starts off the equal-copy diagonal?', 3, 2, 'occurrence_split_equisatisfiable; cube8_has_no_exact_three_degree_three_reduction', 'The split preserves Boolean models. The exact-width target is obstructed, and Boolean equivalence supplies no distribution or trajectory comparison.'),
    ('039,049,065', '1+2', 'M', 'Which shadowing estimate applies to the actual two Rust tick maps, with directed truncation, boundary clipping, damping and their different zero-crossing kicks, and what margin makes their decoded witness insensitive to those effects?', 3, 2, 'q10_pair_shift_not_nearest; q10_energy_truncation; fixed_shift_remainder', 'Pair-product and cubic bounds are available. Neither code is licensed to use a nearest-rounding trajectory estimate without a separate derivation.'),
    ('058,064,070', '2', 'M', 'For a nonunit affine pivot depending on several free variables, what substitution representation bounds the size and arity of the residual clauses and permits reconstruction of a certificate for the original formula?', 3, 2, 'equality_row_models_iff; equality_row_has_no_pinned_column', 'Rank reduction can occur with zero forced bits. The current Rust extractor only returns singleton pins.'),
    ('022,023,052,064', '1+2', 'F', 'Which input encoding and preprocessing contract charges for declared but unused variable indices, and should time and working memory be measured before or after compacting to active variables?', 6, 2, 'no_uniform_clause_only_budget; register_payload_fits_four_KiB_iff', 'Both per-clause and per-variable passes appear in the source. Padding the declared variable count changes their relation to the encoded input length.'),
])
Q[5] = (*Q[5][:6], 'strict_hit_has_rational_start; finite_starts_miss_full_measure_open_set', Q[5][7])
AUDIT[6] = (None, 2, '[GPT Astra] A rational witness exists per strict finite-time hit. Measure and openness alone do not produce a finite hitting set.')
Q[22] = (*Q[22][:6], 'binary_cnf_satisfiable_iff_scc', Q[22][7])
AUDIT[23] = (9, 4, AUDIT[23][2] + ' · [GPT Astra] Both directions proved. Linear-time executable realization remains.')
Q[25] = (*Q[25][:6], 'q10_pair_shift_not_nearest; q10_energy_truncation', Q[25][7])
AUDIT[26] = (None, 3, '[GPT Astra] Exact truncation rules out nearest rounding at a real Q10 pair product. Whole-step error is open.')
Q[27] = (*Q[27][:6], 'occurrence_split_equisatisfiable; occurrence_split_degree_exact; cube8_has_no_exact_three_degree_three_reduction', Q[27][7])
AUDIT[28] = (10, 5, '[GPT Astra] Mixed-width construction proved; exact-width distinct interpretation ruled out.')
Q[38] = (*Q[38][:6], 'satisfying_vertex_fails_local_attraction; astraEdge_constant_ode', Q[38][7])
AUDIT[39] = (10, 5, '[GPT Astra] The universal point-attraction question has a counterexample; attraction to a solution set is a new question.')
Q[52] = (*Q[52][:6], 'rowParity_popcount_assignment', Q[52][7])
AUDIT[53] = (10, 5, '[GPT Astra] All widths, including zero. BitVec.cpop is the toolchain primitive.')
Q[57] = (*Q[57][:6], 'shared_clause_expectation; shared_gap_one_all_formulas', Q[57][7])
AUDIT[58] = (9, 5, '[GPT Astra] Shared-variable interpolation restores expectation and gap one. The old raw-product counterexample still applies.')
Q[58] = (*Q[58][:6], 'majority_of_models_can_fail; safe_majority_from_certified_parent', Q[58][7])
AUDIT[59] = (8, 3, '[GPT Astra] Bare majority can lose satisfaction; checking the result is sufficient given a certified fallback. Tunnel behavior is separate.')
Q[61] = (*Q[61][:6], 'q10_gradient_term_range; q10_degree_three_accumulator_safe', Q[61][7])
AUDIT[62] = (None, 2, '[GPT Astra] Single terms and a degree-three accumulator are bounded; unrestricted complete-engine arithmetic is open.')
Q[69] = (*Q[69][:6], 'distinct_decoding_threshold_sharp', Q[69][7])
AUDIT[70] = (10, 5, '[GPT Astra] The distinct eight-clause cube is unsatisfiable with energy exactly one at the origin.')

# GPT Astra · 2026-11-25T04:37:25Z. Follow-ups to ASI Part A.
Q.append(('032,065', '1+2', 'M', 'After sound parity elimination, what computable rule detects a remaining stationary point with vanishing quadratic directions and selects a feasible move of higher order? Give an inverse-polynomial net decrease or a finite amortized bound that also covers cancellations across clauses.', 3, 2, 'astraB_xor_ray_flat_through_order_two; astraB_doubleParity_pair_obstruction', 'The doubled parity example needs preprocessing or a move involving at least three coordinates. No bound for the remaining formulas follows.'))
Q.append(('032,033,065', '1+2', 'M', 'For the normalized soft-max at b=M^8, which update and initialization reach V < log_b(2M-1) on every satisfiable residual formula? Give the polynomial hitting bound and a finite-precision margin at the first certified hit.', 3, 2, 'astraB_soft_formula_sat_iff; astraB_soft_doubleParity_no_pair_descent', 'The repaired target certifies a solution. Existence of a good corner does not bound the time needed to enter this sublevel.'))
Q.append(('039,049,064', '1+2', 'F', 'Given the first-tick phase gap of 125/512 at seed 4128, what trajectory error bound or direct discrete invariant transfers a proven mathematical hit to a verified witness in the gated Rust solver before its cutoff?', 3, 2, 'astraB_rust_real_tick_mismatch; astraB_euler_local_remainder', 'The public initializer reaches a first-tick gap at seed 4128. The gated force discrepancy already exceeds half of one Q10 unit.'))
Q[8] = (*Q[8][:6], 'astraB_trapCopies_all_single_flips; astraB_trapCopies_naive_rest; astraB_trapCopies_pattern_injective; astraB_nonempty_pattern_count', Q[8][7])
AUDIT[9] = (10, 5, '[GPT Astra] An explicit 13-clause gadget gives satisfiable ordered 3-CNFs on 3k variables with at least 2^k-1 distinct positive-energy strict Hamming minima. All are rest vertices for the unweighted projected step.')
Q[25] = (*Q[25][:6], 'astraB_seed4128_initializes; astraB_seed4128_first_tick', Q[25][7])
AUDIT[26] = (9, 4, '[GPT Astra] The requested uniform half-Q10 comparison has a reachable counterexample. Uniform altered-solver or trajectory-transfer bounds are open.')
Q[26] = (*Q[26][:6], 'astraB_euler_local_remainder; claim031_primal_field_jointly_lipschitz', Q[26][7])
AUDIT[27] = (9, 4, '[GPT Astra] A normed-space path theorem derives the constant LB/2. Instantiating a piecewise projected trajectory across switching times is open.')
Q[34] = (*Q[34][:6], 'astraB_projected_descent; astraB_soft_gradient_flow_identity', Q[34][7])
AUDIT[35] = (None, 3, '[GPT Astra] First-order box projection and normalized soft-gradient flow are checked. Momentum reset or reflection is a separate mechanical step.')
Q[35] = (*Q[35][:6], 'astraB_verlet_modified_invariant; astraB_verlet_subcritical_weight; astraB_verlet_physical_energy_rises', Q[35][7])
AUDIT[36] = (None, 3, '[GPT Astra] The harmonic undamped map has an exact positive modified energy for |h|<2. The nonlinear damped and projected model is open.')
Q[37] = (*Q[37][:6], 'astraB_raw_weight_update; astraB_weight_offset_mismatch; astraB_centered_weight_exact', Q[37][7])
AUDIT[38] = (None, 3, '[GPT Astra] The centered affine recurrence matches the memory Euler update. Establishing an actual joint limit of discrete variable flips remains open.')

# GPT Astra · 2026-11-25T05:40:47Z. Fixed-flow resolutions and follow-up questions.
Q.extend([('032,065', '1+2', 'M', 'Which computable parameter rule depending on clause count or incidence yields a quantitative escape bound on the matched-block examples while keeping total simulation bit cost polynomial?', 3, 2, 'shield_dimension_schedule_obstruction; shield_unique_support_half_failure', 'Fixed triples fail with unique supports. Schedules in the variable count alone fail with repeated clauses.'), ('032,060,064,065', '1+2', 'M', 'What exact preprocessing or certified plateau move does the GF(2) or symplectic hybrid apply to the unique-support shield family, and which invariant proves that the transformed instance or trajectory escapes the trap?', 3, 2, 'shield_unique_support_half_failure; star_neutral_then_solve; astraB_pivot_field_mismatch', 'Unique supports defeat simple deduplication. Equivalence of Boolean solutions does not transport a dynamical escape proof.'), ('032,033,065', '1+2', 'M', 'For projected soft-max descent, which certified smoothness bound and finite-precision step margin apply to overlapping clauses and suffice, with a progress estimate, for the proposed polynomial hitting bound?', 3, 2, 'soft_twin_gradient_bound_fails; soft_stationary_curvature; astraB_projected_descent', 'The proposed two-clause constant fails. A valid descent step still needs a progress estimate up to the repaired decoding threshold.')])
Q[0] = (*Q[0][:6], 'shield_refutes_half_volume; shield_unique_support_half_failure', Q[0][7])
AUDIT[1] = (10, 5, '[GPT Astra] Negative answer even with unlimited time and unique supports.')
Q[1] = (*Q[1][:6], 'shield_refutes_eighth; shield_keystones_iff', Q[1][7])
AUDIT[2] = (10, 5, '[GPT Astra] Both fixed-flow formulations are false and hence equivalent as propositions.')
Q[2] = (*Q[2][:6], 'shield_snap_orbit; shield_corner_volume; shield_unique_support_half_failure', Q[2][7])
AUDIT[3] = (8, 3, '[GPT Astra] A positive-volume box reaches the same wrong primal corner in one step. Full-state memory limits and smooth stable manifolds require separate arguments.')
Q[71] = (*Q[71][:6], 'shield_refutes_half_volume; shield_dimension_schedule_obstruction', Q[71][7])
AUDIT[72] = (10, 5, '[GPT Astra] No fixed real triple at all satisfies the stated half-volume condition.')
Q[78] = (*Q[78][:6], 'astraB_doubleParity_pair_obstruction; star_strict_move_all_primary; star_neutral_face; star_neutral_then_solve', Q[78][7])
AUDIT[79] = (5, 3, '[GPT Astra] Strict improvement in a ternary star can require arbitrarily many simultaneous coordinate changes. Certified neutral motion solves this family.')

# Signed GPT Astra · 2026-11-25T05:40:47Z. The full state includes all memory coordinates.
Q[2] = (*Q[2][:6], 'shield_rest_fixed; shield_positive_wrong_basin; shield_memory_geometric', Q[2][7])
AUDIT[3] = (10, 5, '[GPT Astra] For the canonical discrete map the answer is negative. All starts in an explicit positive-volume box converge to one nonsolution fixed point, including the memory vector. Smooth ODE dynamics have different hypotheses.')

# Fable · 2026-11-25 (UTC).  Score revisions after §65–§66 and §75.  These MERGE with any revision already
# recorded for the same question: the scores are the maximum of the two and both rationales are kept, so a
# later audit never silently lowers an earlier one.  Added by Fable; do not replace with plain assignment.
def _fable_audit(n, a, p, note):
    if n in AUDIT:
        a0, p0, n0 = AUDIT[n]
        a = a0 if a is None else (a if a0 is None else max(a, a0))
        p = p0 if p is None else (p if p0 is None else max(p, p0))
        note = n0 + " · " + note
    AUDIT[n] = (a, p, note)

def _fable_names(i, extra):
    have = [s.strip() for s in (Q[i][6] or "").split(";") if s.strip()]
    for nm in extra.split(";"):
        nm = nm.strip()
        if nm and nm not in have: have.append(nm)
    Q[i] = (*Q[i][:6], "; ".join(have), Q[i][7])

_fable_audit(70, 4, 4, "[Fable audit 2026-11-25] SETTLED for total energy: the unsatisfiable eight-clause cube on three distinct variables has energy exactly 1 at the centroid, and §75 strengthens this to energy IDENTICALLY 1 on all of R^3 (astraCube8_energy_identically_one), so no threshold theta > 1 can exist and no dynamics can lower it anywhere.")
_fable_audit(55, 2, 3, "[Fable audit 2026-11-25] P 2 -> 3: both volumes are now proved - the L1 decodable corner has volume M^(-N) and the L-infinity tube has volume eps^N for every eps < 1/4, independent of M (eighth_tube_volume_lower_bound, L1_corner_threshold).")
_fable_audit(34, 5, 4, "[Fable audit 2026-11-25] A 4 -> 5, P 3 -> 4: the soft-max potential removes the memory ODE by construction and its force bound is proved - 1-Lipschitz in the clause energies for every base b > 1, hence 3/2-Lipschitz in the sup norm (softMax_lipschitz, softMax_potential_lipschitz_on_box).")
_fable_audit(37, 4, 2, "[Fable audit 2026-11-25] A 2 -> 4, P 1 -> 2: the soft-max route eliminates the O(h) rise term by construction (no memory ODE at all), and the DLM/SAPS update is an exact Euler step of the bounded-memory law at every step size (saps_update_is_euler_step_of_memBounded).")
_fable_audit(32, 5, 4, "[Fable audit 2026-11-25] A 2 -> 5, P 2 -> 4: the mixed planted-XOR family now has an EXACT Lean witness. On the SATISFIABLE double-parity formula the energy at the centroid is exactly 1, EVERY pair coefficient vanishes there (doubleParity_all_pair_coefficients_vanish), the plain bounded-memory flow keeps energy 1 forever from the centroid, and the three-coordinate diagonal step escapes in one move (energy 1 - t^3). The escape ARITY is pinned at 3; a general selection rule is what remains open.")
_fable_audit(79, 4, 3, "[Fable audit 2026-11-25] the detection side has an exact answer on the witness - every pair coefficient vanishes at that centroid and the higher-order move is the three-coordinate diagonal, which drops the energy to 1 - t^3 in ONE step - and the amortized target replaces the per-epoch one: an AVERAGE drop d > 0 suffices, giving energy < 1 within ceil(M/(8d)) epochs and exactly M epochs at d = 1/8 (keystone_epochs_le_M_at_drop_one_eighth), with energy-raising epochs allowed. Open: the computable selection rule and the inverse-polynomial average on EVERY satisfiable residual formula.")
_fable_names(31, "doubleParity_all_pair_coefficients_vanish; doubleParity_diagonal_escape; pair_escape_not_universal_on_satisfiable; keystone_hypothesis_fails_for_plain_flow_on_satisfiable")
_fable_names(78, "doubleParity_all_pair_coefficients_vanish; doubleParity_diagonal_escape; keystone_from_average_drop; keystone_epochs_le_M_at_drop_one_eighth")
_fable_names(69, "astraCube8_energy_identically_one")
_fable_names(54, "eighth_tube_volume_lower_bound; L1_corner_threshold")

# GPT Astra · 2026-11-25T09:38:04Z UTC. Follow-up questions for the verified local integration.
Q.extend([
    ("032,060,064,065", "1+2", "M", "Which concrete symmetry-breaking move does the intended solver take on the 12-variable checker after the same-triple XOR scan returns no equation, and what signed progress can it certify from the prescribed 25 starts?", 2, 2, "checker_all_modes_no_average; unique_support_excludes_block; checker_all_25_starts", "An untouched balanced block keeps total energy at least one under every shared scalar schedule."),
    ("032,033,065", "1+2", "M", "How does the intended solver identify and leave neighborhoods in which the squared soft gradient is arbitrarily small while the objective gap stays positive, and what polynomial bound pays for those exits?", 2, 2, "checker_soft_gap; checker_PL_fails_near_centroid; soft_projected_step_descent", "Pointwise descent holds. Deleting the centroid alone cannot give the required uniform gradient-gap inequality."),
    ("007,042", "1+2", "F", "Which uniform encoding of a finite TM2 stack configuration into Boolean cells supplies the initial and accepting boundary constraints and bounds the number of local layers per machine step in the bounded tableau?", 3, 2, "tableau_formula_correct; local_tableau_size", "The finite local rule and transition clauses are checked. The machine compiler and endpoints are missing."),
    ("1086", "B", "F", "For B-086, which estimate bridges the proposed two-step blocking argument to 4.506 under uniform sampling of signed triples on distinct variables, or which structural typicality estimate should replace that step?", 2, 2, "minimal_satisfier; blocker_joint_upper; blocker_rate_at_4667", "The one-step exponential rate at 4.667 is certified. The transfer to the random model and the separate two-step estimate are open."),
])

# Reserve Q79–Q90 for the owner's official Answer Group B. Apply the mapping
# after historical reviews so their scores and theorem handles travel with them.
from pathlib import Path
import re

_answer_b = Path(__file__).resolve().parents[1] / "preserved/ASI_Answer_GroupB.md"
_frontier = {}
for _line, _text in enumerate(_answer_b.read_text(encoding="utf-8").splitlines(), 1):
    _heading = re.match(r"\s*\* \*\*`Q(\d+) \[(.*?)\]`:\*\*", _text)
    if _heading:
        _number = int(_heading[1])
        if _number in _frontier:
            raise ValueError(f"Duplicate official question Q{_number}")
        _frontier[_number] = (_heading[2], _line)
if set(_frontier) != set(range(79, 91)):
    raise ValueError("The official Answer Group B must supply Q79 through Q90")

# Editorial classifications refer to the question, not a score of its answer.
_official_meta = [
    ("B-126", "F"), ("B-127", "F"), ("B-128", "M"), ("B-129,B-130", "M"),
    ("B-131..B-134", "M"), ("B-135", "F"), ("B-136", "F"), ("B-137", "M"),
    ("B-138", "H"), ("B-139", "Q"), ("team", "V"), ("B-131..B-134", "F"),
]
_official = []
for _id, (_items, _class) in enumerate(_official_meta, 79):
    _title, _line = _frontier[_id]
    _official.append((_items, "B", _class, _title, None, None, "",
                      f"Official ASI Answer Group B, line {_line}. See ANSWER_GROUP_B_REVIEW.md."))
Q[78:78] = _official
AUDIT = {(i + 12 if i >= 79 else i): value for i, value in AUDIT.items()}

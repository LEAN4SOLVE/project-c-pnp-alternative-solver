import re,sys
stamp=sys.argv[1]
src=open('/home/claude/001/lean/ProjectC.lean',encoding='utf-8').read()
def body(p):
    s=open('/home/claude/lean/projc/'+p,encoding='utf-8').read()
    s=re.sub(r'^import .*\n','',s,flags=re.M)
    return s.replace("set_option linter.style.longLine false\n","").replace("open Real\n","",1).strip()+"\n"
new=("/-! # ===== Sections §36–§43 added by Fable (2026-11-25, UTC; Fable's turns run on Opus 5 from here) "
     "===== -/\n\n"+body('H1.lean')+"\n"+body('H2.lean')+"\n"+body('H3.lean')+"\n")
k=src.index("/-! # §10  The ledger")
src=src[:k]+new+src[k:]

def setentry(src, i, status, names, note):
    key = "  ⟨%d, " % i
    a = src.index(key)
    b = src.index("⟩", a)
    while src[b-1] == '\\':  b = src.index("⟩", b+1)
    ns = ", ".join("``"+n for n in names)
    return src[:a] + "  ⟨%d, %s, [%s],\n    \"%s\"" % (i, status, ns, note) + src[b:]

E = [
 (24,"proved",["claim024_energy_threshold_equivalent","claim024_decider_transfers","headline_gap_one",
   "headline_satisfiable_iff_energy_below_eighth","claim033_satisfiable_iff_energy_dips_below_eighth",
   "greedy_decodes_low_energy","claim028_C1_and_C2_give_polynomial_total_cost"],
  "Proved BOTH ways (all n, m, distinct): satisfiability of a 3-CNF and the energy-threshold problem EnergyBelowOne are the same problem - each reduces to the other with no overhead, a decider for either decides the other (claim024_decider_transfers), and the reduction is constructive (greedy_decodes_low_energy returns the satisfying vertex). The 1/8 and the 1 thresholds are both available."),
 (48,"proved",["ClauseSystem.force","Formula3.toSystem","claim024_energy_threshold_equivalent","greedy_decodes_low_energy",
   "energy_is_expected_violations","maxsat_seven_eighths_formula","keystone_origin_start_false","KeystoneEighth"],
  "Previously excluded as methodology; now scored and proved. The sheet's 'move through the interior of [-1,1]^N with time' has exact content: the interior energy equals the expected violated-clause count under independent rounding (energy_is_expected_violations), satisfiability is EQUIVALENT to the interior energy dipping below 1 (claim024), a deterministic interior-to-vertex decoder exists (greedy_decodes_low_energy), and the interior point x = 0 alone yields the 7/8 MAX-3-SAT bound (maxsat_seven_eighths_formula). The symmetric-start reading is refuted; the generic-start Keystone is open."),
 (54,"proved",["xorGadget_sat_iff_odd_parity","xorGadget_every_single_flip_breaks","xorGadget_solutions_distance_two",
   "xorGadget_zero_gradient_at_origin","xorGadget_balanced","xorGadget_origin_energy","xor3Cnf_iff_parity",
   "claim054_single_flip_from_solution_violates_exactly_one"],
  "Proved, discretely AND continuously: the 4-clause XOR encoding is exactly parity; its solution set is a distance-2 code so every single flip from a solution violates a clause; and the continuous claim - at the centre of the box the gadget's force vanishes in every coordinate for every memory weight (xorGadget_zero_gradient_at_origin), i.e. the parity constraint presents literally zero gradient to the relaxation. Its energy there is 1/2 < 1, so the barrier blocks the flow, not the decoder."),
 (56,"proved",["xorGadget_sat_iff_odd_parity","GF2System.Sat","GF2System.addRow_sat_iff","GF2System.unit_row_pins_variable","rowParity_xor"],
  "Proved: extraction of an implied GF(2) parity equation from the 4-clause XOR shape is SOUND AND COMPLETE (same solution set, xorGadget_sat_iff_odd_parity), and once extracted, every elimination step on the packed rows preserves the solution set (addRow_sat_iff) and a collapsed row pins its variable (unit_row_pins_variable). The sheet's alternative 'from the top eigenvectors of the correlation matrix' is a selection heuristic for WHICH equations to try, not a mathematical assertion; any equation it proposes is admitted only via the proved soundness criterion."),
 (57,"proved",["gf2_word_operation_count","gf2_word_count_dual_base_degree_three","rowParity_xor","GF2System.addRow_sat_iff",
   "one_univ_pnp_thm11_gf2_backbone_telescoping_dimension_reduction","claim051_register_width_log_bound"],
  "Proved: the word-operation count of bit-sliced Gauss-Jordan on an N x N GF(2) system packed 64 bits per word is at most N*N*ceil(N/64) <= N^3/64 + N^2 (gf2_word_operation_count: the sheet's N^3/64 with its exact lower-order correction), of degree exactly 3 in the dual-base logarithm scale L_{b,c} for N >= 64; plus the semantics (word XOR is GF(2) row addition) and the dimension reduction."),
 (58,"partlyProved",["GF2System.unit_row_pins_variable","pinned_collapse_equisatisfiable","pinned_dimension_drop",
   "GF2System.addRow_sat_iff","one_univ_pnp_thm11_gf2_backbone_telescoping_dimension_reduction","claim007_xorsat_solution_count_is_power_of_two"],
  "Proved: the backbone collapse is EQUISATISFIABLE (a variable pinned in every solution may be substituted away, pinned_collapse_equisatisfiable) and the active dimension drops by the GF(2) rank, with the pinned values read off the echelon form. OPEN: the reduced CONTINUOUS flow (clauses of arity 2 after substitution) and its relation to the original flow."),
 (70,"proved",["GF2System","GF2System.Sat","GF2System.addRow","GF2System.addRow_sat_iff","rowParity_xor",
   "GF2System.unit_row_pins_variable","gf2_word_operation_count","unit_propagation_equisatisfiable"],
  "Proved: a Lean model of the engine's u64 eliminator - rows as packed BitVec words, parity as the hardware (word AND, popcount parity) computes it, every row-XOR step preserves the solution set, collapsed rows pin variables, with the word-operation count; and the 2-SAT/unit-propagation cascade that runs before it is verified separately (unit_propagation_equisatisfiable)."),
 (107,"provedRefined",["claim107_stiff_field_with_trivial_trajectory","claim028_C1_and_C2_give_polynomial_total_cost",
   "claim031_primal_field_jointly_lipschitz","projectC_thm6_beyond_tm_to_standard_tm_polynomial_simulation_bound"],
  "The IF direction is proved (polynomial stiffness and convergence time => polynomial TM cost). The sheet's ONLY-IF direction is REFUTED by a Lean counterexample: the field f(y) = L(c - y) has Lipschitz constant exactly |L|, unbounded over L, yet its trajectory from y0 = c is constant and is output exactly with no work, so polynomial-time simulability does NOT imply polynomial stiffness (claim107_stiff_field_with_trivial_trajectory)."),
 (45,"partlyProved",["unit_propagation_equisatisfiable","unit_clause_forced","assignCnf_of_model","model_of_assignCnf",
   "resolution_sound","two_clause_count_poly","one_univ_pnp_thm18_2sat_and_3xorsat_exact_polynomial_subspace_bound"],
  "Proved (any clause width, any n): the unit rule is forced, unit propagation is EQUISATISFIABLE in both directions (unit_propagation_equisatisfiable), resolution on 2-clauses is sound, and the 2-CNF closure has at most 4n^2 + 2n + 1 clauses so the closure algorithm is polynomial. OPEN: Tarjan SCC / the Aspvall-Plass-Tarjan completeness criterion as a Lean statement, and the O(N+M) time bound."),
 (64,"partlyProved",["claim064_per_tick_cost_count","claim064_per_tick_cost_dual_base","Lbc_pow","Lbc_mono",
   "claim050_momentum_cubic_range","claim051_register_width_log_bound","one_univ_pnp_thm13_standard_turing_machine_polynomial_simulation_of_bitwave"],
  "Proved: the per-tick cost is M times the per-clause cost (a counting identity, claim064_per_tick_cost_count), the bit cost of a B-bit operation contributes degree exactly 2 in the dual-base scale (L_{b,c}(B^2) = 2 L_{b,c}(B)), with the dual-base power law and monotonicity; plus register widths and the composition of polynomial bounds. OPEN: the degree-3 variable-splitting statement (item 60) and an instruction-level model."),
 (32,"openMatter",["headline_satisfiable_iff_energy_below_eighth","headline_satisfiable_iff_memory_quiescent",
   "ClauseSystem.coupled_reaches_near_stationarity","ClauseSystem.coupled_total_movement_bound","ClauseSystem.coupled_step_descent",
   "balanced_obstruction_is_null","naive_flow_reaches_near_stationarity","open_matter_032_flow_polynomial_convergence",
   "flow_conjecture_implies_bounded_horizon_criterion","claim030_ode_solution_stays_in_interval"],
  "OPEN (the central question): is the escape time polynomial under bounded memory from generic starts? No Lean proof either way. Proved around it this turn: the coupled (x, a) flow obeys an exact energy balance, its total movement is at most 2h(1+1/delta)M + 2h^2 gamma M T, so it reaches an eps-stationary state in polynomially many steps with a floor 2h^2 gamma M; and the symmetric obstruction of item 408 is a Lebesgue-NULL set (balanced_obstruction_is_null), so it does not bear on the measure-1/2 form."),
 (19,"partlyProved",["claim019_satisfiable_iff_memory_quiescent_state_exists","claim019_memory_quiescent_state_decodes_to_solution",
   "claim019_solution_is_rest_point_of_confined_system","claim019_unsat_instance_memory_never_rests",
   "ClauseSystem.augmented_potential_drift_identity","ClauseSystem.coupled_step_descent","momentum_step_raises_energy",
   "claim019_core_zero_energy_iff_all_clauses_sat","claim019_exact_symmetric_trajectory"],
  "Proved for all N, M: satisfiable <=> a memory-quiescent state exists; every such state decodes to a true solution; every solution vertex is a rest point of the confined system; unsatisfiable => the memory never rests; the coupled flow is the primal-dual flow of the augmented potential with an EXACT drift identity, and the memory direction is an ascent direction, so no unconditional Lyapunov function exists (and with momentum the energy provably rises on some steps). OPEN: asymptotic stability and convergence from generic data (= open matter 032)."),
]
for i,st,ns,note in E:
    src = setentry(src, i, st, ns, note)

rows = open('rows6.txt',encoding='utf-8').read()
a=src.index("  ⟨413, receipt,")
b=src.index("\n]\n",a)
# insert after the last entry of the list
src=src[:b]+rows.rstrip("\n")+src[b:]

old="Section order: §0–§9 (Sonnet), §12–§27 (Fable), §28 (Sonnet), §29–§32 (Fable), appended in sequence; then §10 ledger,"
if old in src:
    src=src.replace(old,"Section order: §0–§9 (Sonnet), §12–§27 (Fable), §28 (Sonnet), §29–§32 (Fable), §33–§35 (Sonnet),\n§36–§43 (Fable), appended in sequence; then §10 ledger,")
src=src.rstrip()
assert src.endswith("-/"); src=src[:-2].rstrip(); assert src.endswith("="*80)
src=src[:-80].rstrip()+"\n"+open('log4.txt',encoding='utf-8').read().replace("@STAMP@",stamp)+"="*80+"\n-/\n"
open(sys.argv[2],'w',encoding='utf-8').write(src); print("assembled", len(src))

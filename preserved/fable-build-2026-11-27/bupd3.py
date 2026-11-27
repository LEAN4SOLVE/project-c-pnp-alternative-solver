# Fable 2026-11-25: Answer Group A row updates for sections 79 and 80.
# Each entry: B number -> (status, [theorem names to ADD], note text to APPEND).
import re
ADD = {
 10: ("P", ["ClauseSystem.wEnergy","wMixed","force_at_origin_of_balanced","coupled_rise_bound"],
  "Fable 2026-11-25 (§79): both conjuncts are now named explicitly in the repository model - the weighted energy E_a is defined (ClauseSystem.wEnergy), the rise term from moving memory is bounded exactly (coupled_rise_bound) and the force at the origin vanishes on balanced systems for every memory weight."),
 28: ("R", ["clauseMixed","wMixed","wMixed_eq_weighted_sum","wMixed_eq_sum_over_occ","clauseMixed_eq_zero_of_not_mem","clauseMixed_closed_form_01","clauseMixed_closed_form_02","clauseMixed_closed_form_12","clauseMixed_closed_form_all_slots","doubleParity_all_pair_coefficients_vanish"],
  "Fable 2026-11-25 (§79): THE CLOSED FORM IS PROVED, exactly as the sheet writes it, for every slot pair of every clause, all N, all M, every weight vector and EVERY point - no critical-point hypothesis is needed (clauseMixed_closed_form_all_slots), with the sum restricted to the clauses containing the variable (wMixed_eq_sum_over_occ) because the others contribute zero. The sheet's final assertion H != 0 is REFUTED: §77 exhibits a satisfiable formula at energy exactly 1 where every pair coefficient vanishes."),
 33: ("P", ["force_at_origin_eq_signed_degree","origin_force_at_least_eighth","origin_escape_time_order_epsilon","trap_release_time_logarithmic"],
  "Fable 2026-11-25 (§79): completed. The force at the origin is alpha/8 times the signed degree (exact), it is at least 1/8 whenever the signed degree is at least 1 in absolute value and the memory weight is at least 1 (origin_force_at_least_eighth), and the linearised motion leaves the eps-ball by time 8*eps, i.e. in O(eps) = O(1) time (origin_escape_time_order_epsilon); the exponential-growth variant is the logarithmic release time of §75, in dual-base form with b and c named."),
 42: ("P", ["astraB_xor_energy","xorGadget_parity_barrier","xorGadget_zero_gradient_at_origin","astraB_xor_diagonal_escape","doubleParity_diagonal_escape"],
  "Fable 2026-11-25 (§80): the parity barrier is now stated and proved exactly. On the XOR gadget, at EVERY box point with some coordinate zero - the centroid included - the energy is exactly 1/2, moving any single coordinate changes nothing, and every pair coefficient vanishes (xorGadget_parity_barrier); the gadget is satisfiable, so no first- or second-order local rule can escape, and only a three-coordinate move does."),
 43: ("P", ["gf2_word_operation_count","packed_xor_one_word_op","packed_parity_three_word_ops","GF2System.addRow_sat_iff","GF2System.unit_row_pins_variable","gf2_word_count_dual_base_degree_three"],
  "Fable 2026-11-25 (§79 audit): proved in the word-operation model, which is now fully named: one native XOR of two 64-bit words is ONE operation (packed_xor_one_word_op), a packed row parity is THREE (packed_parity_three_word_ops), elimination preserves the solution set (addRow_sat_iff) and a collapsed row pins its variable, and the whole elimination costs at most N*N*ceil(N/64) <= N^3/64 + N^2 word operations for every N (gf2_word_operation_count). What is a modelling choice - and is stated as one - is charging one machine step per word operation."),
 45: ("P", ["flowCopies","flowCopies_energy","flowCopies_force","flowCopies_autonomous","flowCopies_parallel_escape","flowCopies_sat"],
  "Fable 2026-11-25 (§79), on GPT Astra's §66 disjoint-copy model: the k copies DO evolve in parallel and independently - the k-copy flow restricted to any block is exactly the single-copy flow at the same epoch (flowCopies_autonomous) - so if the single copy is below energy 1 at epoch T then the k-copy system is below k at the SAME T (flowCopies_parallel_escape), for every k > 0, every parameter triple and every start. No 2^k sequential factor appears."),
 63: ("R", ["degree_two_always_satisfiable","degree_two_decision_is_constant","astra_tovey_hall","Formula3.occurrences"],
  "Fable 2026-11-25 (§79): PROVED IN A STRONGER FORM than claimed. A distinct-variable 3-CNF in which every variable occurs in at most TWO clauses is not merely reducible to 2-SAT - it is ALWAYS SATISFIABLE (degree_two_always_satisfiable, from Tovey/Hall at degree 3), so the decision problem on that class is the constant predicate True (degree_two_decision_is_constant) and needs no reduction and no search. The remaining sentence of the claim - that width 3 with degree 3 simultaneously minimises the polynomial degree and the local stiffness across ALL NP-complete representations - is a comparison over representations, not a proposition about this model, and is not formalised."),
 71: ("P", ["ClauseSystem.occ","slot_sum_single","force_bound_of_degree_clamp","force_lipschitz_of_degree_clamp","stiffness_constants_degree_three_clamp","bset_euler_constants_N_sq"],
  "Fable 2026-11-25 (§79): BOTH constants are now proved, for all N and all M. Under the degree-3 split (each variable in at most 3 clauses) and the memory clamp a_m <= N^2: B_F <= (3/2)N^2 exactly as claimed (force_bound_of_degree_clamp at D = 3, A = N^2), and the force field is Lipschitz in the sup norm with the SAME constant (3/2)N^2 <= 3N^2, i.e. twice as good as the claimed L_Lip (force_lipschitz_of_degree_clamp); the arithmetic (1/2)(3N^2)(3N^2/2)h^2 = (9/4)N^4 h^2 was already proved. These are the degree-refined forms of claim031_force_lipschitz, which charges all M clauses instead of only those containing the variable."),
 81: ("R", ["bset_softmax_coordinate_descent","bset_softmax_coordinate_step_decrease","bset_softmax_tangent_two_sided","softPot","softSweep","sweepSlope","softSweep_decrease","softSweep_full_epoch_drop","softSweep_monotone","soft_no_uniform_curvature_bound"],
  "Fable 2026-11-25 (§80), on Sonnet's §78: PROVED IN THE PER-AXIS AND SWEEP FORMS, with the constant now explicit. The missing Lipschitz constant is log_e b per axis (Sonnet's second-difference bound), the one-coordinate step with that constant strictly decreases the potential, and a full Gauss-Seidel sweep decreases it by at least the sum of the squares of the slopes actually met, divided by 2 log_e b (softSweep_full_epoch_drop); the potential never rises along a sweep (softSweep_monotone). The claim's own vector form with a single Euclidean L_Lip is NOT available uniformly: GPT Astra's soft_no_uniform_curvature_bound shows that constant grows without bound. So the refined per-axis reading is the one that holds, and one sweep is exactly one epoch of §77's amortized keystone."),
 82: ("R", ["verletStep","verletStep_invariant","verletStep_cfl_bounded","verlet_claimed_curvature_below_proved","verlet_proved_threshold_below_claimed","astraB_verlet_modified_invariant","astraB_verlet_subcritical_weight","bset_softmax_coordinate_second_difference"],
  "Fable 2026-11-25 (§79): the CFL statement is proved, with the constant REFINED. For the lambda-scaled Stoermer-Verlet map the modified invariant p^2 + lambda(1 - h^2 lambda/4) q^2 is exact at every step (verletStep_invariant), and under the CFL condition h^2 lambda < 4 that invariant is positive definite, so the orbit is bounded for ALL times (verletStep_cfl_bounded). Instantiated at the curvature the project actually proves for the soft-max potential - log_e(M^8) = 8 log_e M from Sonnet's §78 - the safe threshold is 2/sqrt(8 log_e M), which is STRICTLY SMALLER than the sheet's 2/sqrt(3/4 + 2 log_e M) for every M >= 2 (verlet_proved_threshold_below_claimed). The claimed ORDER Theta(1/sqrt(log_e M)) is right; the claimed constant is not supported by any proved curvature bound."),
}
NOTE_ONLY = {
 6: "Fable 2026-11-25 (§80): the epoch drop now has a closed lower bound - one Gauss-Seidel sweep of the soft-max potential decreases it by at least the sum of the squares of the slopes met, over 2 log_e b (softSweep_full_epoch_drop) - so what is left of this row is a lower bound on those slopes (Sonnet's Q-PL).",
 7: "Fable 2026-11-25 (§79/§80): the Lipschitz dependency this row rested on is now CLOSED - the per-axis constant is log_e b (Sonnet's §78) and the sup-norm force bound is 3/2 (§75) - so only the claim's assertion about resolving Q35 and Q56 remains, and that is tracked by those questions' A/P scores, not by a Lean statement.",
 21: "Fable 2026-11-25 (§80): one sweep is one epoch and its drop is the sum of the squares of the slopes met over 2 log_e b; with §77's amortized keystone the row reduces to a lower bound on those slopes.",
 30: "Fable 2026-11-25 (§80): the amortized drop now has a closed form per epoch (softSweep_full_epoch_drop), so the open inequality is a lower bound on the met slopes - the coordinate form of the Polyak-Lojasiewicz question.",
 72: "Fable 2026-11-25 (§79/§80): the claimed B_F <= 1/2 is PROVED per axis (Sonnet's bset_softmax_axis_lipschitz) while the all-coordinate sup-norm constant is 3/2 (§75); the claimed L <= 3/4 + 2 log_e M is still not proved, and the proved per-axis curvature 8 log_e M exceeds it (verlet_claimed_curvature_below_proved), so the sheet's constant remains unsupported rather than refuted.",
}
SMAP = {"P":"proved","R":"provedRefined","PP":"partlyProved","OM":"openMatter","DE":"definitionEncoded","RC":"receipt"}
ENT = re.compile(r'⟨(\d+),\s*(\w+),\s*\[(.*?)\],\s*"((?:[^"\\]|\\.)*)"⟩', re.S)

def patch_lean(src, have):
    cur = {int(a): (b, c, d) for a, b, c, d in ENT.findall(src)}
    out = []
    for n in sorted(set(ADD) | set(NOTE_ONLY)):
        rid = 1000 + n
        tst, tnames, tnote = cur[rid]
        names = [x.strip().lstrip('`') for x in tnames.split(',') if x.strip()]
        if n in ADD:
            st, add, note = ADD[n]
            new_st = SMAP[st]
            dropped = []
            for x in add:
                if x in names: continue
                if x not in have: dropped.append(x); continue
                names.append(x)
        else:
            new_st, note, dropped = tst, NOTE_ONLY[n], []
        mnote = (tnote.rstrip() + " " + note).strip()
        ns = ", ".join("``" + x for x in names)
        a = src.index("  ⟨%d, " % rid); b = src.index("⟩", a)
        while src[b-1] == '\\': b = src.index("⟩", b+1)
        src = src[:a] + '  ⟨%d, %s, [%s],\n    "%s"' % (rid, new_st, ns, mnote) + src[b:]
        out.append((rid, tst, new_st, len(names), dropped))
    return src, out

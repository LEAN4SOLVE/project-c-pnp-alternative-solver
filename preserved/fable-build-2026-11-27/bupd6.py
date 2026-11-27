# Fable 2026-11-25: Answer Group B row updates for sections 84-87.
import re
ADD = {
 103: ("R", ["clauseMixed_at_centroid","clauseMixed_abs_le_quarter","clauseMixed_closed_form_01","bset_clause_slope_bound"],
  "Fable 2026-11-25 (§86): the two numbers are now exact, and the sheet's factor is wrong. At the centroid EVERY clause's mixed coefficient has absolute value exactly 1/8 (clauseMixed_at_centroid), and over the whole box it is at most 1/4 (clauseMixed_abs_le_quarter) - because the third literal defect is 1/2 at the centroid and at most 1 anywhere. So the gap between the centroid value and the worst case is a factor 2, not the factor 8 the sheet states, which compares 1/8 against 1 rather than against the worst-case bound 1/4."),
 112: ("P", ["GenClauseSystem","ClauseSystem.toGen","ClauseSystem.toGen_totalEnergy","GenClauseSystem.disjSum","GenClauseSystem.disjSum_totalEnergy","GenClauseSystem.disjSum_zero_energy_iff","GenClauseSystem.copies","GenClauseSystem.copies_totalEnergy","GenClauseSystem.substPivot","GenClauseSystem.substPivot_totalEnergy"],
  "Fable 2026-11-25 (§87), the ASI's Q89 assignment to Fable, carried out: the clause system now exists over ARBITRARY index types (GenClauseSystem V C) with the Fin N / Fin M system as a zero-cost special case (ClauseSystem.toGen, energies equal by rfl, so all existing theorems compile untouched). The three mathematical sub-claims are proved: the disjoint union lives on the SUM type and its energy splits exactly (disjSum_totalEnergy) with satisfiability the conjunction of the parts (disjSum_zero_energy_iff); k copies live on Fin k x V with the energy the sum over copies (copies_totalEnergy, Astra's flowCopies_energy without the index bookkeeping); and pivot substitution x_piv := sigma * x_j keeps the clause type and arity and its energy is the original energy at the extended point (substPivot_totalEnergy). The remaining content of the row - that the migration cost is low - is an engineering judgement, and the adapter is the evidence for it."),
 129: ("P", ["wMixed_ne_zero_of_unique_clause","clauseMixed_closed_form_01","wMixed_eq_sum_over_occ","ClauseSystem.occ","literalDefect_eq_zero_iff"],
  "Fable 2026-11-25 (§84): PROVED exactly as the sheet states it. If the only clause containing the variable is m0, then the mixed coefficient of that pair is a_m0 * q0 * q1 / 4 * (1 - q2 x)/2, which is NON-ZERO at every point of the OPEN box (wMixed_ne_zero_of_unique_clause, for all N, M and every non-zero weight). So the two-coordinate escape of §75 applies at every interior point of such a pair."),
 130: ("P", ["clauseTriple","clauseTriple_closed_form","clauseTriple_eq_zero_of_not_mem","wTriple","wTriple_eq_weighted_sum","wTriple_const_of_clause_support","wEnergy_triple_update_exact","wTriple'"],
  "Fable 2026-11-25 (§84/§86): the third-order object is now variable-indexed and its constancy is exact. The clause-level third difference on the clause's own three variables is the CONSTANT -q0 q1 q2 / 8 with no dependence on the point (clauseTriple_closed_form); a clause missing one of the three variables contributes zero (clauseTriple_eq_zero_of_not_mem); the weighted third difference is the weighted sum of these (wTriple_eq_weighted_sum); and the exact three-coordinate energy formula exhibits it as the coefficient of u v w (wEnergy_triple_update_exact). With Sonnet's §83 line version the claim is proved both along lines and coordinate-wise."),
 133: ("P", ["wEnergy_const_of_sparse_vanishing","sparse_coefficient_nonzero_of_positive_energy","sparse_descent_exists","one_sparse_descent","two_sparse_antipodal_descent","three_sparse_descent","wEnergy_pair_update_exact","wEnergy_triple_update_exact","const_of_update_invariant"],
  "Fable 2026-11-25 (§85/§86): THE SPARSE GUARANTEE IS NOW PROVED, not only the dense one. If at one point every first difference and every pair coefficient vanishes and the third difference vanishes identically, the weighted energy is CONSTANT (wEnergy_const_of_sparse_vanishing - by coordinate affineness alone, no Taylor series and no bound on N). Hence on a system with a zero-energy point, at every point of positive energy at least one 1-, 2- or 3-sparse coefficient is non-zero (sparse_coefficient_nonzero_of_positive_energy), and each case yields an explicit strictly descending move: one coordinate to a box endpoint, one of two ANTIPODAL two-coordinate moves with no critical-point hypothesis, or one of eight three-coordinate moves (sparse_descent_exists)."),
 134: ("P", ["wEnergy_const_of_sparse_vanishing","sparse_coefficient_nonzero_of_positive_energy","sparse_descent_exists","three_sparse_descent","wGrad_update_exact","wMixed'_update_exact"],
  "Fable 2026-11-25 (§85/§86): the headline is proved in the sparse form the ASI asked for. The mechanism is exactly the one the sheet names - the expansion terminates - but the Lean proof needs none of it: the first difference is affine in every other coordinate with slope the pair coefficient (wGrad_update_exact), the pair coefficient is affine in a third with slope the triple coefficient (wMixed'_update_exact), so vanishing of all three families forces the energy to be constant, which contradicts E(s) = 0 < E(x)."),
 135: ("P", ["wMixed_eq_zero_of_no_shared_clause","sharedPairs","sharedPairs_card_le","sharedTriples","sharedTriples_card_le","sparse_candidate_count","clauseMixed_eq_zero_of_not_mem"],
  "Fable 2026-11-25 (§84): both halves proved for all N and M. A pair of variables that share no clause has mixed coefficient identically zero (wMixed_eq_zero_of_no_shared_clause), and the unordered pairs that do share a clause number at most 3M - three per clause - while the triples number at most M (sharedPairs_card_le, sharedTriples_card_le), so the candidate count is at most N + 3M + M exactly as the sheet says."),
 136: ("P", ["wEnergy_diff_eq_sum_over_touched","touched_card_le","ClauseSystem.occ","ClauseSystem.mem_occ"],
  "Fable 2026-11-25 (§86): proved in the form that matters. Only the clauses containing a perturbed variable change, so the energy difference is the sum over those clauses alone (wEnergy_diff_eq_sum_over_touched), and under a degree bound D those clauses number at most |T| * D - at most NINE for a 1-, 2- or 3-sparse move at D = 3 (touched_card_le). So one candidate costs O(1) clause evaluations for every N and M; the per-tick total then follows from the candidate count of B-135."),
 139: ("R", ["sparse_pigeonhole_drop","sparse_descent_exists","sparse_candidate_count","layer43_thm26_pigeonhole_lower_bound_on_best_sparse_clause_perturbation"],
  "Fable 2026-11-25 (§86): restated so that it is about STEPS, and then proved. The sheet's pigeonhole splits one dense displacement s - x into pieces that are not separately realisable moves, as Sonnet noted. The correct statement is over the drops of the available sparse moves themselves: if K moves have drops summing to at most -E then one of them drops by at least E/K (sparse_pigeonhole_drop, explicit finite index). With §85/§86 the moves exist and are 1-, 2- or 3-sparse; what is still open - and is the Keystone - is that their drops SUM to at most -E, which the dense identity does not give."),
}
NOTE_ONLY = {
 97: "Fable 2026-11-25 (§85/§86): the stall case is now bounded. If the gradient and every pair coefficient vanish at a point of positive energy on a satisfiable system, some triple coefficient must be non-zero (sparse_coefficient_nonzero_of_positive_energy) and the corresponding three-coordinate move strictly descends (three_sparse_descent). So the pipeline cannot stall at a point where only the first two orders vanish; what is not proved is the sheet's identification of that case with pure XOR cores.",
 128: "Fable 2026-11-25 (§86): the pair-selection rule the row asks for is proved for the ENERGY (not yet for the soft-max potential): wherever the pair coefficient is non-zero, one of the two antipodal two-coordinate moves strictly decreases the energy, with no critical-point hypothesis (two_sparse_antipodal_descent), and the exact two-coordinate formula gives the drop (wEnergy_pair_update_exact).",
 131: "Fable 2026-11-25 (§85): strengthened to SPARSE hypotheses AT ONE POINT - vanishing of every first difference and every pair coefficient at x plus the identically vanishing third difference forces the energy to be constant (wEnergy_const_of_sparse_vanishing), which is the UNSAT certificate at positive energy without quantifying over directions.",
 132: "Fable 2026-11-25 (§86): the coordinate-wise counterpart of the line version is now exact - the three-coordinate formula has precisely the seven non-constant terms the sheet lists, with the triple term constant (wEnergy_triple_update_exact).",
}
SMAP = {"P":"proved","R":"provedRefined","PP":"partlyProved","OM":"openMatter","DE":"definitionEncoded","RC":"receipt"}
ENT = re.compile(r'⟨(\d+),\s*(\w+),\s*\[(.*?)\],\s*"((?:[^"\\]|\\.)*)"⟩', re.S)
RANK = {"provedRefined": 4, "refuted": 3, "proved": 3, "partlyProved": 2,
        "definitionEncoded": 1, "receipt": 1, "openMatter": 0}

def patch_lean(src, have):
    cur = {int(a): (b, c, d) for a, b, c, d in ENT.findall(src)}
    out = []
    for n in sorted(set(ADD) | set(NOTE_ONLY)):
        rid = 1200 + n
        tst, tnames, tnote = cur[rid]
        names = [x.strip().lstrip('`') for x in tnames.split(',') if x.strip()]
        dropped = []
        if n in ADD:
            st, add, note = ADD[n]
            mine = SMAP[st]
            new_st = mine if RANK[mine] > RANK[tst] else (tst if RANK[tst] > RANK[mine] else
                     ("provedRefined" if "provedRefined" in (mine, tst) else mine))
            for x in add:
                if x in names: continue
                if x not in have: dropped.append(x); continue
                names.append(x)
        else:
            new_st, note = tst, NOTE_ONLY[n]
        mnote = (tnote.rstrip() + " " + note).strip()
        ns = ", ".join("``" + x for x in names)
        a = src.index("  ⟨%d, " % rid); b = src.index("⟩", a)
        while src[b-1] == '\\': b = src.index("⟩", b+1)
        src = src[:a] + '  ⟨%d, %s, [%s],\n    "%s"' % (rid, new_st, ns, mnote) + src[b:]
        out.append((rid, tst, new_st, len(names), dropped))
    return src, out

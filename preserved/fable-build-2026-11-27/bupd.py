import re, sys
U = {
 6: ("PP", ["bset_decoder_zero_violations","totalEnergy_origin","flowState_origin_stuck","astra_pair_flip_negative_curvature","pair_flip_escapes_stuck_balanced_centroid","keystone_epochs_bounded_by_M_times_poly"],
  "The deterministic conditional-expectation decoder is proved. The first-order flow from x(0)=0 is stuck on balanced systems (proved). Fable 2026-11-25: the two-coordinate escape from a FIRST-ORDER-STUCK balanced centroid is now proved on a witness (energy 1/4 -> (1-eta^2)/4 for every eta != 0), and the keystone is reduced to a per-epoch drop (a drop of 1/P per epoch gives energy < 1 within M*ceil(P) epochs). That per-epoch drop is still open (not judged)."),
 12: ("P", ["eighth_tube_volume_lower_bound","clauseEnergy_le_on_solutionBasin","volume_solutionBasin","solutionBasin_subset_box","bset_orthant_not_in_eighth_tube"],
  "Fable 2026-11-25: the L-infinity decodable tube is now defined and its volume bounded. For every 0 < eps < 1/4 the eps-corner at a satisfying vertex has EVERY clause energy < 1/8 and Lebesgue volume exactly eps^N, so the tube has volume at least (1/4 - delta)^N for every delta > 0, INDEPENDENT of M. The sheet's stronger reading, that the whole orthant at a solution (volume 2^-N of the box) lies in the tube, is refuted (bset_orthant_not_in_eighth_tube)."),
 20: ("PP", ["headline_gap_one","headline_decoded_assignment_satisfies","L1_corner_threshold","eighth_tube_volume_lower_bound"],
  "Zero-energy points and points below 1/8 lie in the set {E < 1}. Fable 2026-11-25: the comparison is made precise - the L1 corner at a satisfying vertex requires eps < 2/M (L1_corner_threshold) while the L-infinity corner requires only eps < 1/4, so the two criteria differ by a factor LINEAR in the clause count, not by the constant 8. The claimed O(1/sqrt M) tube thickness is not what the corner argument gives and is not proved."),
 21: ("PP", ["totalEnergy_origin","flowState_origin_stuck","flow_origin_start_conjecture_false","keystone_origin_start_false","pair_flip_escapes_stuck_balanced_centroid","keystone_epochs_bounded_by_M_times_poly"],
  "At x(0)=0 the energy is M/8 and first-order flow is stuck on balanced systems (proved). Fable 2026-11-25: a single two-coordinate step escapes such a stuck centroid on a witness, and the keystone is reduced to a per-epoch drop. Whether the drop is an inverse polynomial on every satisfiable instance is not proved and not refuted."),
 30: ("PP", ["keystone_reduces_to_per_epoch_drop","keystone_epochs_bounded_by_M_times_poly","bset_decoder_zero_violations","totalEnergy_origin","open_matter_032_flow_polynomial_convergence"],
  "Fable 2026-11-25: Keystone PNP-1 is REDUCED to a local quantity. If one epoch lowers the energy by at least 1/P whenever the energy is still at least 1, then from the deterministic centroid (energy exactly M/8) the energy is below 1 within M*ceil(P) epochs, and the decoder then returns an exact solution. So Path PNP-1 is complete except for a single local inequality. OPEN: that per-epoch drop (= open_matter_032)."),
 34: ("R", ["pair_flip_escapes_stuck_balanced_centroid","symmetricF_energy","symmetricF_balanced","pair_flip_strict_decrease","astraB_xor_two_coordinate_plateau","astraB_xor_diagonal_escape","astra_pair_flip_negative_curvature"],
  "Fable 2026-11-25: the EXISTENTIAL reading is proved - on the balanced two-clause system the first-order flow never leaves the centroid for any parameters, yet one two-coordinate step lowers the energy from 1/4 to (1-eta^2)/4. The sheet's UNIVERSAL reading |H_ij(0)| >= 1/8 is REFUTED: the XOR gadget has energy 1/2 on the whole plateau through the centroid, so its mixed coefficient vanishes there and no two-coordinate step escapes it; only a three-coordinate step does (astraB_xor_diagonal_escape)."),
 39: ("PP", ["pair_flip_escapes_stuck_balanced_centroid","pair_flip_strict_decrease","astraB_xor_two_coordinate_plateau","force_at_origin_eq_signed_degree"],
  "Fable 2026-11-25: deterministic symmetry breaking from the centroid is proved on a balanced witness, and in general, wherever the mixed coefficient is nonzero ONE of the two antipodal two-coordinate steps lowers the energy by at least |H| s^2 - with no critical-point hypothesis (pair_flip_strict_decrease). OPEN: that some pair has nonzero mixed coefficient on every satisfiable instance; false for an isolated XOR block."),
 46: ("P", ["claim017_exponential_memory_exceeds_any_level","trap_release_time_logarithmic","trap_competing_weight_bound","claim017_memory_dominance_forces_flip","memExp"],
  "Fable 2026-11-25: both missing pieces are proved. The competing weight at a trapped vertex is at most 3*M*A (so 3*M*N^2 under the sheet's clamp, trap_competing_weight_bound), and the release time is explicit and LOGARITHMIC in that ceiling: B < a0*exp(kappa*T) at T = (L_{b,c}(B/a0) + 1)/kappa, with both the variable base b and the constant base c named."),
 47: ("P", ["layer43_thm5_closed_form_softmax_instantaneous_dominant_weight_at_t_zero","softMax_dominant_weight_quantitative","astra_softmax_weights_sum_one"],
  "A violated clause's soft-max weight exceeds 1/2 at once (layer43_thm5). Fable 2026-11-25: the sheet's quantitative form is proved too - a* = b/(b + M - 1) >= 1 - M^(-7) at b = M^8, for every real M >= 2."),
 48: ("PP", ["softMax_potential_lipschitz_on_box","softMax_lipschitz","softMax_shift_mono","claim031_clause_energy_lipschitz","claim031_force_lipschitz_three_M_N_sq"],
  "Fable 2026-11-25: a force bound for the soft-max potential is now proved - it is 1-Lipschitz in the clause energies (softMax_lipschitz; every base b > 1, no calculus and no Hessian), hence 3/2-Lipschitz in the sup norm on the box. The sheet's constants are NOT what the proof gives: the proved sup-norm constant is 3/2, three times the claimed B_F <= 1/2, and the Hessian bounds (kappa <= 3N^2, and 3/4 + 2 log_e M) remain open."),
 72: ("PP", ["bset_euler_constants_softmax","softMax_potential_lipschitz_on_box"],
  "The arithmetic (1/2) L (1/2) h^2 = (1/4) L h^2 is proved. Fable 2026-11-25: the force bound is now proved to be at most 3/2 in the sup norm (not the claimed 1/2); the Lipschitz constant L of the gradient is still open."),
 83: ("P", ["saps_update_is_euler_step_of_memBounded","saps_decay_increment_ratio","memBounded"],
  "Fable 2026-11-25: the correspondence is an exact identity at every step size, not only in the limit. One explicit Euler step of the bounded memory law IS the DLM/SAPS clause-weighting update a -> rho*a + w*(C + delta) with decay rho = 1 - h*gamma*delta and increment w = h*gamma, and w/(1 - rho) = 1/delta is the SAPS smoothing ratio."),
 84: ("R", ["bset_orthant_not_in_eighth_tube","bset_clause_zero_on_face","eighth_tube_volume_lower_bound","volume_solutionBasin"],
  "The zero set lies in the 1/8 tube and the face is neutral. The refinement: the open orthant of a satisfying vertex is NOT contained in the tube (clause (x0 or x1 or x2), satisfier (1,-1,-1), orthant point (1/2,-1/2,-1/2) has energy 9/64 > 1/8). Fable 2026-11-25: the Lebesgue volume statement is now formalised - the tube contains the eps-corner at any satisfying vertex, of volume exactly eps^N, for every eps < 1/4."),
}
SMAP={"P":"proved","R":"provedRefined","PP":"partlyProved","OM":"openMatter","DE":"definitionEncoded","RC":"receipt"}

def patch_lean(src):
    for n,(st,names,note) in U.items():
        key="  ⟨%d, "%(1000+n)
        a=src.index(key); b=src.index("⟩",a)
        while src[b-1]=='\\': b=src.index("⟩",b+1)
        ns=", ".join("``"+x for x in names)
        src=src[:a]+"  ⟨%d, %s, [%s],\n    \"%s\"" % (1000+n, SMAP[st], ns, note)+src[b:]
    return src

def patch_table(path):
    s=open(path,encoding='utf-8').read()
    for n,(st,names,note) in U.items():
        pat=re.compile(r"^%d:\(.*?\),\n"%n, re.M|re.S)
        ns=",".join('"%s"'%x for x in names)
        rep='%d:(%s,[%s],"%s"),\n'%(n,st,ns,note.replace('"',"'"))
        s2=pat.sub(lambda _: rep, s, count=1)
        assert s2!=s, n
        s=s2
    open(path,'w',encoding='utf-8').write(s)

if __name__=="__main__":
    patch_table('/home/claude/001/tools/bset_table.py')
    print("table patched", len(U))

import re
U = {
 6: ("PP", ["bset_decoder_zero_violations","totalEnergy_origin","flowState_origin_stuck","astra_pair_flip_negative_curvature","pair_flip_escapes_stuck_balanced_centroid","keystone_epochs_bounded_by_M_times_poly","keystone_from_average_drop","keystone_epochs_le_M_at_drop_one_eighth"],
  "The deterministic conditional-expectation decoder is proved. The first-order flow from x(0)=0 is stuck on balanced systems (proved). Fable 2026-11-25: the two-coordinate escape from a FIRST-ORDER-STUCK balanced centroid is proved on a witness (energy 1/4 -> (1-eta^2)/4 for every eta != 0); the keystone is reduced to a per-epoch drop, and then to the strictly weaker AMORTIZED drop - an AVERAGE drop of d>0 suffices, and an average drop of 1/8 puts the energy below 1 within exactly M epochs (keystone_epochs_le_M_at_drop_one_eighth). That average drop is still open (not judged); the Rust census rust/sandbox_fable3.rs measures it flat in N at density 3.0."),
 21: ("PP", ["totalEnergy_origin","flowState_origin_stuck","flow_origin_start_conjecture_false","keystone_origin_start_false","pair_flip_escapes_stuck_balanced_centroid","keystone_epochs_bounded_by_M_times_poly","keystone_hypothesis_fails_for_plain_flow_on_satisfiable","pair_escape_not_universal_on_satisfiable"],
  "At x(0)=0 the energy is M/8 and first-order flow is stuck on balanced systems (proved). Fable 2026-11-25: a single two-coordinate step escapes such a stuck centroid on a witness, and the keystone is reduced to an amortized drop. Sharpened: on the SATISFIABLE double-parity formula the plain bounded-memory flow from the centroid keeps energy exactly 1 for every gamma, delta, h and every epoch count, and there every pair coefficient vanishes - so the centroid start needs a k >= 3 escape, not merely satisfiability. Whether the amortized drop is an inverse polynomial on every satisfiable instance is not proved and not refuted."),
 30: ("PP", ["keystone_reduces_to_per_epoch_drop","keystone_epochs_bounded_by_M_times_poly","keystone_from_average_drop","keystone_epochs_from_average_drop","keystone_epochs_le_M_at_drop_one_eighth","average_drop_of_per_epoch_drop","keystone_hypothesis_requires_satisfiability","bset_decoder_zero_violations","totalEnergy_origin","open_matter_032_flow_polynomial_convergence"],
  "Fable 2026-11-25: Keystone PNP-1 is REDUCED to a local quantity and then WEAKENED to an amortized one. A drop of 1/P per epoch while the energy is at least 1 gives energy < 1 within M*ceil(P) epochs from the centroid (energy exactly M/8), and the decoder then returns an exact solution; the per-epoch hypothesis is subsumed by the AVERAGE drop (average_drop_of_per_epoch_drop), which brings the energy below 1 within ceil(M/(8d)) epochs - exactly M epochs at d = 1/8. Also proved: the hypothesis REQUIRES satisfiability, since the eight-clause cube has energy identically 1 on all of R^3 and admits no drop anywhere (keystone_hypothesis_requires_satisfiability). OPEN: the amortized drop on satisfiable instances (= open_matter_032)."),
 34: ("R", ["pair_flip_escapes_stuck_balanced_centroid","symmetricF_energy","symmetricF_balanced","pair_flip_strict_decrease","astraB_xor_two_coordinate_plateau","astraB_xor_diagonal_escape","astra_pair_flip_negative_curvature","doubleParity_all_pair_coefficients_vanish","doubleParity_diagonal_escape"],
  "Fable 2026-11-25: the EXISTENTIAL reading is proved - on the balanced two-clause system the first-order flow never leaves the centroid for any parameters, yet one two-coordinate step lowers the energy from 1/4 to (1-eta^2)/4. The sheet's UNIVERSAL reading |H_ij(0)| >= 1/8 is REFUTED twice: the XOR gadget has energy 1/2 on the whole plateau through the centroid, and the SATISFIABLE double-parity formula has energy exactly 1 at the centroid with EVERY pair coefficient zero (doubleParity_all_pair_coefficients_vanish), where only the three-coordinate diagonal step escapes (energy 1 - t^3, doubleParity_diagonal_escape)."),
 39: ("R", ["pair_flip_escapes_stuck_balanced_centroid","pair_flip_strict_decrease","astraB_xor_two_coordinate_plateau","force_at_origin_eq_signed_degree","pair_escape_not_universal_on_satisfiable","doubleParity_all_pair_coefficients_vanish","doubleParity_diagonal_escape"],
  "Fable 2026-11-25: deterministic symmetry breaking from the centroid is proved on a balanced witness, and in general, wherever the mixed coefficient is nonzero ONE of the two antipodal two-coordinate steps lowers the energy by at least |H| s^2, with no critical-point hypothesis (pair_flip_strict_decrease). The remaining universal reading - that on every satisfiable instance SOME pair has a nonzero mixed coefficient - is now REFUTED: the satisfiable double-parity formula has energy exactly 1 at the centroid and every pair coefficient zero there, while the three-coordinate diagonal step escapes in one move. So the escape arity is exactly 3 on that instance and k = 2 cannot be the general rule."),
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
        s2=pat.sub(lambda _: rep, s, count=1); assert s2!=s, n; s=s2
    open(path,'w',encoding='utf-8').write(s)
if __name__=="__main__":
    patch_table('/home/claude/001/tools/bset_table.py'); print("table patched", len(U))

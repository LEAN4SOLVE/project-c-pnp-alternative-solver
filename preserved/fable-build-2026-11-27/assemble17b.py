#!/usr/bin/env python3
"""Fable 2026-11-27T06:10:00Z. Ledger rows for every Sheet 004 claim, coverage theorem, change log."""
import re
LEAN = "/home/claude/001/lean/ProjectC.lean"
STAMP = "2026-11-27T06:10:00Z"
F = "Fable %s (§110, Sheet 004 " % STAMP

ROWS = [
 (122, "partlyProved", ["s110_claim122_crt_primorial_lift", "s110_claim104_primorial_lt_two_pow_64"],
  "CLAIM 122). PROVED: the CRT lift is complete for the primorial modulus - if the quartic Diophantine "
  "residue vanishes at all 15 small primes then it vanishes modulo their product, and that product fits one "
  "u64. The O(1) bitwise cost of the single-word test is an engineering statement, not formalised here."),
 (131, "proved", ["dbScale", "dbKappa", "dbLam", "s110_claim131_relative_gauge", "s110_dbScale_eq",
  "s110_dbKappa_eq", "s110_dbLam_eq"],
  "CLAIM 131). The 2D gauge manifold is encoded and its defining consistency proved: the relative logarithm "
  "at probe base b is the anchor-base logarithm divided by the scale factor S(b,c) = log_c b. Project "
  "convention held throughout: no logarithm appears without its base named, the corrective factor the sheet "
  "writes ln c is carried as kappa(c) = (log_c e) inverse."),
 (132, "provedRefined", ["s110_claim132_radix_flow", "s110_claim132_radix_scaled"],
  "CLAIM 132). STRENGTHENED to a theorem about Mathlib's deriv, where the sheet posits the sensitivity as a "
  "definition: d/db log_b X = - log_b X * log_b e / b, hence b d/db log_b X = - log_b X * log_b e."),
 (133, "proved", ["dbOplus", "s110_claim133_oplus_identity"],
  "CLAIM 133). The variable-base log-sum-exp semiring: X oplus_b Y = max(X,Y) + log_b(1 + b^{-|X-Y|}), "
  "exactly, for every b > 1 and all real X, Y."),
 (134, "refuted", ["s110_claim134_tropical_objective_decides", "s110_claim134_tropical_objective_not_convex",
  "s110_claim147_softmax_sandwich"],
  "CLAIM 134). The homotopy exists (the sandwich is proved), but its P-time conclusion is REFUTED with a Lean "
  "witness. First, the b -> infinity endpoint is NOT a convex programme: the tropical objective fails "
  "convexity already for ONE clause, at an explicit pair of box points whose midpoint energy is 1/4 while both "
  "endpoints are 0. Second, the endpoint still decides 3-SAT exactly: a formula is satisfiable iff the maximum "
  "clause energy dips below 1/8 in the box. So tropical LP in P at b = infinity is EQUIVALENT to P = NP."),
 (135, "proved", ["s110_claim135_prime_channel_capacity", "s110_claim135_prime_channel_capacity_pos"],
  "CLAIM 135). Sweeping the probe base across primes: the sum of inverse scale factors equals kappa(c) times "
  "the sum of log_{p_r} e, and it is strictly positive whenever one channel is."),
 (136, "partlyProved", ["s110_claim136_bounded_quadratic_finite_search"],
  "CLAIM 136). MRDP undecidability of Hilbert's 10th is a cited classical result and is NOT formalised here. "
  "What the sheet actually relies on IS proved: the BOUNDED quadratic Diophantine problem is a finite search, "
  "with both unknowns confined to range (gamma + 1)."),
 (137, "partlyProved", ["s110_claim137_manders_adleman_iff"],
  "CLAIM 137). The Manders-Adleman SHAPE is proved as an exact EQUIVALENCE, strengthening the sheet's "
  "one-directional thm7: a solution in y exists iff alpha x^2 <= gamma and beta divides gamma - alpha x^2. "
  "Their NP-completeness theorem itself is a cited 1978 result, not formalised here."),
 (138, "provedRefined", ["dPhi", "s110_claim138_sat_iff_dPhi_zero", "s110_claim153_dPhi_eq_zero_iff"],
  "CLAIM 138). STRENGTHENED from the sheet's one-variable one-clause lock to the FULL isomorphism at every N "
  "and M: a 3-CNF is satisfiable iff its single quartic Diophantine polynomial D_Phi has a real zero, and "
  "every zero automatically lies in the Boolean vertex set."),
 (139, "partlyProved", ["s110_claim154_height_coercive", "s110_claim154_zero_forces_unit_height"],
  "CLAIM 139). The transfer of arithmetic geometry to P vs NP is a programme, not a theorem, and is carried as "
  "such. Its formalisable kernel IS proved: the integrality block coercively bounds D_Phi from below, so every "
  "zero has naive height zero."),
 (140, "refuted", ["s110_claim140_radix_data_conservation", "s110_claim140_displayed_defect",
  "s110_claim140_displayed_iff", "s110_claim140_displayed_false"],
  "CLAIM 140). The DISPLAYED boxed PDE is REFUTED with a Lean witness: it carries one factor S(b,c) too many. "
  "Its left-hand side equals log_b X * log_b e * (1 - S(b,c)), which vanishes only on the diagonal b = c or at "
  "the unit datum X = 1; the gauge (b,c) = (4,2) at X = 4 is an explicit counterexample. The CORRECTED law - "
  "which is what the sheet's own pnp_dualbase_dioph_thm2 states - is proved for genuine derivatives: "
  "b dLambda/db + Lambda * (X dLambda/dX) = 0 identically."),
 (141, "provedRefined", ["s110_claim141_data_flow", "s110_claim141_data_scaled"],
  "CLAIM 141). STRENGTHENED to a theorem about deriv: X dLambda/dX = log_b e = 1 / (kappa(c) S(b,c))."),
 (142, "proved", ["s110_claim142_radix_power_scaling", "s110_claim142_degree_invariant_under_radix"],
  "CLAIM 142). A radix upgrade b -> b^alpha scales the scale factor linearly and compresses representation "
  "depth by 1/alpha, and the complexity degree is invariant under every such upgrade."),
 (143, "provedRefined", ["dbOplusGen", "s110_claim143_oplus_collapse"],
  "CLAIM 143). COLLAPSE THEOREM, stronger than the claim: the two-parameter deformed addition oplus_{b,c} is "
  "independent of the anchor base c - it is exactly the base-b log-sum-exp of CLAIM 133. Together with the "
  "row-2 gauge independence this pins the real dimension of the sheet's manifold at one."),
 (144, "proved", ["s110_claim144_sandwich"],
  "CLAIM 144). The exact sandwich max(X,Y) <= X oplus_b Y <= max(X,Y) + log_b 2, for every b > 1."),
 (145, "proved", ["s110_claim145_binary_carry"],
  "CLAIM 145). At the binary probe base the carry defect is exactly one bit: X oplus_2 X = X + 1."),
 (146, "provedRefined", ["s110_claim146_carry_defect_tendsto_zero", "s110_claim146_defect_below_eighth"],
  "CLAIM 146). Proved in the INFINITE form the project prefers: the carry defect log_b 2 tends to 0 as the "
  "probe base runs to infinity, for ALL bases rather than a finite range; and quantitatively, at b > 2^{8M} "
  "the total defect over an M-clause sum is strictly inside the 1/8 sign-bit rounding basin."),
 (147, "proved", ["s110_claim147_softmax_sandwich", "s110_claim146_defect_below_eighth"],
  "CLAIM 147). The M-term tropical sandwich in concrete form: the soft-max is squeezed between the true "
  "maximum and the maximum plus log_b M, so driving the probe base past M^8 makes it a C-infinity "
  "approximation of the maximum to within 1/8."),
 (148, "proved", ["dbSoftMax", "s110_claim147_softmax_sandwich", "s110_claim149_softmax_gradient"],
  "CLAIM 148). The Variable-Base Soft-Max potential is defined as a FUNCTIONAL OF THE CLAUSE-ENERGY VECTOR - "
  "the shape §109 forbids from certifying descent - and its defining properties are theorems, not posits."),
 (149, "provedRefined", ["s110_claim149_softmax_gradient"],
  "CLAIM 149). STRENGTHENED to a real chain-rule theorem: for differentiable clause energies the derivative "
  "of the closed-form soft-max is exactly the Gibbs-weighted average of the clause derivatives. No auxiliary "
  "memory variable appears anywhere in the statement or the proof."),
 (150, "proved", ["dbGibbs", "s110_claim150_gibbs_sum_one", "s110_claim158_gibbs_nonneg"],
  "CLAIM 150). The probe base itself generates a genuine probability vector: the Gibbs weights are "
  "non-negative and sum to 1 identically at every point, with no auxiliary memory ODE."),
 (151, "proved", ["s110_claim151_gibbs_max_ge", "s110_claim151_gibbs_gap_decay"],
  "CLAIM 151). Concentration proved in both directions: a most-violated clause always carries at least 1/M of "
  "the weight, and a clause lagging the maximum by a gap gamma is suppressed by exactly the factor b^{-gamma}."),
 (152, "proved", ["dPhi", "s110_claim153_dPhi_nonneg"],
  "CLAIM 152). The single non-negative quartic Diophantine polynomial of a 3-CNF is defined for all N and M "
  "and proved non-negative everywhere as a sum of squares."),
 (153, "provedRefined", ["s110_claim153_dPhi_eq_zero_iff"],
  "CLAIM 153). STRENGTHENED to all N and M: D_Phi(x) = 0 iff x is a Boolean vertex AND every clause energy "
  "vanishes - the integrality lock and the satisfaction lock, simultaneously and exactly."),
 (154, "proved", ["s110_claim154_height_coercive", "s110_claim154_zero_forces_unit_height"],
  "CLAIM 154). Archimedean coercivity: the integrality block alone bounds D_Phi from below, so the zero set "
  "lies in the height-zero submanifold |x_i| = 1."),
 (155, "partlyProved", ["s110_claim137_manders_adleman_iff", "s110_claim136_bounded_quadratic_finite_search"],
  "CLAIM 155). The two-variable bounded shape and its short-interval search are proved exactly; the "
  "polynomial-time reduction FROM 3-SAT to that shape is the cited 1978 Manders-Adleman theorem and is not "
  "formalised here."),
 (156, "proved", ["s110_claim156_energy_not_a_truth_table_functional"],
  "CLAIM 156). The Baker-Gill-Solovay escape made precise and PROVED: the clause energy is not a functional of "
  "the Boolean function the formula computes. Two explicit formulas with identical satisfying sets carry "
  "different energies, so the potential reads syntax that a truth-table oracle hides."),
 (157, "provedRefined", ["wideEnergy", "wideProbe", "s110_claim157_wide_center", "s110_claim157_wide_swing",
  "s110_claim157_width_three_beats_width_N"],
  "CLAIM 157). STRENGTHENED to an exact all-N identity rather than an estimate: the width-N Grover clause has "
  "centre energy exactly 2^{-N} and one-coordinate swing exactly 2^{-(N-1)}, so its gradient is exactly "
  "2^{-N}, against the constant 1/8 of width 3."),
 (158, "proved", ["s110_claim158_convex_combination_bound", "s110_claim158_gibbs_nonneg",
  "s110_claim150_gibbs_sum_one"],
  "CLAIM 158). The O(1) gradient bound: a Gibbs-weighted average of per-clause gradients of size at most 1/2 "
  "is itself of size at most 1/2, independently of M, N and the probe base."),
 (159, "partlyProved", ["wVar", "wCov", "s110_claim159_cov_abs_le", "s110_claim159_cov_le_quarter",
  "s110_claim159_entrywise_hessian_bound", "s110_claim159_entrywise_bound_does_not_bound_operator_norm"],
  "CLAIM 159). The ENTRYWISE bound is PROVED from a weighted-covariance inequality: |Cov_a(u,v)| is at most "
  "(Var_a u + Var_a v)/2, hence at most 1/4 when the clause gradients are bounded by 1/2, giving "
  "3/4 + kappa(c) S(b,c)/4 and so O(log_c M) stiffness in the entries. The OPERATOR-NORM reading does NOT "
  "follow, and the gap is proved rather than asserted: the all-1/4 matrix has Rayleigh quotient exactly N/4 at "
  "the all-ones vector for every N, so that reading costs an extra factor N."),
 (160, "proved", ["s110_claim160_xor3_cnf_equiv"],
  "CLAIM 160). The collapse of 4 nonlinear 3-CNF clauses to 1 linear GF(2) row is proved as an EQUIVALENCE: "
  "the 3-XOR parity constraint holds iff all four clauses hold. The 2^Omega(N) Resolution lower bound for "
  "Tseitin formulas is a cited result."),
 (161, "proved", ["s110_claim161_zhegalkin_lift"],
  "CLAIM 161). The characteristic-0 Zhegalkin lift is proved faithful: on {0,1} inputs the cubic "
  "1 - prod (1 - y_k) is exactly the Boolean OR, realised as a maximum. The plethysm obstruction of Path C-4 "
  "remains an open matter and is not claimed here."),
 (162, "partlyProved", ["s110_claim162_bounded_epochs_poly", "keystone_epochs_le_M_at_drop_one_eighth"],
  "CLAIM 162). The arithmetic half of the Williams hypothesis is proved: a uniformly polynomial epoch count "
  "composes to a polynomial total cost. The Algorithmic Method itself is cited. Note the standing tension "
  "recorded in rows 1601-1603 and 1811-1816: for every method that factors through the clause energies the "
  "required per-step drop is refuted, so the bounded-c_eff hypothesis is not available to such a method."),
 (163, "proved", ["s110_claim163_xor3_gf2_row", "s110_claim160_xor3_cnf_equiv"],
  "CLAIM 163). The same constraint as a single GF(2) row is proved equivalent to the Boolean parity - this is "
  "the row Construct 2 eliminates on and that a real-valued SoS relaxation cannot see. The O(N^3/64) word-"
  "parallel cost and the SoS lower bounds are cited."),
 (164, "proved", ["s110_claim164_wiring_linear"],
  "CLAIM 164). The blueprint is a one-to-one copy of the clause list, so its wiring cost 3M is at most 15N "
  "whenever the clause density is bounded by 5."),
 (1816, "proved", ["s110_capstone_softmax_blind_at_cap_trap", "s110_capstone_gibbs_weights_blind_at_cap_trap",
  "s110_capstone_tropical_blind_at_cap_trap", "s110_capstone_no_dual_base_softmax_certificate"],
  "CAPSTONE). MATTER: does the Layer-39 zero-memory reformulation escape the §106-§109 trap? NO, and this is "
  "now a theorem rather than an expectation. The soft-max potential V_{b,c}, each of its Gibbs weights, and "
  "the b -> infinity tropical maximum are all functionals of the clause-energy vector, so §109 applies "
  "verbatim: at every point of the Hamming ball of radius three around the capTrap all-false vertex each of "
  "them is EXACTLY unchanged, or the unweighted energy has strictly risen - for every probe base b and every "
  "anchor base c, the sheet's b = M^8 and the whole b -> infinity limit included. Replacing the M auxiliary "
  "memory ODEs by a closed form is correct and buys nothing at the trap."),
 (1817, "proved", ["s110_eureka_softmax_decides_3sat", "s110_claim147_softmax_sandwich",
  "s110_claim105_sup_criterion_decides"],
  "EUREKA XXXIV). What Sheet 004 actually achieves, stated exactly: for every probe base whose M-term carry "
  "defect is below 1/8, a 3-CNF is satisfiable IF AND ONLY IF the closed-form dual-base soft-max dips below "
  "1/8 somewhere in the box. A correct, smooth, memory-free, differentiable reformulation of 3-SAT - and by "
  "row 1816 exactly as hard, with no descent certificate available to any functional of the energies."),
]

def wrap(names):
    out, line = [], "    "
    for i, nm in enumerate(names):
        tok = "``" + nm + ("," if i < len(names) - 1 else "")
        if len(line) + len(tok) + 1 > 118:
            out.append(line.rstrip()); line = "    "
        line += tok + " "
    out.append(line.rstrip()); return "\n".join(out)

def wrapnote(note):
    words, out, line = note.split(), [], "    "
    for w in words:
        if len(line) + len(w) + 1 > 118:
            out.append(line.rstrip()); line = "    "
        line += w + " "
    out.append(line.rstrip()); return "\n".join(out)

chunks = []
for idx, st, names, note in ROWS:
    chunks.append("  ⟨%d, %s, [\n%s],\n%s⟩" % (idx, st, wrap(names), wrapnote('"' + F + note + '"')))
NEWROWS = ",\n".join(chunks) + ",\n]"

src = open(LEAN, encoding="utf-8").read()
j = src.rfind('"⟩,\n]')
assert j >= 0
src = src[:j+4] + "\n" + NEWROWS + src[j+5:]

COV = '''
/-- [Fable] Every Sheet 004 (Layer 39) claim 131..164 has an entry, as do the repeats and the capstone. -/
theorem claimLedger_covers_sheet004 :
    (∀ i ∈ List.range' 131 34, i ∈ claimLedger.map LedgerEntry.id) ∧
    (∀ i ∈ [2, 38, 46, 104, 105, 122, 1816, 1817], i ∈ claimLedger.map LedgerEntry.id) := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
'''
anchor = "/-- [Sonnet] Every ASI B-claim B-001..B-087 (ids 1001..1087) has an entry. -/"
assert src.count(anchor) == 1
src = src.replace(anchor, COV.strip() + "\n\n" + anchor)

LOGMARK = "=" * 80 + "\n-/"
i = src.rfind(LOGMARK); assert i > 0
entry = """%s  Fable  Section 110: Sheet 004 (Layer 39) resolved claim by claim and then carried farther.
    Eighty-five new declarations, no sorry.  PROVED: the gauge laws (131, 002, 038, 142), with the universal
    operator L_{b,c} shown INDEPENDENT of both bases so the sheet's 2D manifold has a one-dimensional orbit
    space; the radix flow and conservation PDE (132, 140, 141) as theorems about Mathlib's deriv rather than
    posited definitions; the log-sum-exp semiring (133, 143, 144, 145, 146) with the carry defect proved to
    vanish as b -> infinity for ALL bases; the quartic Diophantine isomorphism at every N and M (138, 152, 153,
    154) where the sheet does one variable and one clause; Manders-Adleman as an exact equivalence (137, 155);
    the soft-max sandwich, Gibbs normalisation and a real chain-rule gradient law (147-151, 158); the width-3
    against width-N separation as an exact all-N swing 2^{-(N-1)} (157); parity, the Zhegalkin lift, the
    blueprint and the primorial register (160-164, 104, 122).  REFUTED with Lean witnesses, never flags: CLAIM
    140 as displayed (the boxed PDE carries one factor S(b,c) too many; the sheet's own thm2 has the correct
    form, proved here), and CLAIM 134 as a P-time conclusion (the b -> infinity endpoint is not convex even for
    ONE clause, and still decides 3-SAT exactly, so tropical LP in P there is EQUIVALENT to P = NP).  PARTLY
    PROVED with the gap itself proved: CLAIM 159, where the entrywise Hessian bound follows from a weighted-
    covariance inequality but the operator-norm reading costs a factor N, witnessed by the all-1/4 matrix whose
    Rayleigh quotient is exactly N/4 for every N.  CAPSTONE (row 1816): V_{b,c}, its Gibbs weights and the
    tropical maximum are all functionals of the clause-energy vector, so §109 applies verbatim - each is exactly
    unchanged at every three-flip move from the capTrap vertex or the unweighted energy rises, at every probe
    base b and anchor base c.  EUREKA XXXIV (row 1817): the closed-form dual-base soft-max decides 3-SAT exactly
    at every base whose M-term carry defect is below 1/8 - a correct, smooth, memory-free reformulation, and
    exactly as hard.  Rows 2, 38, 46, 104, 105 patched; rows 122, 131-164, 1816, 1817 added; coverage theorem
    claimLedger_covers_sheet004 added.  Sheet 004 itself saved verbatim to preserved/ASI_NP_Sheet_004.md.
    [Fable]
""" % STAMP
src = src[:i] + entry + src[i:]
open(LEAN, "w", encoding="utf-8").write(src)
print("rows added:", len(ROWS), "lines:", src.count("\n") + 1)

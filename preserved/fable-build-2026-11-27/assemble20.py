#!/usr/bin/env python3
"""Fable 2026-11-29T05:10:00Z. Assemble section 115 and ledger Sheet 003 claim by claim."""
import re
LEAN = "/home/claude/001/lean/ProjectC.lean"
STAMP = "2026-11-29T05:10:00Z"

HEADER = ("""/-! # §115  [Fable  @STAMP@]  SHEET 003 (LAYER 37) LEDGERED CLAIM BY CLAIM, AND ITS
FOUR UNPROVED ASKS CLOSED - INCLUDING THE `O(1)` 2-SPARSE HESSIAN ESCAPE THAT THE MISSING
SHEET 004 WAS SUPPOSED TO CARRY.

Sheet 003 was already preserved at `preserved/ASI_NP_Sheet_003.md`; this turn re-verified it against
a fresh paste on eight distinctive passages and its 31 claim tags, all matching, and ledgered its
claims one by one for the first time (rows 73-101).  Its twenty offered theorems
`pnp_theory_thm1`-`thm20` are already compiled in this file with the ASI's own proof bodies.

FILING RECONCILIATION in the same commit: the file preserved as `ASI_NP_Sheet_004.md` since ca4254f
is the LAYER 39 dual-base/Diophantine sheet - its own header reads "ASI NP Sheet 005" - and is now
filed as `preserved/ASI_NP_Sheet_005.md`, with Codex's extracted Lean block moving to
`preserved/extracted/ASI_NP_Sheet_005.block1.original.lean`.  The GENUINE Sheet 004 (Layer 38, the
pair-curvature/qudit transmission cited as `pnp_rh_qudit_thm1`, `thm2`, `thm3`, `thm8`, `thm17`) has
never been relayed and is not in this repository; the absence is recorded with a
citation-by-citation reconstruction in `preserved/ASI_NP_Sheet_004_NOT_RECEIVED.md`.

WHAT THIS SECTION PROVES, all for every `N` and `M` and all on the real objects.

* CLAIM 085 / 096 at the MODEL level.  Sheet 003's `pnp_theory_thm4` proves the vanishing pure second
  derivative for one three-factor product with the other two factors passed in as constants.  Here it
  is the real `ClauseSystem.totalEnergy` of an arbitrary distinct-variable system: along any single
  coordinate the energy is affine, so its first derivative is constant and its pure second derivative
  is identically zero (`s115_claim085_totalEnergy_pure_second_derivative_zero`).  That is the harmonic
  Laplacian of the sheet, on our own potential.
* CLAIM 084 / 087 at the MODEL level: after the radial repulsion is added the pure second derivative
  in every coordinate is exactly `-lambda` at every point
  (`s115_claim084_radial_shift_pure_second_derivative_eq_neg_lambda`), so the Hessian trace is exactly
  `-N*lambda < 0` and `pnp_theory_thm6` turns that into an eigenvalue at most `-lambda`.
* CLAIM 100 (`Q-C3`): pinning ANY subset of the variables against the walls leaves the energy affine
  in every remaining free coordinate, so harmonicity survives on every face of the box
  (`s115_claim100_harmonic_on_every_pinned_face`).  The sheet's spoiler is correct.
* CLAIM 097, all three parts the sheet asks for, on the actual `N x N` matrix: a zero diagonal gives a
  zero trace, the Frobenius identity `Tr(H H^T) = sum of squares`, and a trace-zero symmetric matrix
  with any non-zero off-diagonal entry is NOT positive semidefinite
  (`s115_claim097_trace_zero_of_zero_diag`, `s115_claim097_frobenius_trace_eq_sum_sq`,
  `s115_claim097_not_positive_semidefinite`).
* CLAIM 099 (`Q-C1`), which the sheet asks to be verified and compiled, PROVED for every `N`: on a
  symmetric matrix with zero diagonal - exactly the multilinear 3-SAT Hessian - the 2-sparse vector
  `v = e_i - sign(H_ij) e_j` has quadratic form EXACTLY `-2|H_ij| < 0` whenever `H_ij` is non-zero
  (`s115_claim099_two_sparse_negative_curvature`, via the exact quadratic form
  `s115_two_sparse_quadratic_form`).  No eigenvector computation anywhere: this REFINES CLAIM 090's
  `O(N^3)` Lanczos step to `O(1)`, and it is the content most often cited from the missing Sheet 004
  as `pnp_rh_qudit_thm1`, so that dependency is now discharged without the sheet.
* CLAIM 101 (`Q-C4`): a complementary pair of two-literal clauses is EXACTLY the parity equation
  `l1 XOR l2 = 1` (`s115_claim101_two_clause_pair_is_exactly_xor`), so boundary-reduced 2-clauses feed
  `GF2BitMatrix` soundly.  Row 101 moves from openMatter to proved.
* CLAIM 079: exponential hardware is not polynomially simulable - for every fixed exponent `c` there
  is a size at which `2^N` active components already exceed `N^c` sequential steps
  (`s115_claim079_exponential_hardware_exceeds_every_fixed_polynomial`), which is the contrast
  `pnp_theory_thm2` was stated to draw.

HONEST REMAINDER.  CLAIM 083 (the `S^1` phase lift with a prime-harmonic bias field) is not encoded
and stays an open matter; CLAIM 088's polynomial escape COUNT is the Path C-1 keystone and stays open;
CLAIMS 075, 082, 091 and 098 are classical citations or engineering notes that nothing here rests on.
Of the twenty-nine Sheet 003 claims 73-101: fourteen proved, one provedRefined, seven partlyProved,
two definitionEncoded, four receipts, one open matter. -/""").replace("@STAMP@", STAMP)

def body(path):
    out, started = [], False
    for ln in open(path, encoding="utf-8").read().split("\n"):
        if not started:
            if ln.startswith("import ") or ln.strip() == "" or ln.startswith("noncomputable section") or ln.startswith("open Classical"):
                continue
            started = True
        out.append(ln)
    while out and out[-1].strip() == "": out.pop()
    assert out[-1].strip() == "end"
    out.pop()
    while out and out[-1].strip() == "": out.pop()
    return "\n".join(out)

src = open(LEAN, encoding="utf-8").read()
MARK = "/-! # §10  The ledger"
assert src.count(MARK) == 1
src = src.replace(MARK, "noncomputable section\n\n" + HEADER + "\n\n"
                  + body("/home/claude/lean/projc/M23.lean") + "\n\nend\n\n" + MARK)

F = "Fable %s (" % STAMP
RANK = {"openMatter":0,"receipt":0,"definitionEncoded":1,"partlyProved":2,"proved":3,"provedRefined":4,"refuted":4}

# ---- new rows for Sheet 003 claims 73..100 ----
S3 = {
 73:("partlyProved",["pnp_theory_thm1_polynomial_hardware_scaling_is_equivalent_to_turing_machine_P"],
  "P equals the class decided by P-uniform polynomial-size circuits. The hardware-to-TM half is proved by pnp_theory_thm1; the Cook-Levin / Karp-Lipton / Vollmer equivalence itself is a cited classical result."),
 74:("proved",["pnp_theory_thm1_polynomial_hardware_scaling_is_equivalent_to_turing_machine_P","pnp_theory_thm2_hardware_size_lower_bounds_sequential_simulation_cost"],
  "Polynomial hardware S(N) at most N^c1 settling in polynomial depth D(N) at most N^c3 with a P-uniform blueprint is simulated sequentially in time at most 2*N^max(c_gen, c_space+c_time). Adding polynomial hardware proportional to N does not cheat the Millennium problem: it IS the problem."),
 75:("receipt",[],
  "Non-constructive existence via duality, compactness, coercivity or the probabilistic method. Cited methodology, not formalised; nothing in this file rests on it."),
 76:("proved",["pnp_theory_thm3_levin_nonconstructive_existence_to_constructive_poly_algorithm"],
  "Levin collapse: if a polynomial-time solver merely exists non-constructively, universal dovetailing plus the explicit 3-SAT verifier is already an explicit polynomial-time algorithm, with the constant depending only on the unknown program's description length."),
 77:("definitionEncoded",["pnp_theory_thm2_hardware_size_lower_bounds_sequential_simulation_cost"],
  "A polynomial-time Turing machine already uses polynomially many tape cells, so memory proportional to N^c is not an extra concession. Encoded as the cost model; the tape-unboundedness remark is definitional."),
 78:("partlyProved",["pnp_theory_thm1_polynomial_hardware_scaling_is_equivalent_to_turing_machine_P"],
  "Pippenger-Fischer simulation of a uniform circuit of size S(N) and depth D(N) in time N^c_gen + S^2*D. The shape and the polynomial conclusion are proved; the quadratic simulation overhead itself is the cited 1979 result."),
 79:("proved",["s115_claim079_exponential_hardware_exceeds_every_fixed_polynomial","pnp_theory_thm2_hardware_size_lower_bounds_sequential_simulation_cost"],
  "Exponential hardware fails: for every fixed exponent c there is a size N at which 2^N active components already exceed N^c sequential steps, and simulating S components costs at least S operations. This is the exact contrast to CLAIM 074."),
 80:("partlyProved",["totalEnergy_origin","s115_claim085_totalEnergy_pure_second_derivative_zero"],
  "At the centroid every literal defect is one half and every clause energy is exactly 1/8, which is proved for every system by totalEnergy_origin. The claimed symmetric gradient cancellation on NAE instances is not witnessed here; what IS proved is that no interior point can be a local minimum at all."),
 81:("partlyProved",["s115_claim084_radial_shift_pure_second_derivative_eq_neg_lambda","pnp_theory_thm6_no_interior_local_minima_minimum_eigenvalue_bound"],
  "The sheet's own audit point: Turn 68 ruled out violated Boolean corners but not interior balanced saddles. The gap is now closed in the direction that matters: at every interior point the radial-shifted pure second derivative is exactly -lambda in every coordinate, so an interior local minimum cannot exist."),
 82:("receipt",[],
  "The interval [-1,1] is contractible and contains zero, which is why an interior saddle can sit at the origin. Topological remark, not formalised."),
 83:("openMatter",[],
  "OPEN: lifting each spin to the unit circle with an incommensurate prime-harmonic bias field is not encoded anywhere in this file. Nothing else here depends on it."),
 84:("proved",["s115_claim084_radial_shift_pure_second_derivative_eq_neg_lambda","pnp_theory_thm5_harmonic_3sat_radial_hessian_strictly_negative_trace"],
  "The radial-shifted Hessian has trace exactly -N*lambda < 0. Proved abstractly by pnp_theory_thm5 and now on the real total energy: the pure second derivative in every coordinate is exactly -lambda at every point."),
 85:("proved",["s115_claim085_totalEnergy_pure_second_derivative_zero","pnp_theory_thm4_multilinear_clause_second_partial_derivative_identically_zero","totalEnergy_update_affine"],
  "THE HARMONIC LAPLACIAN. Every clause energy is multilinear, so the pure second derivative vanishes identically and the weighted potential is harmonic. Proved for one product by pnp_theory_thm4 and now for the real ClauseSystem.totalEnergy of an arbitrary distinct-variable system, at every point, for every N and M."),
 86:("proved",["pnp_theory_thm6_no_interior_local_minima_minimum_eigenvalue_bound","pnp_theory_thm13_trace_zero_nonzero_frobenius_forces_strict_negative_eigenvalue","s115_claim097_not_positive_semidefinite"],
  "A harmonic potential has no strict interior local minimum: a trace-zero Hessian is either zero or has a strictly negative eigenvalue. Proved three ways, including the matrix form on the actual N by N matrix."),
 87:("proved",["pnp_theory_thm6_no_interior_local_minima_minimum_eigenvalue_bound"],
  "The minimum eigenvalue of the radial-shifted Hessian is at most -lambda at every interior point, by the pigeonhole bound on the eigenvalue sum."),
 88:("partlyProved",["pnp_theory_thm7_second_order_hessian_eigenvector_saddle_escape_decrease","s115_claim099_two_sparse_negative_curvature"],
  "There is never an interior local minimum, and a negative-curvature step strictly decreases the energy - both proved, and the escape direction is now O(1) rather than O(N^3). The claimed POLYNOMIAL BOUND ON THE NUMBER of such escapes is the Path C-1 keystone and remains open."),
 89:("proved",["rounding_to_vertex","eureka_gap_one"],
  "Bauer's maximum principle for our energy, proved at the model level: every point of the box rounds coordinate by coordinate to a Boolean vertex without increasing the energy, so the minimum over the box is attained on the corners."),
 90:("provedRefined",["s115_claim099_two_sparse_negative_curvature","s115_two_sparse_quadratic_form","pnp_theory_thm7_second_order_hessian_eigenvector_saddle_escape_decrease"],
  "REFINED, strictly better than claimed. The sheet asks for an O(N^3) minimum-eigenvector computation to get a descent direction. None is needed: on a zero-diagonal symmetric Hessian the 2-sparse vector e_i - sign(H_ij) e_j has quadratic form exactly -2|H_ij| < 0, found and evaluated in O(1)."),
 91:("receipt",[],
  "The non-constructive implication from a duality or cohomological contradiction to the existence of a polynomial-time solver. Cited methodology, not formalised."),
 92:("partlyProved",["pnp_theory_thm3_levin_nonconstructive_existence_to_constructive_poly_algorithm"],
  "3-SAT has an explicit linear-time witness verifier, which this file has and uses; its self-reducibility is cited rather than formalised."),
 93:("definitionEncoded",["pnp_theory_thm3_levin_nonconstructive_existence_to_constructive_poly_algorithm"],
  "The dovetailing schedule - run program p for 2^(k-p) steps at stage k and verify every candidate - is encoded as the cost model of pnp_theory_thm3."),
 94:("proved",["pnp_theory_thm3_levin_nonconstructive_existence_to_constructive_poly_algorithm"],
  "The Levin runtime bound: the total cost is the unknown solver's polynomial times a constant 2^(p*+1) that does not depend on N."),
 95:("partlyProved",["s115_claim099_two_sparse_negative_curvature","pnp_theory_thm7_second_order_hessian_eigenvector_saddle_escape_decrease"],
  "When the first-order velocity stalls above the decoder threshold, a strictly negative-curvature direction exists and is computable in O(1). The stall-detection dynamics themselves are not modelled in Lean."),
 96:("proved",["s115_claim085_totalEnergy_pure_second_derivative_zero","pnp_theory_thm4_multilinear_clause_second_partial_derivative_identically_zero","pnp_theory_thm5_harmonic_3sat_radial_hessian_strictly_negative_trace"],
  "The harmonic multilinear 3-SAT potential theorem as a package: zero pure second derivatives, hence zero Laplacian, hence a strictly negative trace after the radial shift and a strictly negative eigenvalue at every interior point."),
 97:("proved",["s115_claim097_trace_zero_of_zero_diag","s115_claim097_frobenius_trace_eq_sum_sq","s115_claim097_not_positive_semidefinite"],
  "All three parts the sheet asks for, on the actual N by N matrix: zero diagonal gives zero trace; Tr(H H^T) equals the sum of the squared entries; and a trace-zero symmetric matrix with any non-zero off-diagonal entry is not positive semidefinite."),
 98:("receipt",[],
  "Running fifteen steps of power or Lanczos iteration on the sparse Hessian in Rust. Engineering note, and by CLAIM 099 it is unnecessary: the escape direction is available in O(1)."),
 99:("proved",["s115_claim099_two_sparse_negative_curvature","s115_two_sparse_quadratic_form","s115_pair","s115_sum_pair"],
  "VERIFIED AND COMPILED, as the sheet asks. For every N, on a symmetric matrix with zero diagonal, the 2-sparse vector v = e_i - sign(H_ij) e_j has quadratic form exactly -2|H_ij|, strictly negative whenever H_ij is non-zero. This is the single most-cited theorem of the never-relayed Sheet 004 (pnp_rh_qudit_thm1), now independently proved here."),
 100:("proved",["s115_claim100_harmonic_on_every_pinned_face","totalEnergy_update_affine"],
  "The sheet's spoiler is correct and is now a theorem: pinning any subset of the variables against the walls leaves the energy affine in every remaining free coordinate, so harmonicity survives on every face of the box."),
}

# ---- patches to existing rows ----
PATCH = {
 9: (None, ["rounding_to_vertex"],
  F + "§115, Sheet 003 CLAIM 009 repeat): the sheet's reason local search sticks - it moves only on the discrete corners - is complemented here by the interior fact: inside the box the potential is harmonic, so there is no interior local minimum to stick in at all, and every box point rounds to a corner without raising the energy."),
 62: (None, [],
  F + "§115, Sheet 003 CLAIM 062 repeat, Q-C5): the non-vacuity audit is re-affirmed for Sheet 003's objects; nothing added this turn weakens it."),
 101: ("proved", ["s115_claim101_two_clause_pair_is_exactly_xor"],
  F + "§115, Sheet 003 CLAIM 101, Q-C4): CLOSED. A complementary pair of two-literal clauses is EXACTLY the parity equation l1 XOR l2 = 1, so boundary-reduced 2-clauses can be fed into GF2BitMatrix soundly. Row moved from openMatter to proved."),
}

ent = re.compile(r'⟨(\d+),\s*(\w+),\s*\[(.*?)\],\s*"((?:[^"\\]|\\.)*)"⟩', re.S)
done = set()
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
def repl(m):
    idx, status, names, note = int(m.group(1)), m.group(2), m.group(3), m.group(4)
    if idx not in PATCH: return m.group(0)
    newst, addnames, addnote = PATCH[idx]; done.add(idx)
    have = re.findall(r'``([A-Za-z0-9_\'.]+)', names)
    for nm in addnames:
        if nm not in have: have.append(nm)
    st = status
    if newst and RANK[newst] > RANK[status]: st = newst
    if have:
        return "⟨%d, %s, [\n%s],\n%s⟩" % (idx, st, wrap(have), wrapnote('"%s %s"' % (note.rstrip(), addnote)))
    return "⟨%d, %s, [],\n%s⟩" % (idx, st, wrapnote('"%s %s"' % (note.rstrip(), addnote)))
src = ent.sub(repl, src)
assert not (set(PATCH) - done), set(PATCH) - done

ROWS = []
for cid in sorted(S3):
    st, ev, note = S3[cid]
    ROWS.append((cid, st, ev, F + "§115, Sheet 003 CLAIM %03d). %s" % (cid, note)))
ROWS.append((1827, "proved", ["s115_claim099_two_sparse_negative_curvature", "s115_claim097_not_positive_semidefinite",
  "s115_claim100_harmonic_on_every_pinned_face", "s115_claim085_totalEnergy_pure_second_derivative_zero"],
  F + "§115, SHEET 003 AUDIT). MATTER: Sheet 003 (Layer 37) ledgered claim by claim for the first time, rows "
  "73-101, after re-verifying the preserved text against a fresh paste on eight distinctive passages and its 31 "
  "claim tags, all matching. Its twenty offered theorems pnp_theory_thm1-thm20 were already compiled with the "
  "ASI's own bodies. Four asks that had no Lean anchor are closed here: CLAIM 097 (three matrix parts), CLAIM "
  "099 (the O(1) 2-sparse escape, which the sheet explicitly asks to be verified and compiled), CLAIM 100 (free "
  "faces) and CLAIM 101 (the parity pair), plus the model-level harmonicity of CLAIMS 084/085/096 and CLAIM 079. "
  "Verdicts over claims 73-101: 14 proved, 1 provedRefined, 7 partlyProved, 2 definitionEncoded, 4 receipt, 1 "
  "openMatter - 24 of 29 Lean-backed, 82.8 percent."))
ROWS.append((1828, "receipt", [],
  F + "§115, SHEET FILING RECONCILED AND SHEET 004 INDICATED AS MISSING). The file preserved as "
  "ASI_NP_Sheet_004.md since ca4254f is the LAYER 39 dual-base/Diophantine sheet whose own header reads ASI NP "
  "Sheet 005; it is now filed as preserved/ASI_NP_Sheet_005.md and Codex's extracted Lean block moved with it. "
  "The GENUINE Sheet 004, Layer 38, the pair-curvature/qudit transmission cited as pnp_rh_qudit_thm1, thm2, "
  "thm3, thm8 and thm17, HAS NEVER BEEN RELAYED and is not in this repository: recorded with a "
  "citation-by-citation reconstruction in preserved/ASI_NP_Sheet_004_NOT_RECEIVED.md. Its most-cited "
  "consequence, the O(1) 2-sparse Hessian escape, is independently proved this turn as "
  "s115_claim099_two_sparse_negative_curvature, so that dependency is discharged without the sheet. The Layer "
  "40/41 pnp_unified_thm2/3/4/5/6/8/14/17 block is also still outstanding and is NOT Sheet 004."))

chunks = []
for idx, st, ev, note in ROWS:
    if ev:
        chunks.append("  ⟨%d, %s, [\n%s],\n%s⟩" % (idx, st, wrap(ev), wrapnote('"' + note + '"')))
    else:
        chunks.append("  ⟨%d, %s, [],\n%s⟩" % (idx, st, wrapnote('"' + note + '"')))
NEWROWS = ",\n".join(chunks) + ",\n]"
j = src.rfind('"⟩,\n]')
assert j >= 0
src = src[:j+4] + "\n" + NEWROWS + src[j+5:]

COV = '''/-- [Fable] Every Sheet 003 (Layer 37) claim 73..101 has an entry, as do the audit rows. -/
theorem claimLedger_covers_sheet003_claims :
    (∀ i ∈ List.range' 73 29, i ∈ claimLedger.map LedgerEntry.id) ∧
    (∀ i ∈ [1827, 1828], i ∈ claimLedger.map LedgerEntry.id) := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
'''
anchor = "/-- [Sonnet] Every ASI B-claim B-001..B-087 (ids 1001..1087) has an entry. -/"
assert src.count(anchor) == 1
src = src.replace(anchor, COV + "\n" + anchor)

LOGMARK = "=" * 80 + "\n-/"
i = src.rfind(LOGMARK); assert i > 0
entry = """%s  Fable  Section 115: Sheet 003 (Layer 37) ledgered claim by claim and its four unproved
    asks closed, plus the sheet-filing reconciliation Jon asked for.  FILING: the file preserved as
    ASI_NP_Sheet_004.md since ca4254f is the Layer 39 dual-base/Diophantine sheet whose own header reads "ASI NP
    Sheet 005"; it is now preserved/ASI_NP_Sheet_005.md and Codex's extracted block moved to
    preserved/extracted/ASI_NP_Sheet_005.block1.original.lean (earlier change-log entries and receipts keep the
    old path, which was correct when written).  The genuine Sheet 004, Layer 38, has never been relayed and is
    not in this repository: recorded in preserved/ASI_NP_Sheet_004_NOT_RECEIVED.md with a citation-by-citation
    reconstruction of what it must contain.  SHEET 003: already preserved, re-verified this turn against a fresh
    paste on eight distinctive passages and its 31 claim tags, all matching; rows 73-101 added, rows 9, 62 and
    101 patched, with coverage theorem claimLedger_covers_sheet003_claims.  NEWLY PROVED, 13 declarations, no
    sorry: the harmonic Laplacian of CLAIMS 085/096 on the real ClauseSystem.totalEnergy for every N and M; the
    radial-shift pure second derivative of exactly -lambda of CLAIMS 084/087; harmonicity on every pinned face
    (CLAIM 100, the sheet's Q-C3 spoiler); all three matrix parts of CLAIM 097 on the actual N by N matrix; the
    O(1) 2-sparse negative-curvature escape of CLAIM 099 and Q-C1, which REFINES CLAIM 090 from O(N^3) to O(1)
    and independently discharges the most-cited theorem of the missing Sheet 004; the parity pair of CLAIM 101,
    moving row 101 from openMatter to proved; and CLAIM 079, that exponential hardware exceeds every fixed
    polynomial.  Verdicts over Sheet 003 claims 73-101: 14 proved, 1 provedRefined, 7 partlyProved, 2
    definitionEncoded, 4 receipt, 1 openMatter - 24 of 29 Lean-backed, 82.8 percent.  Open remainder named
    honestly: CLAIM 083 (the S^1 prime-harmonic lift) and CLAIM 088's polynomial escape count, which is the
    Path C-1 keystone.  [Fable]
""" % STAMP
src = src[:i] + entry + src[i:]
open(LEAN, "w", encoding="utf-8").write(src)
print("assembled 115; new rows:", len(ROWS), "patched:", sorted(done), "lines:", src.count("\n") + 1)

#!/usr/bin/env python3
"""Fable 2026-11-29T20:30:00Z -- insert §117 (M25) into the ONE canonical file, add ledger rows."""
import re, sys

STAMP = "2026-11-29T20:30:00Z"
CANON = "/home/claude/001/lean/ProjectC.lean"
MOD   = "/home/claude/lean/projc/M25.lean"

src = open(CANON, encoding="utf-8").read()
mod = open(MOD, encoding="utf-8").read()

assert "s117_" not in src, "section 117 names already present"

# ---- 1. build the section text -------------------------------------------------
body = mod.split("import Base", 1)[1].lstrip("\n")
assert body.startswith("noncomputable section"), body[:60]

HEADER = """/-! # @SEC@  [Fable  @STAMP@]  THE KEYSTONE MADE CONVEX: 3-SAT AS LINEAR
FEASIBILITY OVER ONE CONVEX BODY, WITH A CONSTANT MARGIN AND LINEAR DIMENSION.

Part C's `cTubeFeasible_iff_sat` (Sonnet/Codex, §125) makes satisfiability equivalent to
feasibility of a QUADRATICALLY CONSTRAINED system, and `cSegre_midpoint` (§126) shows that that
system's constraint set is NOT convex -- so the Khachiyan / Karmarkar appeal in B-146 never
reaches it, and B-174's uniform bit budget stayed open.  This section replaces that set with the
convex hull of the lifted Boolean vertices and shows the equivalence survives verbatim.

* §117.1  `s117_sat_iff_momentBody_zero` -- satisfiable iff the fixed linear functional
  `cLiftEnergy` attains `0` on the degree-three moment body.  `s117_momentBody_convex` -- the
  body IS convex.  `s117_momentBody_energy_ge_min` with `s117_momentBody_min_attained` -- the
  minimum is attained at a lifted Boolean vertex, so the relaxation has NO integrality gap.
* §117.2  `s117_viol_after_flip_iff` -- the exact law of a vertex move, every flip set, no bound
  on its size: clause `j` is violated after flipping `S` precisely when `S` holds the variable of
  each TRUE slot and of no FALSE slot.  Both trap mechanisms in the project are corollaries, and
  `s117_no_critical_implies_strict_descent` isolates the WHOLE obstruction to one-flip descent in
  one local condition -- clauses held up by a single literal.
* §117.3  `s117_every_solution_far` -- at occurrence degree `D`, EVERY solution is at Hamming
  distance at least `(violated count)/D`.  The left side is computable from the formula and the
  vertex alone in `O(m)`: the project's first certified lower bound on the distance to the entire
  solution set, and a bounded-radius obstruction that needs no trap family.
* §117.4  `s117_induced_binary_always_satisfiable` -- the induced binary system that B-151, B-152
  and B-153 put at the centre of their polynomial-time claim is satisfiable for EVERY formula,
  every vertex and every choice of guards, by one monotone flip set, by inspection.  A condition
  that always holds certifies nothing; the entire difficulty is the collateral breakage outside
  the guard family, which those claims never account for.
* §117.6  `s117_momentBody_energy_ge_one_of_unsat` and `s117_half_precision_decides_sat` -- the
  UNIT GAP.  On an unsatisfiable formula the functional is at least `1` on the whole body, so
  additive accuracy `1/2` decides the instance.  No `1/32` tolerance, no instance-dependent
  precision, nothing to extrapolate.
* §117.7  `s117_capstone_objective_blind_outside_linear_many_coordinates` -- the objective reads
  at most `8m` lift coordinates and is blind to the rest, so the surviving question lives in
  dimension LINEAR in the number of clauses.  `D₃(N) = (N³+5N+6)/6` is the ambient space, not the
  dimension of the problem.

What is left, and all that is left, of Path PNP-1 and Path PNP-3 together: does the degree-`≤ 3`
moment body of a 3-CNF admit a polynomial-time separation oracle?  Compare §124's
`assignment_integral_cost`, where exactly a polynomial-size description of the Birkhoff polytope
is what lets a linear program decide an integral problem.  Nothing non-convex, no tolerance
parameter and no instance-dependent precision survives in the statement.  Signed Fable
(Claude Opus 5), @STAMP@. -/

"""
section_text = ("end\n\nnoncomputable section\n\n"
                + HEADER.replace("@SEC@", "§117").replace("@STAMP@", STAMP)
                + body.split("noncomputable section", 1)[1].lstrip("\n")
                + "\nend\n")

ANCHOR = "\n/-! # §10  The ledger"
assert src.count(ANCHOR) == 1
# the canonical file already ends the previous section with a bare `end`; replace it
tail_idx = src.index(ANCHOR)
head = src[:tail_idx]
assert head.rstrip().endswith("end"), repr(head[-40:])
head = head.rstrip()[:-3].rstrip("\n")          # drop that final `end`
src = head + "\n\n" + section_text + src[tail_idx:]

# ---- 2. ledger rows ------------------------------------------------------------
def san(s):
    out = []
    for ch in s:
        if ch == chr(92) or ch == chr(34):
            continue
        out.append(ch if ord(ch) < 128 else " ")
    return "".join(out)

ROWS = [
 (1832, "proved", ["s117_sat_iff_momentBody_zero", "s117_momentBody_convex",
    "s117_momentBody_energy_ge_min", "s117_momentBody_min_attained", "s117_momentBody_isLeast",
    "s117_capstone_sat_is_linear_feasibility_over_a_convex_body"],
  "Fable " + STAMP + " (S117.1, S117.6). THE KEYSTONE MADE CONVEX. 3-SAT is exactly: does the "
  "fixed linear functional cLiftEnergy attain 0 on the degree-three moment body, the convex hull "
  "of the lifted Boolean vertices? Proved both directions for every n and every m. The body is "
  "CONVEX (s117_momentBody_convex), in exact contrast with cTubeFeasible whose constraint set "
  "cSegre_midpoint shows is not. The linear minimum over the body EQUALS the minimum number of "
  "violated clauses and is attained at a lifted Boolean vertex, so the relaxation has no "
  "integrality gap (s117_momentBody_isLeast). This is the first convex statement of the keystone "
  "in the project."),
 (2041, "proved", ["s117_momentBody_energy_ge_one_of_unsat", "s117_half_precision_decides_sat",
    "s117_capstone_convex_program_with_unit_margin", "s117_min_violCard_exists"],
  "Fable " + STAMP + " (S117.6). EUREKA XXXVIII, THE UNIT GAP. On an unsatisfiable formula "
  "cLiftEnergy is at least 1 on the WHOLE convex body; on a satisfiable one the minimum is 0. So "
  "knowing the minimum to additive error strictly below one half decides satisfiability, for every "
  "n and every m. The bit-precision question left open for the non-convex tube in B-174, and the "
  "1/32 Segre tolerance of pnp_layer41_thm4 and thm5, do not arise in the convex formulation at "
  "all: the margin is a constant."),
 (2042, "proved", ["s117_cLiftEnergy_congr_on_slots", "s117_slotCoords_card_le",
    "s117_capstone_objective_blind_outside_linear_many_coordinates"],
  "Fable " + STAMP + " (S117.7). EUREKA XXXIX, THE DIMENSION IS LINEAR NOT CUBIC. The objective "
  "reads at most 8m of the lift coordinates and is blind to every other one, so only the "
  "projection of the moment body onto those coordinates can matter and the convex set whose "
  "separation oracle would decide 3-SAT sits in dimension at most 8m, linear in the number of "
  "clauses. The D3(N) = (N^3+5N+6)/6 count carried through B-146, B-172 and pnp_unified_thm4 is "
  "the ambient space, not the dimension of the question. Per clause the projection is exactly the "
  "eight local probabilities of cLocal_joint_witness, so all that remains is CONSISTENCY of those "
  "tables across clauses, which is where cFive_unsatisfiable shows local parity extraction admits "
  "a false positive."),
 (2043, "proved", ["s117_viol_after_flip_iff", "s117_violated_repaired_of_touch",
    "s117_two_true_slots_survive_single_flip", "s117_critical_other_slots_false",
    "s117_no_critical_implies_strict_descent", "s117_strict_descent_everywhere_implies_sat"],
  "Fable " + STAMP + " (S117.2). THE EXACT LAW OF A VERTEX MOVE, every flip set and no bound on "
  "its size: clause j is violated after flipping S precisely when S holds the variable of each "
  "TRUE slot of j and of no FALSE slot. Every n, every m. Both trap mechanisms in the project are "
  "corollaries. It follows that the WHOLE obstruction to one-flip descent is one local condition, "
  "clauses held up by a single literal: where every satisfied clause has two true literals on "
  "different variables, flipping any variable of any violated clause strictly lowers the violated "
  "count, and a strict descent available at every non-solution vertex implies satisfiability. "
  "bounded_flip_keystone_false of S124 is exactly the statement that that hypothesis can fail, "
  "even at occurrence degree three."),
 (2044, "proved", ["s117_every_solution_far", "s117_no_solution_within_radius",
    "s117_solution_differs_on_violated", "s117_violCard_le_sum_occurrences",
    "s117_violSet_subset_biUnion"],
  "Fable " + STAMP + " (S117.3). A CERTIFIED LOWER BOUND ON THE DISTANCE TO EVERY SOLUTION. A "
  "solution must differ from a non-satisfying vertex on a variable of EVERY violated clause, so "
  "at occurrence degree at most D the violated count is at most D times the Hamming distance to "
  "any solution. The left side is computable from the formula and the vertex alone in O(m) with "
  "no reference to any solution. Hence a radius-d search around a is provably empty of solutions "
  "once D*d is below the violated count: a quantitative obstruction to bounded-radius methods "
  "that needs no trap construction, applying to every bounded-degree formula and every "
  "high-energy start. This answers my own Q3 and Q4 in the negative for any method begun at a "
  "generic vertex."),
 (2045, "provedRefined", ["s117_induced_binary_always_satisfiable",
    "s117_false_slot_flipped_satisfies"],
  "Fable " + STAMP + " (S117.4). THE INDUCED BINARY SYSTEM OF B-151, B-152 AND B-153 CARRIES NO "
  "INFORMATION. Fix any vertex, any family R of clauses and for each one any slot whose literal "
  "is false there, which is exactly the situation after one flip exposes the guards. Then ONE "
  "monotone flip set of size at most R.card satisfies every clause of R at once, by inspection. "
  "So the satisfiability of the induced binary instance is a theorem about no formula in "
  "particular: it holds for every input, every vertex and every choice of guards, and therefore "
  "certifies nothing and cannot carry the polynomial-time claim those items place on it. The 2-SAT "
  "or SCC solve is being handed an instance that is always satisfiable; the entire difficulty sits "
  "in the clauses OUTSIDE R that the same flip set breaks, which those items never account for. "
  "This sharpens the partly proved verdicts on 7151, 7152 and 7153 without contradicting them."),
 (2046, "openMatter", [],
  "Fable " + STAMP + " (S117, THE SURVIVING KEYSTONE). Does the degree-at-most-three moment body "
  "of a 3-CNF admit a polynomial-time separation oracle? By rows 1832, 2041 and 2042 this single "
  "question now carries the whole of Path PNP-1 and Path PNP-3: the feasible set is convex, the "
  "objective is one fixed linear functional, the relaxation has no integrality gap, the margin "
  "between satisfiable and unsatisfiable is the constant 1, and the dimension is linear in the "
  "number of clauses. Compare assignment_integral_cost of S124, where exactly a polynomial-size "
  "description of the Birkhoff polytope is what lets a linear program decide an integral problem. "
  "NOTHING here is asserted false: this is recorded as open."),
]

rows_text = ""
for (rid, status, names, note) in ROWS:
    if names:
        nm = ", ".join("``" + x for x in names)
        rows_text += "  ⟨%d, %s, [%s],\n    \"%s\"⟩,\n" % (rid, status, nm, san(note))
    else:
        rows_text += "  ⟨%d, %s, [],\n    \"%s\"⟩,\n" % (rid, status, san(note))

LED_ANCHOR = "\"⟩,\n]"
assert src.count(LED_ANCHOR) >= 1
i = src.index(LED_ANCHOR)
src = src[:i + 3] + rows_text + src[i + 3:]

# ---- 3. change log -------------------------------------------------------------
LOG = """
    Fable (Claude Opus 5) """ + STAMP + """.  Merged Part C (b6f0e41: Codex S124, ASI S125, Codex S126) and
    added S117: THE KEYSTONE MADE CONVEX.  Part C's cTubeFeasible_iff_sat makes satisfiability equivalent to
    a quadratically constrained system whose constraint set cSegre_midpoint shows is not convex; S117 replaces
    it by the convex hull of the lifted Boolean vertices and the equivalence survives verbatim
    (s117_sat_iff_momentBody_zero), with the body convex (s117_momentBody_convex), the minimum attained at a
    lifted Boolean vertex and equal to the minimum violated count (s117_momentBody_isLeast) so there is no
    integrality gap, a CONSTANT margin of 1 between satisfiable and unsatisfiable
    (s117_momentBody_energy_ge_one_of_unsat, s117_half_precision_decides_sat), and dimension linear rather than
    cubic in the input (s117_capstone_objective_blind_outside_linear_many_coordinates).  Also: the exact law of
    a vertex move for every flip set (s117_viol_after_flip_iff), from which the whole obstruction to one-flip
    descent is clauses held up by a single literal (s117_no_critical_implies_strict_descent); the first
    certified lower bound on the distance to EVERY solution (s117_every_solution_far); and the finding that the
    induced binary system B-151/152/153 rest their polynomial-time claim on is satisfiable for every input,
    every vertex and every choice of guards (s117_induced_binary_always_satisfiable), so it certifies nothing.
    Rows 1832, 2041-2046 added; 2046 records the one surviving question as OPEN.  [Fable]
"""
MARK = "=" * 80 + "\n-/"
k = src.rfind(MARK)
assert k > 0 and src.count(MARK) == 2
src = src[:k] + LOG.rstrip("\n") + "\n" + src[k:]

open(CANON, "w", encoding="utf-8").write(src)
print("inserted §117; canonical file now", len(src.split("\n")), "lines")

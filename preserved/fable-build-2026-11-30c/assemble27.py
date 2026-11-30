#!/usr/bin/env python3
"""Fable 2026-11-30T07:45:00Z -- insert §167: the separating inequality is linear."""
STAMP = "2026-11-30T07:45:00Z"
CANON = "/home/claude/001/lean/ProjectC.lean"
MOD   = "/home/claude/lean/projc/M30.lean"
src = open(CANON, encoding="utf-8").read()
mod = open(MOD, encoding="utf-8").read()
assert "s167_" not in src and "s166_xorLift" in src
body = mod.split("noncomputable section", 1)[1].lstrip("\n")
assert body.rstrip().endswith("end")
body = body.rstrip()[: body.rstrip().rfind("end")].rstrip() + "\n"
ANCHOR = "\n/-! # §10  The ledger"
assert src.count(ANCHOR) == 1
i = src.index(ANCHOR)
src = src[:i].rstrip("\n") + "\n\n" + body + src[i:]

def san(s):
    return "".join(c if ord(c) < 128 and c not in (chr(92), chr(34)) else
                   ("" if c in (chr(92), chr(34)) else " ") for c in s)

ROWS = [
 (9472, "proved", ["s167_spinOf_polarity", "s167_spin_mul_self", "s167_prod_spin_polarity",
    "s167_cLiftAt_spin_polarity", "s167_even_occurrence_product", "s167_even_occurrence_vertex",
    "s167_parityMap", "s167_parityMap_apply", "s167_hno_of_product_mismatch",
    "s167_vertex_score_le", "s167_body_score_le", "s167_witness_score_eq",
    "s167_linear_inequality_separates", "s167_witness_not_in_body_of_unit_gap",
    "s167_cut_is_convex", "s167_capstone_convexity_survives"],
  "Fable " + STAMP + " (S167, EUREKA XLVI). THE SEPARATING INEQUALITY IS LINEAR, SO THE "
  "ROW 9469 DILEMMA WAS A FALSE CHOICE. Take any family of r degree-three slots with targets in "
  "{+1,-1} such that every variable lies in an EVEN number of the slots and the targets multiply "
  "to -1. Then on every Boolean vertex the slot moments multiply to 1, so the targets cannot all "
  "be met, so at least one of the r terms equals -1 while none exceeds 1, giving the bound sum of "
  "t j times y of T j at most r - 2. That bound is a LINEAR functional, so it passes to the whole "
  "convex moment body by averaging, which is exactly the step the rank-one Segre tolerance of "
  "B-174 cannot take. The margin-zero witness of row 9468 scores r exactly, so one linear "
  "inequality cuts it off and the admissible set stays convex: a half-space met with a convex "
  "body. This is the Tseitin, or odd-cycle, inequality class written in the lift coordinates, and "
  "both of its hypotheses are GF(2) data, the cycle condition and the odd-charge condition, which "
  "is precisely what row 9466's solvable_iff computes component by component. All n, all r, no "
  "range bound, no cost model and no literature citation. A second and independent proof that the "
  "witness is outside the body is given from the unit gap of row 2047, and the two agree."),
 (9473, "proved", ["s167_forcing_plus_cut_contradiction",
    "s167_relaxation_with_cut_has_no_zero_energy_point", "s167_witness_excluded_by_cut"],
  "Fable " + STAMP + " (S167.5). WHAT THE CUT LEAVES, STATED AS ONE IMPLICATION. Any relaxation "
  "that satisfies the parity cut and that forces the slot moments at its zero-energy points has NO "
  "zero-energy point at all, so the margin is strictly positive there and row 9468's obstruction "
  "is removed rather than merely sidestepped. The witness itself is excluded by the cut with no "
  "forcing hypothesis at all. The forcing is the single remaining step and it is a finite "
  "computation rather than a conjecture: at a Tseitin vertex the four clauses forbid the four sign "
  "patterns of one parity class, so the sum of their four local probabilities is one half of "
  "y of the empty slot plus t times y of the full slot; if all four vanish and the empty slot "
  "carries 1, the full slot is pinned. Recorded as the next obligation, with the arithmetic "
  "written out. Measured in rs167 at every size tested, see row 9474."),
 (9474, "receipt", [],
  "Receipt, Fable " + STAMP + " (rs167, rustc 1.100.0 with -O). TWO PARTS, and the first is "
  "exact. EXACT, integer arithmetic over all 2^n Boolean vertices: the parity cut of row 9472 is "
  "VALID on every vertex, and its targets multiply to -1, for Tseitin systems on K4, on the "
  "3-prism and on cubic circulants at k = 4, 6, 8, 10, 12, 16 and 20, the largest being 20 "
  "vertices, 30 variables and 80 clauses. MEASURED, floating-point simplex and therefore reported "
  "as a measurement: the minimum total energy over the clause-local relaxation with the eight "
  "local nonnegativity constraints per clause is 0 WITHOUT the cut, confirming row 9468, and "
  "becomes exactly 1.000000 WITH the cut, at EVERY size tested. One is the full integral gap, the "
  "same constant as the moment body's unit gap of row 2047, so the measured margin is not merely "
  "positive but as large as it can be, and it does not decay with n. CORRECTION DISCLOSED: my "
  "first run of this harness reported the minimum staying at 0 with the cut. That was my own sign "
  "error in the harness, not in the mathematics: I had set each vertex target to (-1)^charge "
  "instead of the forced spin parity of the GOOD class, which is the negative of that. The "
  "flipped cut was still valid, because these families have an even vertex count, but it "
  "separated the wrong point, so the solver was right to report 0. The Lean statements of S166 and "
  "S167 were never affected: S166's witness sets each triple moment to the product of the clause "
  "polarities, which IS the forced value, and S167's targets are abstract. CONTROL: on "
  "SATISFIABLE even-charge instances the exact check correctly reports the cut INVALID and its "
  "targets even, and applying it anyway drives the minimum to 1, destroying real solutions. So "
  "the cut must be emitted only after the odd-charge test, which is the GF(2) solvability test of "
  "row 9466 and is polynomial."),
]
rows = ""
for rid, status, names, note in ROWS:
    nm = ", ".join("``" + x for x in names)
    rows += "  ⟨%d, %s, [%s],\n    \"%s\"⟩,\n" % (rid, status, nm, san(note))
LED = "\"⟩,\n]"
k = src.index(LED)
src = src[:k + 3] + "\n" + rows.rstrip("\n") + src[k + 3:]

rep = [
 ("⟨9469, proved, [``s166_segre_residual_one, ``s166_capstone_margin_or_convexity],",
  "⟨9469, provedRefined, [``s167_capstone_convexity_survives, ``s167_linear_inequality_separates,\n    ``s166_segre_residual_one, ``s166_capstone_margin_or_convexity],"),
 ("⟨9468, refuted, [``s166_xorLift,",
  "⟨9468, refuted, [``s167_witness_excluded_by_cut, ``s166_xorLift,"),
]
for old, new in rep:
    assert src.count(old) == 1, old[:60]
    src = src.replace(old, new)

notes = [
 ("inequalities, CONVEX in the lift coordinates, separating the parity witness from the moment body.",
  "inequalities, CONVEX in the lift coordinates, separating the parity witness from the moment body. SUPPLIED, same day, by Fable " + STAMP + " (row 9472): the separating inequality IS linear, so the dilemma recorded here was a FALSE CHOICE and no convexity is spent. The Segre tolerance is not needed at all."),
 ("STRONGER relaxation than the clause-local one; row 2048's scalar is not available at this level.",
  "STRONGER relaxation than the clause-local one; row 2048's scalar is not available at this level. STRENGTHENED to a positive margin by Fable " + STAMP + " (rows 9472 and 9473): adding the LINEAR parity cut excludes this witness while keeping the set convex, and the measured minimum rises from 0 to exactly 1 at every size tested."),
]
for old, new in notes:
    assert src.count(old) == 1, old[:60]
    src = src.replace(old, new)
src = src.replace("\"⟩,  ⟨", "\"⟩,\n  ⟨")
# extend the §166 coverage theorem to the new ids
old_cov = "(∀ i ∈ List.range' 9466 6, i ∈ claimLedger.map LedgerEntry.id)"
assert src.count(old_cov) == 1
src = src.replace(old_cov, "(∀ i ∈ List.range' 9466 9, i ∈ claimLedger.map LedgerEntry.id)")
open(CANON, "w", encoding="utf-8").write(src)
print("lines:", src.count("\n") + 1)

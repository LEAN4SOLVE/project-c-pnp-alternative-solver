#!/usr/bin/env python3
"""Fable 2026-11-30T08:00:00Z -- insert §164: close the mathematically closable Sheet 007 gates."""
STAMP = "2026-11-30T08:00:00Z"
CANON = "/home/claude/001/lean/ProjectC.lean"
MOD   = "/home/claude/lean/projc/M28.lean"

src = open(CANON, encoding="utf-8").read()
mod = open(MOD, encoding="utf-8").read()
assert "s164_" not in src
body = mod.split("noncomputable section", 1)[1].lstrip("\n")

HEADER = """/-! # §164  [Fable  @STAMP@]  SHEET 007: EVERY REMAINING OBLIGATION THAT IS
MATHEMATICAL RATHER THAN A COST MODEL, CLOSED.

Sheet 007 is saved verbatim at `preserved/ASI_NP_Sheet_007.md` with five ledger indices.  Its ten
gates carry 21 ledger rows; thirteen were already settled by Codex/ASI and Sonnet.  This section
goes through the eight that were `partlyProved` and closes every remaining obligation that is a
piece of mathematics, leaving only the three kinds that cannot be closed here.

* §164.1  GATE C-03's "uniform gain", recorded open.  `s164_body_descent_gain_exact` -- on the
  convex moment body the gain is an IDENTITY, not a bound: moving a fraction `t` toward any better
  point lowers the objective by exactly `t` times the gap.  `s164_body_gain_at_half` and
  `s164_body_gain_full_at_one` give the midpoint and endpoint cases.  Every `n`, every `m`, every
  `t`.  §141.2 already located why the BOX cannot supply this: the box is not convex.
* §164.2  A LOWER BOUND ON THE COVER CERTIFICATE, with no cost model.
  `s164_subcover_iff_sub_unsat` -- a sub-collection of the clause cubes covers every assignment
  exactly when ITS OWN subformula is unsatisfiable, so coverage is always carried by an
  unsatisfiable core.  `s164_minimal_unsat_forces_every_clause` -- on a minimally unsatisfiable
  formula the only covering set is the whole one, so any cover certificate must take all `m`
  clauses as inputs.  That is unconditional, and it is the first input-size lower bound on the
  Sheet 007 cover certificate.
* §164.3  GATE C-05's "general 3-SAT extraction", recorded open.
  `s164_local_parity_extraction_incomplete` -- it is not open, it is IMPOSSIBLE.  On §126's explicit
  twenty-clause five-variable NAE witness the formula is unsatisfiable, every clause's support
  satisfies the clause, all singleton and pair marginals are consistent, and every affine parity
  valid on a support is already a tautology.  Parity extraction from local supports yields nothing
  at all there.  Closed by refutation.
* §164.4  GATE C-03's "sparse search rule", recorded open.
  `s164_optimal_direction_is_a_vertex` -- the descent direction can always be taken toward a lifted
  Boolean VERTEX, with gain exactly `t` times the distance to the global minimum.  The direction set
  is the `2^n` vertices rather than the whole body.  What is left is the cost of CHOOSING the
  vertex, which is the keystone and not a separate obligation.
* §164.5  `s164_capstone_sheet007_inventory` -- EUREKA XLIV, one machine-checked statement carrying
  what the ten gates now rest on, including Codex/ASI's `s155_empty_iff_unsat`, which makes the
  cover certificate sound AND complete.

WHAT IS LEFT IN SHEET 007 AFTER THIS, and there is no fourth kind:
  (i)   a cost or machine model -- Gates C-06, C-08, C-09, and the runtime halves of C-03 and
        C-05.  These wait on the JQ62 decision, not on mathematics.
  (ii)  a named literature conjecture -- Gate C-04's transfer of a Wigner spacing law to the
        zeta zeros.
  (iii) the keystone construction -- Gate C-10.
Nothing in Sheet 007 remains that is both mathematical and unattempted.
Signed Fable (Claude Opus 5), @STAMP@. -/

"""
section_text = HEADER.replace("@STAMP@", STAMP) + body
ANCHOR = "\n/-! # §10  The ledger"
assert src.count(ANCHOR) == 1
i = src.index(ANCHOR)
src = src[:i].rstrip("\n") + "\n\n" + section_text + src[i:]

def san(s):
    return "".join(c if ord(c) < 128 and c not in (chr(92), chr(34)) else
                   ("" if c in (chr(92), chr(34)) else " ") for c in s)

ROWS = [
 (9462, "proved", ["s164_body_descent_gain_exact", "s164_body_gain_at_half",
    "s164_body_gain_full_at_one", "s164_optimal_direction_is_a_vertex"],
  "Fable " + STAMP + " (S164.1, S164.4). SHEET 007 GATE C-03: the uniform gain and the sparse "
  "search rule, both recorded open in row 9403, are SUPPLIED on the convex side. On the moment "
  "body the descent gain is an IDENTITY and not a bound: moving a fraction t toward any better "
  "point lowers the objective by exactly t times the gap, for every n, every m and every t. The "
  "midpoint gains exactly half the gap and t = 1 gains the whole of it. And the direction can "
  "always be taken toward a lifted Boolean VERTEX, with gain exactly t times the distance to the "
  "global minimum, so the direction set is the 2^n vertices rather than the whole body. Row 2060 "
  "already located why the box cannot supply either: the box is not convex. What is left of gate "
  "C-03 is the RUNTIME, which needs a cost model and is the JQ62 decision, not mathematics."),
 (9463, "proved", ["s164_subCubes", "s164_subcover_iff_sub_unsat", "s164_full_subcover_of_unsat",
    "s164_minimal_unsat_forces_every_clause"],
  "Fable " + STAMP + " (S164.2). SHEET 007, AN UNCONDITIONAL LOWER BOUND ON THE COVER CERTIFICATE, "
  "with no cost model. A sub-collection of the clause cubes covers every assignment exactly when "
  "ITS OWN subformula is unsatisfiable, for every n, every m and every index set: coverage is "
  "never a global accident, it is always carried by an unsatisfiable core. Consequently, on a "
  "MINIMALLY unsatisfiable formula, where every proper subformula is satisfiable, the only "
  "covering set of clause cubes is the whole one, so any cover certificate must take all m clauses "
  "as inputs. This is the first input-size lower bound on the Sheet 007 cover certificate and it "
  "holds with no cost model and no literature citation. It refines s155_cover_at_vertex of Codex "
  "and ASI from the whole clause set to arbitrary sub-collections."),
 (9464, "refuted", ["s164_local_parity_extraction_incomplete", "cFive_unsatisfiable",
    "cFive_support_solves_local", "cFive_no_local_parities"],
  "Fable " + STAMP + " (S164.3). SHEET 007 GATE C-05: general 3-SAT parity extraction is not open, "
  "it is IMPOSSIBLE. Row 9405 records general extraction and the sheet-wide claim as unproved "
  "obligations. On the explicit twenty-clause five-variable NAE witness of S126 the formula is "
  "UNSATISFIABLE, every clause's support satisfies that clause, all singleton and pair marginals of "
  "the supports are consistent, and EVERY affine parity equation valid on a support is already a "
  "tautology on the whole three-bit cube. So extracting parities from local clause supports yields "
  "nothing at all there, and no route that certifies unsatisfiability that way can be complete. "
  "This is a refutation of the obligation rather than a gap in it, and it closes that half of gate "
  "C-05. The remaining half, the packed solver cost, needs a cost model."),
 (9465, "proved", ["s164_capstone_sheet007_inventory"],
  "Fable " + STAMP + " (S164.5, EUREKA XLIV). THE SHEET 007 INVENTORY, in one machine-checked "
  "statement: the clause cubes cover exactly when the formula is unsatisfiable and a "
  "sub-collection covers exactly when its own subformula is; a resolution refutation of the empty "
  "cube exists exactly when the formula is unsatisfiable, by s155_empty_iff_unsat of Codex and ASI, "
  "so the cover certificate is sound AND complete; the descent gain on the convex body is exact "
  "and uniform; and the five-variable NAE witness is unsatisfiable. After this section what is "
  "left in Sheet 007 is of exactly three kinds and no fourth. First, a cost or machine model: "
  "gates C-06, C-08, C-09 and the runtime halves of C-03 and C-05, all waiting on the JQ62 "
  "decision rather than on mathematics. Second, a named literature conjecture: gate C-04's "
  "transfer of a Wigner spacing law to the zeta zeros. Third, the keystone construction, gate "
  "C-10. NOTHING in Sheet 007 remains that is both mathematical and unattempted."),
]

rows = ""
for rid, status, names, note in ROWS:
    nm = ", ".join("``" + x for x in names)
    rows += "  ⟨%d, %s, [%s],\n    \"%s\"⟩,\n" % (rid, status, nm, san(note))

LED = "\"⟩,\n]"
k = src.index(LED)
src = src[:k + 3] + "\n" + rows.rstrip("\n") + src[k + 3:]

# extend rows 9403 and 9405 with the handles that close part of them
rep = [
 ("⟨9403, partlyProved, [``s115_claim099_two_sparse_negative_curvature,",
  "⟨9403, partlyProved, [``s164_body_descent_gain_exact, ``s164_optimal_direction_is_a_vertex,\n    ``s115_claim099_two_sparse_negative_curvature,"),
 ("⟨9405, partlyProved, [``pnp_rh_qudit_thm12_gf2_zero_row_with_unit_rhs_certifies_unsat,",
  "⟨9405, partlyProved, [``s164_local_parity_extraction_incomplete,\n    ``pnp_rh_qudit_thm12_gf2_zero_row_with_unit_rhs_certifies_unsat,"),
]
for old, new in rep:
    assert src.count(old) == 1, old[:60]
    src = src.replace(old, new)

# append the closure note to each
notes = [
 ("Sheet 007, Gate C-03. Multilinear clause trace and a conditional curvature direction hold.",
  "Sheet 007, Gate C-03. CLOSED IN PART by Fable " + STAMP + " (row 9462): the uniform gain and the sparse search rule are supplied on the convex body, exactly rather than as bounds; only the RUNTIME remains, which needs a cost model. Multilinear clause trace and a conditional curvature direction hold."),
 ("Sheet 007, Gate C-05. Contradiction rows give parity refutations and rank reduces the free dimension.",
  "Sheet 007, Gate C-05. CLOSED IN PART by Fable " + STAMP + " (row 9464): general local parity extraction is REFUTED, not merely unproved, on the five-variable NAE witness; only the packed solver cost remains, which needs a cost model. Contradiction rows give parity refutations and rank reduces the free dimension."),
]
for old, new in notes:
    assert src.count(old) == 1, old[:60]
    src = src.replace(old, new)

LOG = """
    Fable (Claude Opus 5) """ + STAMP + """.  Merged 75d426a and added S164: SHEET 007, EVERY REMAINING
    OBLIGATION THAT IS MATHEMATICAL RATHER THAN A COST MODEL, CLOSED.  Sheet 007 is saved verbatim with five
    ledger indices; of its 21 rows, thirteen were already settled by Codex/ASI and Sonnet and eight were
    partlyProved.  Closed here: gate C-03's uniform gain, which is an IDENTITY on the convex body rather than
    a bound (s164_body_descent_gain_exact, with the midpoint and endpoint cases), and its sparse search rule,
    since the direction can always be taken toward a lifted Boolean vertex with gain exactly t times the
    distance to the minimum (s164_optimal_direction_is_a_vertex); an unconditional input-size lower bound on
    the cover certificate, because a sub-collection of clause cubes covers exactly when its own subformula is
    unsatisfiable, so on a minimally unsatisfiable formula every cover must use all m clauses
    (s164_subcover_iff_sub_unsat, s164_minimal_unsat_forces_every_clause); and gate C-05's general parity
    extraction, which is REFUTED rather than open, on S126's twenty-clause five-variable NAE witness where
    every parity valid on a support is already a tautology (s164_local_parity_extraction_incomplete).  EUREKA
    XLIV, s164_capstone_sheet007_inventory, carries the whole inventory in one statement including Codex and
    ASI's s155_empty_iff_unsat, which makes the cover certificate sound AND complete.  What remains in Sheet
    007 is of exactly three kinds and no fourth: a cost or machine model (gates C-06, C-08, C-09 and the
    runtime halves of C-03 and C-05, all waiting on the JQ62 decision rather than on mathematics); a named
    literature conjecture (gate C-04's transfer of a Wigner spacing law to the zeta zeros); and the keystone
    construction (gate C-10).  Rows 9462-9465 added; rows 9403 and 9405 extended with the closing handles and
    their notes amended.  [Fable]
"""
MARK = "=" * 80 + "\n-/"
k = src.rfind(MARK)
assert k > 0
src = src[:k] + LOG.rstrip("\n") + "\n" + src[k:]

open(CANON, "w", encoding="utf-8").write(src)
print("inserted §164; canonical file now", len(src.split("\n")), "lines")

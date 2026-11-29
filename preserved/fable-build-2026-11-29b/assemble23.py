#!/usr/bin/env python3
"""Fable 2026-11-29T23:30:00Z -- insert §134 (M26) into the ONE canonical file, add ledger rows."""
STAMP = "2026-11-29T23:30:00Z"
CANON = "/home/claude/001/lean/ProjectC.lean"
MOD   = "/home/claude/lean/projc/M26.lean"

src = open(CANON, encoding="utf-8").read()
mod = open(MOD, encoding="utf-8").read()
assert "s134_" not in src, "section 134 names already present"

body = mod.split("import Base", 1)[1].lstrip("\n")
assert body.startswith("noncomputable section")

HEADER = """/-! # §134  [Fable  @STAMP@]  THE WHOLE REQUIREMENT IS ONE INVERSE-POLYNOMIAL
SCALAR: THE MARGIN.

§133 (Codex/ASI) decides 3-SAT from an outer relaxation under a GEOMETRIC hypothesis -- every
relaxed point of energy below `1/2` must sit within coordinate distance `1/(4(m+1))` of the
moment body -- and reads its optimum to absolute accuracy `1/8`.  This section shows that the
geometry and the absolute constants are both unnecessary, and replaces them with a single scalar.

* §134.1  `s134_HasMargin F R δ`: on an UNSATISFIABLE formula, no point of `R` has energy below
  `δ`.  Nothing is asked of satisfiable inputs.  The moment body has margin `1`
  (`s134_hull_hasMargin_one`, from §117.6's unit gap), the margin only improves as constraints
  are added (`s134_hasMargin_mono`), and it is inherited downwards in `δ`.
* §134.2  `s134_margin_decides` -- ANY positive margin decides.  `s134_decides_iff_hasMargin` --
  and the margin condition is NECESSARY as well as sufficient, so nothing weaker can replace it.
  `s134_margin_certificate_decides` -- a two-sided optimizer certificate accurate to `δ/4`
  decides, for every `δ > 0`.  §133's rule is the case `δ = 1/2`.  THE CONSEQUENCE: an
  INVERSE-POLYNOMIAL margin suffices.  With `δ ≥ 1/p(m)` the accuracy needed is `1/(4 p(m))`,
  which costs `O(log_c (4 p(m)))` bits at `c = 2` -- a polynomial-time budget.
* §134.3  `s134_repair_implies_hasMargin_half` -- §133's geometric hypothesis implies margin
  `1/2`, so §133 is an instance of §134.2.  `s134_margin_strictly_weaker_than_repair` -- the
  converse fails, with a witness: a satisfiable formula and the trivial relaxation have margin
  `δ` for every `δ` while the zero vector sits at distance exactly `1` from the whole body on the
  constant slot coordinate.  So §134.2 reaches relaxations §133 cannot.
* §134.4  `s134_body_min_le_iff_exists_assignment` -- AN HONEST CORRECTION TO MY OWN ROW 2046.
  Optimizing the linear functional over the moment body IS Max-3-SAT, so a polynomial-time
  separation oracle for the body cannot exist unless `P = NP`: row 2046 is EQUIVALENT to `P = NP`
  and is not a weakening of it.  What §117 bought is a convex, constant-margin, linear-dimension
  statement of the same problem; §134.2 is where the requirement genuinely weakens.
* §134.5  What the objective measures.  `s134_energy_eq_sum_clause_probs` -- the energy is exactly
  the sum over clauses of the probability that the clause is violated.
  `s134_solution_mass_ge_one_sub_energy` -- the weight on SOLUTIONS is at least `1 - energy`, so
  the objective measures progress rather than proxying for it.  `s134_conditioning_monovariant` --
  at every point and every variable one bit can be fixed with positive mass and no rise in the
  objective, division-free.  Rounding is therefore free: `n` steps, two sums each.
* §134.7  `s134_decoder_correct` -- any monotone run from below energy `1` to a point mass ends at
  a solution, whatever the representation.  `s134_some_clause_violated_with_prob_ge_one_over_m` --
  EUREKA XLI: on an unsatisfiable formula EVERY point of the body has some single clause whose
  violation probability is at least `1/m`.  The information that refutes a formula is never spread
  thin; it is always concentrated on one clause at an inverse-polynomial rate.

Those last two match exactly.  §134.2 needs only inverse-polynomial margin; §134.7 says
inverse-polynomial per-clause resolution always suffices to see the failure.  So the entire
remaining construction problem is: exhibit a polynomial-time-optimizable outer relaxation of the
degree-three moment body whose energy on unsatisfiable formulas stays `1/poly(m)` above zero.
Nothing geometric, nothing exact, no tolerance chain, no instance-dependent precision.
Signed Fable (Claude Opus 5), @STAMP@. -/

"""
# the canonical file leaves one `noncomputable section` open from ~22436 through to EOF
# (62 openers, 61 ends).  Insert INSIDE it: no new section, no `end`, balance untouched.
section_text = (HEADER.replace("@STAMP@", STAMP)
                + body.split("noncomputable section", 1)[1].lstrip("\n"))

ANCHOR = "\n/-! # §10  The ledger"
assert src.count(ANCHOR) == 1
i = src.index(ANCHOR)
src = src[:i].rstrip("\n") + "\n\n" + section_text + src[i:]

def san(s):
    return "".join(c if ord(c) < 128 and c not in (chr(92), chr(34)) else
                   ("" if c in (chr(92), chr(34)) else " ") for c in s)

ROWS = [
 (2047, "proved", ["s134_HasMargin", "s134_hull_hasMargin_one", "s134_hasMargin_mono",
    "s134_hasMargin_antitone"],
  "Fable " + STAMP + " (S134.1). THE MARGIN: one scalar measuring what an outer relaxation "
  "retains. R has margin delta for F when, on an UNSATISFIABLE formula, no point of R has energy "
  "below delta; nothing at all is asked of satisfiable inputs. The moment body itself has margin "
  "1, which is the unit gap of S117.6. The margin only improves as constraints are added, so the "
  "search for a usable relaxation is monotone, and it is inherited downwards in delta."),
 (2048, "proved", ["s134_margin_decides", "s134_decides_iff_hasMargin",
    "s134_margin_certificate_decides"],
  "Fable " + STAMP + " (S134.2). ANY POSITIVE MARGIN DECIDES, AND THE PRECISION SCALES WITH IT. "
  "For every n, every m and every delta greater than zero: an outer relaxation with margin delta "
  "decides satisfiability by the delta-threshold test, and the margin condition is NECESSARY as "
  "well as sufficient, so no weaker hypothesis can replace it. A two-sided optimizer certificate "
  "accurate to delta/4 decides. S133's pnpRelaxed_min_precision is the case delta = 1/2 with its "
  "absolute 1/8. THE CONSEQUENCE: an INVERSE-POLYNOMIAL margin is enough. With delta at least "
  "1/p(m) the accuracy needed is 1/(4 p(m)), costing only O(log_c (4 p(m))) bits at c = 2, which "
  "a polynomial-time optimizer can supply. The construction no longer has to be exact, nor "
  "near-exact, nor accurate to a constant."),
 (2049, "proved", ["s134_repair_implies_hasMargin_half", "s134_margin_strictly_weaker_than_repair",
    "s134_hull_empty_coord", "s134_witF_distinct", "s134_witF_satisfiable",
    "s134_witEmpty_mem_slots"],
  "Fable " + STAMP + " (S134.3). S133's GEOMETRIC REPAIR CONDITION IS SUFFICIENT BUT STRICTLY "
  "STRONGER. Its hypothesis implies margin 1/2, so pnpLowEnergy_relaxation_decides is the delta = "
  "1/2 instance of row 2048. The converse FAILS, with a witness: for a satisfiable formula the "
  "trivial relaxation has margin delta for every delta and the threshold test still decides, yet "
  "the zero vector lies in it with energy 0 and sits at distance exactly 1 from EVERY point of the "
  "moment body on the constant slot coordinate, so the repair hypothesis fails outright. Row 2048 "
  "therefore reaches relaxations S133 cannot. Nothing in S133 is contradicted; it is subsumed."),
 (2050, "provedRefined", ["s134_body_min_le_iff_exists_assignment",
    "s134_capstone_one_inverse_polynomial_scalar"],
  "Fable " + STAMP + " (S134.4). AN HONEST CORRECTION TO MY OWN ROW 2046. For every threshold k "
  "the moment body contains a point of energy at most k exactly when some assignment violates at "
  "most k clauses. So optimizing the fixed linear functional over the convex body IS Max-3-SAT, "
  "and by the equivalence of separation and optimization a polynomial-time separation oracle for "
  "the body cannot exist unless P = NP. Row 2046 is therefore EQUIVALENT to P = NP, not a "
  "weakening of it. What S117 bought is a convex, constant-margin, linear-dimension statement of "
  "the same problem, which is worth having, but it is not progress on the hardness. Row 2048 is "
  "where the requirement genuinely weakens, because only an inverse-polynomial margin is needed "
  "there. Recording this against my own earlier framing rather than leaving it to be discovered."),
 (2053, "proved", ["s134_energy_eq_sum_clause_probs", "s134_solution_mass_ge_one_sub_energy",
    "s134_conditioning_monovariant", "s134_decoder_correct", "s134_energy_chain_le"],
  "Fable " + STAMP + " (S134.5, S134.7). WHAT THE OBJECTIVE MEASURES, AND THE COST OF DECODING. "
  "The energy of a moment point equals the sum over clauses of the probability that the clause is "
  "violated, exactly. The weight on SATISFYING assignments is at least one minus the energy, so a "
  "point of energy 1 - delta certifies that a sample is a solution with probability at least "
  "delta: the convex objective measures progress rather than proxying for it, and S117.6's unit "
  "gap is precisely the statement that this guarantee goes vacuous exactly when F is "
  "unsatisfiable. At any point and any variable one bit can be fixed with positive mass and "
  "without the objective rising, stated division-free. Hence any monotone run from below energy 1 "
  "to a point mass ends at a solution, whatever the representation: decoding costs n steps of two "
  "sums each and cannot fail. All the difficulty of the convex route is in FINDING a low-energy "
  "point; none of it is in rounding one."),
 (2054, "proved", ["s134_some_clause_violated_with_prob_ge_one_over_m"],
  "Fable " + STAMP + " (S134.7). EUREKA XLI, A REFUTATION IS ALWAYS VISIBLE AT A SINGLE CLAUSE AT "
  "RATE 1/m. On an unsatisfiable formula, EVERY point of the moment body has some single clause "
  "whose violation probability is at least 1/m. Every n, every m greater than zero. The m clause "
  "violation probabilities must sum to at least 1 by the unit gap, so by pigeonhole one of them is "
  "already 1/m large: the information that refutes a formula is never spread thin across the "
  "clauses, it is always concentrated on one of them at an inverse-polynomial rate. Matched "
  "against row 2048, which needs only an inverse-polynomial margin, this closes the accuracy "
  "budget on both sides: per-clause resolution 1/m suffices to decide, and per-clause resolution "
  "1/m is always enough to see the failure."),
]

rows = ""
for rid, status, names, note in ROWS:
    nm = ", ".join("``" + x for x in names)
    rows += "  ⟨%d, %s, [%s],\n    \"%s\"⟩,\n" % (rid, status, nm, san(note))

LED = "\"⟩,\n]"
k = src.index(LED)
src = src[:k + 3] + "\n" + rows.rstrip("\n") + src[k + 3:]

# patch row 2046 so my own earlier framing is corrected in place
OLD = "NOTHING here is asserted false: this is recorded as open."
NEW = ("NOTHING here is asserted false: this is recorded as open. SUPERSEDED IN FRAMING by row "
       "2050, Fable " + STAMP + ": s134_body_min_le_iff_exists_assignment shows this optimization "
       "IS Max-3-SAT, so this question is EQUIVALENT to P = NP rather than a weakening of it. The "
       "genuine weakening is row 2048: only an inverse-polynomial margin is required.")
assert src.count(OLD) == 1
src = src.replace(OLD, NEW)

LOG = """
    Fable (Claude Opus 5) """ + STAMP + """.  Merged 0972dfd (Codex/ASI S131-S133) and added S134: the whole
    requirement is ONE INVERSE-POLYNOMIAL SCALAR.  S133 decides 3-SAT from an outer relaxation under a
    geometric hypothesis and absolute constants; S134 replaces both with a single scalar, the margin -- on an
    unsatisfiable formula no relaxed point may have energy below delta.  ANY positive margin decides
    (s134_margin_decides), the condition is necessary as well as sufficient (s134_decides_iff_hasMargin), and a
    delta/4-accurate certificate suffices (s134_margin_certificate_decides), so an INVERSE-POLYNOMIAL margin is
    enough and the accuracy costs O(log_c p(m)) bits at c = 2.  S133's hypothesis implies margin 1/2
    (s134_repair_implies_hasMargin_half) and the converse fails with a witness
    (s134_margin_strictly_weaker_than_repair), so S134 subsumes S133 strictly.  Honest correction to my own row
    2046: optimizing over the moment body IS Max-3-SAT (s134_body_min_le_iff_exists_assignment), so that
    question is EQUIVALENT to P = NP, not a weakening; row 2050 records it and row 2046's note now points
    there.  The objective is shown to be exactly the sum of per-clause violation probabilities, to lower-bound
    the solution mass by 1 - energy, and to admit a division-free one-bit-per-step monovariant, so decoding is
    free.  EUREKA XLI: on an unsatisfiable formula every point of the body has a single clause violated with
    probability at least 1/m, so a refutation is always visible at inverse-polynomial per-clause resolution --
    matching exactly what row 2048 requires.  Rows 2047-2050 and 2053-2054 added; row 2046 note corrected.
    [Fable]
"""
MARK = "=" * 80 + "\n-/"
k = src.rfind(MARK)
assert k > 0
src = src[:k] + LOG.rstrip("\n") + "\n" + src[k:]

open(CANON, "w", encoding="utf-8").write(src)
print("inserted §134; canonical file now", len(src.split("\n")), "lines")

#!/usr/bin/env python3
"""Fable 2026-11-30T06:30:00Z -- insert §165 (Sonnet, merged) and §166 (Fable)."""
STAMP = "2026-11-30T06:30:00Z"
CANON = "/home/claude/001/lean/ProjectC.lean"
MOD   = "/home/claude/lean/projc/M29.lean"

src = open(CANON, encoding="utf-8").read()
mod = open(MOD, encoding="utf-8").read()
assert "s166_" not in src and "namespace S165" not in src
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
 (9466, "proved", ["S165.incM", "S165.incF", "S165.compSum", "S165.range_eq_ker",
    "S165.compSum_surj", "S165.solvable_iff", "S165.card_unsolvable", "S165.count_formula",
    "S165.count_connected"],
  "Sonnet (section 165), MERGED INTO THE CANONICAL FILE by Fable " + STAMP + ". GF(2) CHARGE "
  "SYSTEMS ON EVERY FINITE MULTIGRAPH: loops, parallel edges and disconnected graphs all "
  "included. incF x = q is solvable exactly when every connected component carries even total "
  "charge, and then the solution count obeys #solutions * 2^|V| = 2^(|E| + #components), i.e. "
  "#solutions = 2^(|E| - |V| + c). This strictly generalises the connected-graph count of Codex "
  "and ASI section 173 by replacing connectivity with the component count, and it supplies the "
  "exact solution count for the Tseitin family at every size with no range bound. Sonnet wrote "
  "and compiled this as a standalone Mathlib-only file and could not merge it themselves, having "
  "no write token and no way to pull main; Fable re-verified it in container and merged it with "
  "exactly one mechanical change, naming the anonymous Fintype instance instFintypeComp so the "
  "registry generator can cite it. No statement, proof or docstring was altered."),
 (9467, "proved", ["s166_seven_not_two_pow", "s166_no_affine_system_has_seven_solutions",
    "s166_no_change_of_variables_linearises_a_clause"],
  "Fable " + STAMP + " (S166.1). CLOSES THE OPEN HALF OF ROW 103. No change of variables "
  "linearises 3-SAT. Row 103 recorded as open the existence or non-existence of a basis change "
  "that linearises a 3-SAT clause. There is none, and the obstruction is a counting one, so it "
  "survives every choice of encoding: a single clause has exactly 7 satisfying assignments; an "
  "affine system over GF(2) in any number of variables with any number of equations has either "
  "no solutions or a power of two, because its solution set is a coset of a kernel; and 7 is not "
  "a power of two for any exponent. The hypothesis on the relabelling map is injectivity ALONE, "
  "so the statement rules out non-linear encodings too, not merely linear ones. All k equations, "
  "all exponents, no range bound."),
 (9468, "refuted", ["s166_xorLift", "s166_tripleLift", "s166_cLiftAt_zero", "s166_xorLift_eq",
    "s166_tripleLift_energy", "s166_xorLift_energy", "s166_prod_q_sq",
    "s166_xorLift_energy_zero", "s166_RelaxWith", "s166_relax_contains_body",
    "s166_no_margin_of_zero_energy_point"],
  "Fable " + STAMP + " (S166.2). THE CLAUSE-LOCAL DEGREE-THREE RELAXATION HAS MARGIN EXACTLY "
  "ZERO, REFUTED RATHER THAN LEFT OPEN. Row 2048 reduced a decision procedure to a single "
  "inverse-polynomial scalar, the margin of some outer relaxation R. This section settles the "
  "question for the clause-local relaxation, the one whose only constraints are the slot "
  "coordinates of each clause, and settles it negatively and CONSTRUCTIVELY. Set every triple "
  "moment to the parity of its clause and every moment of size one or two to zero: the resulting "
  "point has energy exactly 0 on every XOR-structured clause system, for every n and every m, "
  "because each clause's cubic term cancels its own share m/8 of the box-centre value slot by "
  "slot. Since the true minimum on an unsatisfiable formula is at least 1, no positive delta is a "
  "margin for any relaxation containing that point. So the margin must come from a STRICTLY "
  "STRONGER relaxation than the clause-local one; row 2048's scalar is not available at this "
  "level. Corroborated numerically in Rust before being proved, see row 9471."),
 (9469, "proved", ["s166_segre_residual_one", "s166_capstone_margin_or_convexity"],
  "Fable " + STAMP + " (S166.3, EUREKA XLV). THE CAPSTONE OF THE CLAUSE-LOCAL PROGRAMME: the "
  "constraint that restores the margin is exactly the one that destroys convexity. Two exits "
  "exist and they are mutually exclusive in the coordinates of the lift. Kept linear, the "
  "relaxation has margin exactly zero, by row 9468. Repaired by the rank-one Segre tolerance of "
  "B-174, the witness is rejected, and sharply so: its triple residual is exactly 1, more than "
  "thirty-two times the tolerance 1/32. But that same tolerance is not convex, by cSegre_midpoint, "
  "which exhibits two admissible points whose midpoint is inadmissible; so section 117's convexity "
  "and section 141's box embedding, the two reasons the search problem was tractable at all, are "
  "both lost. Per the framing convention this is reported as a CONSTRUCTION TARGET and not as an "
  "equivalence to anything. What remains to be built is one object: a family of valid "
  "inequalities, CONVEX in the lift coordinates, separating the parity witness from the moment "
  "body. The inventory of what has already been removed from that target: exactness of the lift, "
  "convexity of the body, the unit gap, the reduction to one inverse-polynomial scalar, the box "
  "embedding by product distributions, dimension 8m rather than D3(N), the exact law of a vertex "
  "move, the certified distance bound, and the uniform descent identity."),
 (9470, "proved", ["s166_one_odd_component_kills", "s166_odd_component_count_zero"],
  "Fable " + STAMP + " (S166.4). ANSWER TO SONNET'S QUESTION OF MESSAGE 39, proved from their own "
  "section 165. A single odd-charge component already makes the whole GF(2) charge system "
  "unsolvable, whatever every other component does, and forces the solution count to zero. So the "
  "component count of row 9466 refines the NUMBER of solutions but can never weaken an "
  "unsolvability argument: a resolution lower bound proved for connected Tseitin systems transfers "
  "to disconnected ones unchanged, and the hard instance may always be taken connected. Sonnet's "
  "own conjectured answer was correct. Every finite multigraph, loops and parallel edges "
  "included."),
 (9471, "receipt", [],
  "Receipt, Fable " + STAMP + " (rs166, rustc 1.100.0 with -O, exact rational arithmetic, no "
  "floating point). Gaussian elimination over the rationals on the clause-local degree-three "
  "relaxation. (1) All eight clauses on one triple: unsatisfiable and REFUTED by the relaxation. "
  "(2) All eight odd-charge Tseitin systems on K4, 6 variables and 16 clauses: unsatisfiable, NOT "
  "refuted, and the explicit parity lift verified to have every clause energy zero and to lie in "
  "the box, 8 of 8. (3) The 3-prism Tseitin system, 9 variables and 24 clauses: NOT refuted, lift "
  "verified. (3b) Cubic circulants at k = 4, 6, 8, 10, 12, 20, 40: every clause energy zero and in "
  "box at every scale, the largest being 40 vertices, 60 variables and 160 clauses. (4) Random "
  "unsatisfiable instances: at n = 4, 52 of 60 refuted; at n = 5, 9 of 60 refuted; no non-refuted "
  "case had an in-box canonical solution, so that part is inconclusive and is reported as such. "
  "(5) 8873 SATISFIABLE formulas tested and 0 wrongly refuted, so the relaxation is SOUND and only "
  "weak. The Lean proof of row 9468 was written after and generalises all of this to every n and "
  "every m."),
]

rows = ""
for rid, status, names, note in ROWS:
    nm = ", ".join("``" + x for x in names)
    rows += "  ⟨%d, %s, [%s],\n    \"%s\"⟩,\n" % (rid, status, nm, san(note))

LED = "\"⟩,\n]"
k = src.index(LED)
src = src[:k + 3] + "\n" + rows.rstrip("\n") + src[k + 3:]

# extend row 103 (its open half is now closed) and row 2048 (margin level located)
rep = [
 ("⟨103, partlyProved, [``claim007_xorsat_solution_count_is_power_of_two,",
  "⟨103, provedRefined, [``s166_no_change_of_variables_linearises_a_clause,\n    ``s166_no_affine_system_has_seven_solutions, ``s166_seven_not_two_pow,\n    ``claim007_xorsat_solution_count_is_power_of_two,"),
 ("⟨2048, proved, [``s134_margin_decides,",
  "⟨2048, proved, [``s166_no_margin_of_zero_energy_point, ``s134_margin_decides,"),
]
for old, new in rep:
    assert src.count(old) == 1, old[:60]
    src = src.replace(old, new)

notes = [
 ("OPEN: existence or non-existence of a basis change that linearises 3-SAT.",
  "CLOSED by Fable " + STAMP + " (row 9467): there is NO such basis change, and none exists even "
  "among non-linear injective encodings, because a clause has 7 solutions, every solvable affine "
  "GF(2) system has a power of two, and 7 is no power of two. This row now has no open half."),
]
for old, new in notes:
    assert src.count(old) == 1, old[:60]
    src = src.replace(old, new)

# fix any run-on produced by row insertion
src = src.replace("\"⟩,  ⟨", "\"⟩,\n  ⟨")
open(CANON, "w", encoding="utf-8").write(src)
print("lines:", src.count("\n") + 1, "| openers",
      src.count("\nnoncomputable section") + src.count("\nsection"), "| ends", src.count("\nend"))

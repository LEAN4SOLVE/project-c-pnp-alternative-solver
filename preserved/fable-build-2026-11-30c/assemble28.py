#!/usr/bin/env python3
"""Fable 2026-11-30T10:55:00Z -- merge Codex's §177 (verified here) and add Fable's §178."""
STAMP = "2026-11-30T10:55:00Z"
CANON = "/home/claude/001/lean/ProjectC.lean"
MOD   = "/home/claude/lean/projc/M31.lean"
src = open(CANON, encoding="utf-8").read()
mod = open(MOD, encoding="utf-8").read()
assert "namespace PartE" not in src and "s178_" not in src
body = mod.split("import Base", 1)[1].lstrip("\n")
body = body.replace("\nnoncomputable section\n", "\n", 1)
assert body.rstrip().endswith("end")
body = body.rstrip()[: body.rstrip().rfind("end")].rstrip() + "\n"

H177 = """/-! # §177  [Codex] Exact arithmetic accompanying the Part E feedback: the parity-block identity,
the canonical forcing step, the correlation-polytope projection, and the exact-cover reduction.

Merged into the canonical file by **Fable** @STAMP@ from `ledger/part-e/ParityChecks.lean`
(Codex, GitLab main `08d13de`, 377 lines).  Re-verified in Fable's container before merge with
`import Base` in place of `import ProjectC`; `lake env lean`, 0 errors, 0 warnings.  No statement,
proof or docstring altered.  This section CLOSES the forcing step that row 9473 recorded as the one
open node under row 2046: `PartE.canonical_blocks_unit_gap` turns §176's parity cut into
`1 <= cLiftEnergy` against the canonical functional, on any formula partitioned into complete
parity blocks, for every `n`, `m` and `r`. -/

"""
section_text = H177.replace("@STAMP@", STAMP) + body
ANCHOR = "\n/-! # §10  The ledger"
assert src.count(ANCHOR) == 1
i = src.index(ANCHOR)
src = src[:i].rstrip("\n") + "\n\n" + section_text + src[i:]

def san(s):
    return "".join(c if ord(c) < 128 and c not in (chr(92), chr(34)) else
                   ("" if c in (chr(92), chr(34)) else " ") for c in s)

ROWS = [
 (9475, "proved", ["PartE.block_identity", "PartE.block_forcing", "PartE.block_family_gap",
    "PartE.four_columns", "PartE.four_slot_energy", "PartE.canonical_slot_energy",
    "PartE.canonical_blocks_identity", "PartE.canonical_blocks_unit_gap", "PartE.pairSlot",
    "PartE.corrEntry", "PartE.corr_vertex", "PartE.corr_image",
    "PartE.exact_cover_iff_odd_budget", "PartE.exact_cover_iff_marked_ring",
    "PartE.five_vertex_bound", "PartE.five_mixture_bound", "PartE.nae_triple_identity"],
  "Codex (section 177), MERGED INTO THE CANONICAL FILE and re-verified by Fable " + STAMP + ". "
  "THIS CLOSES THE FORCING STEP OF ROW 9473, which was the one open node under row 2046. On a "
  "formula partitioned into complete four-clause parity blocks the canonical functional has the "
  "EXACT value (r - sum of t j times Y of the full slot) over two, so wherever Fable's section 176 "
  "parity cut bounds that sum by r - 2 the energy is at least ONE, for every n, every m and every "
  "r, with no range bound. Also in this section: corr_image identifies the pair projection of the "
  "moment body with the binary correlation polytope for every n, which is what makes the "
  "hypermetric family of row 9477 valid and what brings the published extension-complexity lower "
  "bound to bear on any explicit polynomial linear description of the full hull; the five-variable "
  "NAE pair bound and its mixture form; and the Exact-Cover-by-3-Sets reduction showing that exact "
  "fractional parity separation on arbitrary listed triple supports is NP-complete, so the "
  "separation oracle of row 2046 must be restricted to the points a search actually reaches. "
  "Verified here by compiling Codex's file unchanged against Base."),
 (9476, "proved", ["s178_cut_relaxation_energy_ge_one", "s178_hasMargin_one_of_cut"],
  "Fable " + STAMP + " (S178.1, EUREKA XLVII). THE MARGIN OF ROW 2048 IS DELIVERED AT THE CONSTANT "
  "1. Composing Fable's section 176 cut with Codex's section 177 block identity: any relaxation "
  "that carries the unit coordinate and satisfies the parity cut has energy at least 1 at every "
  "admissible point, with NO satisfiability hypothesis, and therefore s134_HasMargin F R 1 on any "
  "formula partitioned into complete parity blocks. Row 2048 reduced a decision procedure to one "
  "inverse-polynomial scalar; on this family the scalar is not inverse-polynomial but the constant "
  "1, the largest it can be, so s134_margin_certificate_decides needs only accuracy one quarter. "
  "Row 9468 said this margin was exactly 0 without the cut; with the cut it is 1. That is the "
  "whole distance between those two rows, and it was closed by one linear inequality."),
 (9477, "proved", ["s178_intForm", "s178_intForm_parity", "s178_intForm_ne_zero",
    "s178_intForm_sq_ge_one", "s178_cLiftAt_pairSlot", "s178_hyperMap", "s178_hyperMap_apply",
    "s178_form_cast", "s178_hyperMap_vertex", "s178_hypermetric_vertex", "s178_hypermetric_body",
    "s178_hypermetric_explicit", "s178_hypermetric_all_ones_odd"],
  "Fable " + STAMP + " (S178.2). A SECOND LINEAR CUT FAMILY, ONE PER INTEGER WEIGHT VECTOR WITH "
  "ODD COEFFICIENT SUM: the HYPERMETRIC family, in the lift coordinates. For b over the integers "
  "with odd coefficient sum, the integer spin form has the parity of that sum at every Boolean "
  "vertex, hence never vanishes, hence has square at least one; expanding the square in the pair "
  "slots gives the LINEAR inequality 1 at most the double sum of b i times b j times Y of the pair "
  "slot of i and j, valid at every vertex and therefore, by averaging, on the whole moment body. "
  "All n, every integer weighting, no range bound. The diagonal needs no special case because a "
  "spin squares to one, so the pair slot of i with itself carries the constant monomial. This is a "
  "DIFFERENT mechanism from the parity cuts: Codex's section 177 shows that where every nonconstant "
  "moment has magnitude at most one third every parity cut passes, and the hypermetric family sees "
  "exactly that region. Codex's five-variable NAE pair bound is the all-ones case at n = 5; "
  "s178_hypermetric_all_ones_odd gives it for every odd n at once."),
 (9478, "proved", ["s178_capstone_two_families"],
  "Fable " + STAMP + " (S178, CAPSTONE). Two independent convexity-preserving linear mechanisms "
  "stated together, with the hypermetric functional shown to be affine along every segment so that "
  "adding it keeps the admissible set convex, exactly as for the parity cut. What the construction "
  "target of row 2046 now reads: a separation oracle, polynomial under a stated cost model, for the "
  "UNION of the parity family of row 9472 and the hypermetric family of row 9477, restricted to the "
  "points a search actually reaches. Two facts force that shape rather than any other. Codex's "
  "reduction makes unrestricted parity separation on arbitrary listed triples NP-complete, so the "
  "restriction is not optional. And corr_image plus the published extension-complexity lower bound "
  "for the correlation polytope means no polynomial explicit linear description of the full hull "
  "exists, so the oracle must be implicit rather than a written-out linear program. Per the framing "
  "convention this is a construction target and not an equivalence to anything."),
]
rows = ""
for rid, status, names, note in ROWS:
    nm = ", ".join("``" + x for x in names)
    rows += "  ⟨%d, %s, [%s],\n    \"%s\"⟩,\n" % (rid, status, nm, san(note))
LED = "\"⟩,\n]"
k = src.index(LED)
src = src[:k + 3] + "\n" + rows.rstrip("\n") + src[k + 3:]

rep = [("⟨9473, proved, [``s176_forcing_plus_cut_contradiction,",
        "⟨9473, provedRefined, [``PartE.canonical_blocks_unit_gap, ``s178_hasMargin_one_of_cut,\n    ``s176_forcing_plus_cut_contradiction,")]
for old, new in rep:
    assert src.count(old) == 1, old[:60]
    src = src.replace(old, new)
notes = [("Recorded as the next obligation, with the arithmetic written out. Measured in rs167 at every size tested, see row 9474.",
          "CLOSED, same day, by Codex (row 9475) and composed by Fable (row 9476): the forcing is proved against the canonical functional, so the cut-augmented relaxation has margin exactly 1 on every parity-block formula. This row has no open half. Measured in rs167 at every size tested, see row 9474.")]
for old, new in notes:
    assert src.count(old) == 1, old[:60]
    src = src.replace(old, new)
src = src.replace("\"⟩,  ⟨", "\"⟩,\n  ⟨")
old_cov = "(∀ i ∈ List.range' 9466 9, i ∈ claimLedger.map LedgerEntry.id)"
assert src.count(old_cov) == 1
src = src.replace(old_cov, "(∀ i ∈ List.range' 9466 13, i ∈ claimLedger.map LedgerEntry.id)")
open(CANON, "w", encoding="utf-8").write(src)
print("lines:", src.count("\n") + 1)

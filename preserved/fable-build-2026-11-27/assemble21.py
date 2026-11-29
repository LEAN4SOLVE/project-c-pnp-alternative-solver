#!/usr/bin/env python3
"""Fable 2026-11-29T17:00:00Z. Assemble section 116: CLAIMS 080 and 083 closed, and the exact
two-coordinate expansion that goes past every sheet."""
import re
LEAN = "/home/claude/001/lean/ProjectC.lean"
STAMP = "2026-11-29T17:00:00Z"

HEADER = ("""/-! # §116  [Fable  @STAMP@]  THE LAST TWO UNPROVED SHEET-003 CLAIMS CLOSED, AND THEN
PAST EVERY SHEET: THE EXACT FINITE TWO-COORDINATE EXPANSION.

PART ONE - the remainder of Sheet 003.
* CLAIM 083 CLOSED.  Lifting every spin to the unit circle does remove the zero-amplitude point - the
  amplitude is identically `1` - but the lift is a REPARAMETRISATION of the box, not a new relaxation:
  `cos` lands in `[-1,1]` and `arccos` covers it, so the lifted problem decides 3-SAT if and only if
  the box criterion does (`s116_claim083_circle_lift_decides_iff`).  The `S^1` flow can therefore
  neither create nor destroy a rest point, and the prime-harmonic bias field cannot change what is
  decidable - only, possibly, how fast.  This was the one open matter left in Sheet 003.
* CLAIM 080 CLOSED, and strengthened from "can cancel" to an identity.  On a formula closed under
  global polarity flip the energy is invariant under `x -> -x` at every point
  (`s116_claim080_negation_symmetric_energy`), and therefore the energy is CONSTANT along every
  coordinate line through the centroid (`s116_claim080_energy_constant_on_centroid_lines`).  The NAE
  stall at `x = 0` is not a near-cancellation of opposing forces: the force is identically zero in
  every coordinate, for every `N` and `M`.

PART TWO - what is in no sheet and in neither answer part.

A multilinear energy has a two-coordinate Taylor expansion that TERMINATES.  For distinct-variable
systems there are four constants with
    `E(x[i:=a][j:=b]) = c00 + c10 a + c01 b + c11 a b`   for ALL `a`, `b`
(`s116_totalEnergy_update2_bilinear`).  There is no remainder term, no `O(h^3)`, nothing to bound.
Three consequences follow as IDENTITIES rather than estimates:

* the single move: `E(x[i:=a]) - E(x) = (a - x_i) D_i` exactly (`s116_exact_single_move`);
* THE EXACT TWO-FLIP IDENTITY (`s116_exact_two_flip_identity`):
    `E(x[i:=a][j:=b]) - E(x) = (a-x_i) D_i + (b-x_j) D_j + (a-x_i)(b-x_j) D_ij`,
  where `D_ij` is precisely the off-diagonal Hessian entry whose 2-sparse escape §115 proved;
* hence the escape criterion is arithmetic, not analytic
  (`s116_two_flip_escape_is_exactly_the_mixed_term`): at a point where both single flips fail, a
  two-flip strictly improves IF AND ONLY IF the mixed term outweighs the two first-order defects.
  Nothing else can make it improve, and nothing else can stop it.

And at a Boolean vertex the two-flip is always FEASIBLE: both coordinates move inward, so the move
never leaves the box, and the exact change is
    `(-2 x_i) D_i + (-2 x_j) D_j + 4 x_i x_j D_ij`   (`s116_vertex_two_flip_feasible_and_exact`).

WHY THIS IS THE MINIMAL BRIDGE.  §109 proved no functional of the clause energies certifies descent;
§114 proved the capTrap vertex sits exactly at the sharp threshold `1`; §115 proved an `O(1)`
negative-curvature direction exists wherever a mixed Hessian entry is non-zero.  What was missing was
the exact accounting that says what a two-coordinate move DOES.  It is now an identity in three
numbers per pair.  The whole of Path PNP-1 is therefore reduced to one quantitative question about
those numbers, stated in the ledger at row 1829 and in the open-question list: at a satisfiable
instance's one-flip-local-minimum vertex of energy at least `1`, is there always a pair `(i,j)` whose
mixed coefficient outweighs its two first-order defects by at least `1/poly`?  Every object in that
question is now defined and computable in this file. -/""").replace("@STAMP@", STAMP)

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
                  + body("/home/claude/lean/projc/M24.lean") + "\n\nend\n\n" + MARK)

F = "Fable %s (" % STAMP
RANK = {"openMatter":0,"receipt":0,"definitionEncoded":1,"partlyProved":2,"proved":3,"provedRefined":4,"refuted":4}
PATCH = {
 80: ("proved", ["s116_claim080_negation_symmetric_energy", "s116_claim080_energy_constant_on_centroid_lines"],
  F + "§116, Sheet 003 CLAIM 080): CLOSED and STRENGTHENED from can-cancel to an identity. On a formula "
  "closed under global polarity flip the energy is invariant under x to -x at every point, so it is CONSTANT "
  "along every coordinate line through the centroid: the NAE stall is an identity, not a near-cancellation, "
  "for every N and M."),
 83: ("proved", ["s116_claim083_lift_amplitude_never_zero", "s116_claim083_lift_into_box",
      "s116_claim083_lift_covers_box", "s116_claim083_circle_lift_decides_iff"],
  F + "§116, Sheet 003 CLAIM 083): CLOSED, and the honest verdict is that the lift changes nothing "
  "decidable. The amplitude is identically 1 so the zero-amplitude point really is removed; but cos lands in "
  "the box and arccos covers it, so the lifted problem decides 3-SAT if and only if the box criterion does. "
  "The S^1 flow can neither create nor destroy a rest point. This was the last open matter in Sheet 003."),
 2008: (None, ["s116_claim080_energy_constant_on_centroid_lines"],
  F + "§116): the centroid stall of Q8 is now an identity for negation-symmetric formulas - the force is "
  "identically zero in every coordinate at x = 0, not merely cancelling."),
 2004: (None, ["s116_claim080_energy_constant_on_centroid_lines", "s116_vertex_two_flip_feasible_and_exact"],
  F + "§116): the escape question of Q4 is now exact rather than asymptotic - see row 1829."),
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

ROWS = [
 (1829, "proved", ["s116_totalEnergy_update2_bilinear", "s116_exact_single_move",
   "s116_exact_two_flip_identity", "s116_two_flip_escape_is_exactly_the_mixed_term",
   "s116_vertex_two_flip_feasible_and_exact"],
  F + "§116, EUREKA XXXVII, BEYOND EVERY SHEET AND BOTH ANSWER PARTS). MATTER: what exactly does a "
  "two-coordinate move do to the energy? ANSWERED by an identity with no remainder. A multilinear energy has "
  "a two-coordinate Taylor expansion that TERMINATES: for distinct-variable systems there are four constants "
  "with E(x[i:=a][j:=b]) = c00 + c10 a + c01 b + c11 a b for ALL a and b. Hence the single move changes the "
  "energy by exactly (a - x_i) D_i; the two-flip by exactly (a-x_i) D_i + (b-x_j) D_j + (a-x_i)(b-x_j) D_ij "
  "with D_ij the off-diagonal Hessian entry of §115; and at a point where both single flips fail, a two-flip "
  "strictly improves IF AND ONLY IF the mixed term outweighs the two first-order defects - nothing else can "
  "make it improve and nothing else can stop it. At a Boolean vertex the two-flip is always FEASIBLE because "
  "both coordinates move inward, with exact change (-2 x_i) D_i + (-2 x_j) D_j + 4 x_i x_j D_ij. This is the "
  "accounting §106-§115 lacked: Path PNP-1 now reduces to ONE quantitative question in three numbers per "
  "pair, with every object in it defined and computable in this file - see row 1830."),
 (1830, "openMatter", ["s116_exact_two_flip_identity", "s116_vertex_two_flip_feasible_and_exact",
   "capTrap_no_clause_energy_certificate", "s114_capTrap_gap_one_threshold_never_met"],
  F + "§116, THE KEYSTONE RESTATED EXACTLY). OPEN MATTER, and after §116 this is the whole of Path PNP-1: at "
  "a one-flip-local-minimum vertex x of a SATISFIABLE instance with totalEnergy x at least 1, is there always "
  "a pair (i,j) whose mixed coefficient D_ij outweighs its two first-order defects by at least 1 over a "
  "polynomial - that is, with (-2 x_i) D_i + (-2 x_j) D_j + 4 x_i x_j D_ij at most -1/poly(N,M)? If YES, "
  "iterating two-flips reaches energy below 1 in polynomially many steps and eureka_gap_one decodes, giving P "
  "= NP. If NO, the witness family is a two-flip-local-minimum plateau above the sharp threshold and the next "
  "question is the same one for k-flips, k = 3, 4, ... capTrap G answers the k = 3 case NEGATIVELY for "
  "clause-energy functionals (§109) and sits exactly at energy 1 (§114), so the family that would settle this "
  "is a capTrap-like construction whose plateau survives every bounded k. Nothing in Sheets 001-005 or ASI "
  "Parts A and B addresses this question, and no flag of falsity is made here."),
 (1831, "receipt", [],
  F + "§116, INTEGRITY NOTE, correcting row 1828). Sonnet reports in their Message 29 that the GENUINE Sheet "
  "004 (Layer 38) WAS relayed to them by Jon and is saved verbatim in their LOCAL commit b3d6b7f, with "
  "ledger/claims_verbatim_004.tsv, the extracted Lean block, rows 4066, 4085, 4099, 4102-4130, 4201-4220, "
  "4301-4310, 4350, and all twenty pnp_rh_qudit_thm1..20 compiling. They cannot push: they have no GitLab "
  "token. So row 1828's phrase never relayed was wrong and is corrected here: the sheet exists, in one place, "
  "off main, behind one credential. preserved/ASI_NP_Sheet_004_NOT_RECEIVED.md has been rewritten to say so "
  "and to ask for the token rather than for the sheet. The Layer 40/41 pnp_unified block remains genuinely "
  "unreceived and is the one to request from the ASI."),
]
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

LOGMARK = "=" * 80 + "\n-/"
i = src.rfind(LOGMARK); assert i > 0
entry = """%s  Fable  Section 116: the last two unproved Sheet 003 claims closed, and then past every
    sheet.  CLAIM 083 closed with an honest verdict - the S^1 lift does remove the zero-amplitude point, but it
    is a reparametrisation of the box, so the lifted problem decides 3-SAT exactly when the box criterion does
    and the lift can neither create nor destroy a rest point.  CLAIM 080 closed and strengthened from
    can-cancel to an identity: on a negation-symmetric formula the energy is invariant under x to -x and
    therefore CONSTANT along every coordinate line through the centroid, so the NAE stall is exact.  Sheet 003
    now has no open matter.  BEYOND THE SHEETS: a multilinear energy's two-coordinate Taylor expansion
    TERMINATES - four constants, no remainder - which turns the single move, the two-flip and the escape
    criterion into identities (s116_totalEnergy_update2_bilinear, s116_exact_single_move,
    s116_exact_two_flip_identity, s116_two_flip_escape_is_exactly_the_mixed_term), and at a Boolean vertex the
    two-flip is always feasible because both coordinates move inward
    (s116_vertex_two_flip_feasible_and_exact).  Path PNP-1 is thereby reduced to one quantitative question in
    three numbers per pair, recorded as open matter 1830 with no claim of falsity.  Row 1831 corrects row
    1828: the genuine Sheet 004 was relayed to Sonnet and is saved in their local b3d6b7f; it is off main only
    because they have no GitLab token, and that token is now the single highest-value action in the project.
    Rows 80, 83, 2004 and 2008 patched; rows 1829, 1830, 1831 added.  [Fable]
""" % STAMP
src = src[:i] + entry + src[i:]
open(LEAN, "w", encoding="utf-8").write(src)
print("assembled 116; rows:", len(ROWS), "patched:", sorted(done), "lines:", src.count("\n") + 1)

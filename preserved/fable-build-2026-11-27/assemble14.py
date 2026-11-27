#!/usr/bin/env python3
"""Fable 2026-11-26T10:30:00Z. Assemble sections 104 and 105 (the cap trap) and patch the ledger."""
import re
LEAN = "/home/claude/001/lean/ProjectC.lean"
STAMP = "2026-11-27T01:10:00Z"
HEADERS = {
 "M16": """/-! # §106  [Fable  %s]  EUREKA XXVIII — THE CAP TRAP, and the bookkeeping identity behind
it.  §100-§104 are Sonnet's (their `b84b4f5` and `fe4bcaa`, now on GitLab), so these sections start at 106.

The identity: at a spin vertex the weighted energy is EXACTLY the total weight of the violated clauses
(`wEnergy_spinOf_eq_sum_viol`).  Hence with weights in `[1, B]` it is at least the NUMBER of violated
clauses and at most `B` times it, which turns every weighted question at a vertex into counting.

The construction `capTrap G`: one positive clause `x₀ ∨ x₁ ∨ x₂`, and for each `j` and each `i < G+1` a
guard `¬xⱼ ∨ aᵢ ∨ bᵢ` on a private pair of fresh variables — `3 + 2(G+1)` variables and `1 + 3(G+1)`
clauses.  At the all-false vertex exactly the first clause is violated, so the weighted energy there is
at most `B`.  Repairing it turns some `xⱼ` true, which breaks ALL `G+1` of its guards except those
rescued by the at most two flips that remain, so after any at-most-three-flip repair at least `G-1`
clauses are violated and the weighted energy is at least `G-1`.  Taking `B ≤ G-1` therefore leaves NO
three-flip move that lowers the weighted energy, for ANY weight vector in `[1, B]`.  The bound is exact:
`rust/cap_trap_check.rs` enumerates every at-most-three-flip assignment for `G = 1..12` and finds the
minimum repair cost to be `G-1` in every case. -/""" % STAMP,
 "M17": """/-! # §107  [Fable  %s]  EUREKA XXIX, XXX — THE WEIGHTED KEYSTONE IS FALSE AT EVERY CAP,
and what unbounded weights buy.  XXIX: for every cap `B ≥ 1` and every drop `c > 0`, `WeightedEscapeCap
B c` is FALSE — the §106 vertex trap is carried onto the whole three-coordinate subcube by the box
minimum principle of §95 and into its interior neighbourhood by the weighted Lipschitz bound of §98, so
there is a satisfiable instance with a STRICTLY INTERIOR point of energy at least `1/8` at which no
choice of weights in `[1, B]` lets an at-most-three-coordinate box move gain `c`.  `WeightedEscape c`
of §98 is the case `B = 4`, which Sonnet refuted independently with a different witness.  XXX, the other
side of the same coin: with NO cap the escape is immediate — charge the violated clause `W > G+1` and a
single flip lowers the weighted energy by `W - (G+1)` — but that same flip RAISES the unweighted energy
from `1` to `G+1`, and the decoder threshold is on the unweighted energy.  Bounded weights cannot
descend; unbounded weights descend away from the quantity that certifies a solution.  Also here: the
weighted energy of a disjoint copy family splits over the copies (`GenClauseSystem.copies_wEnergy`,
answering Sonnet's request), the box is convex, compact, connected and contains the origin (Sheet 003
claim 082), and a clause system reads at most `3M` variables (ASI B-125). -/""" % STAMP,
}

def body(path):
    out, started = [], False
    for ln in open(path, encoding="utf-8").read().split("\n"):
        if not started:
            if ln.startswith("import ") or ln.strip() == "" or ln.startswith("noncomputable section") or ln.startswith("open Classical"):
                continue
            started = True
        out.append(ln)
    while out and out[-1].strip() == "":
        out.pop()
    assert out[-1].strip() == "end"
    out.pop()
    while out and out[-1].strip() == "":
        out.pop()
    return "\n".join(out)

src = open(LEAN, encoding="utf-8").read()
MARK = "/-! # §10  The ledger"
assert src.count(MARK) == 1
block = ""
for tag, path in (("M16", "/home/claude/lean/projc/M16.lean"), ("M17", "/home/claude/lean/projc/M17.lean")):
    block += "noncomputable section\nopen Classical\n\n" + HEADERS[tag] + "\n\n" + body(path) + "\n\nend\n\n"
src = src.replace(MARK, block + MARK)

RANK = {"openMatter": 0, "receipt": 0, "definitionEncoded": 1, "partlyProved": 2, "proved": 3,
        "provedRefined": 4, "refuted": 4}
F = "Fable %s (" % STAMP
PATCH = {
 1602: ("refuted",
   ["WeightedEscapeCap", "weightedEscape_cap_false", "capTrap", "capTrap_satisfiable",
    "capTrap_weighted_vertex_trap", "capTrap_box_trap", "capTrap_interior_weighted_drop_le",
    "capTrap_weights_buy_nothing", "wEnergy_spinOf_eq_sum_viol"],
   F + "§106, §107): REFUTED, at every cap and every drop. `capTrap G` is satisfiable, and at a strictly "
   "interior point of energy at least one eighth no weight vector in [1, B] lets an "
   "at-most-three-coordinate box move gain c, for any B >= 1 and any c > 0; the cap may be any constant "
   "whatever. The mechanism is exact: at a spin vertex the weighted energy is the total weight of the "
   "violated clauses, the one violated clause costs at most B, and every at-most-three-flip repair breaks "
   "at least G-1 guards, each costing at least one. Sonnet refuted the cap-4 case independently in §100 "
   "(weightTrap, 45 variables, 22 clauses, minimum repair cost 5). HONEST "
   "LIMIT: a cap allowed to grow to about a third of the clause count along this family is NOT refuted by "
   "it, and an unbounded cap escapes trivially - see row 1811 for what that escape costs."),
 1709: (None,
   ["capTrap", "capTrap_weighted_vertex_trap", "capTrap_box_trap", "weightedEscape_cap_false"],
   F + "§106, §107): the strict nonsolution corner now exists in a FAMILY with a tunable repair cost: "
   "capTrap G is satisfiable and its all-false corner survives every at-most-three-flip move even when "
   "the clauses carry arbitrary weights in [1, G-1]. Still no characterisation of every local-search "
   "rule, which is the part of this row that remains open."),
 1482: ("proved", ["boxSet", "boxSet_eq_pi", "boxSet_convex_compact_zero"],
   F + "§107): made a theorem rather than a remark. The box is convex, hence connected, and compact, and "
   "it contains the origin (boxSet_convex_compact_zero) - the three properties the claim asserts of the "
   "interval, for every N at once."),
 1325: (None, ["usedVars", "usedVars_card_le"],
   F + "§107): the first half is now a theorem for all N and M: three literal slots per clause read at "
   "most 3M distinct variables (usedVars_card_le). The index-sorting and label-bit-length half is still "
   "an engineering statement with no Lean content."),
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
    out.append(line.rstrip())
    return "\n".join(out)
def repl(m):
    idx, status, names, note = int(m.group(1)), m.group(2), m.group(3), m.group(4)
    if idx not in PATCH:
        return m.group(0)
    newst, addnames, addnote = PATCH[idx]
    done.add(idx)
    have = re.findall(r'``([A-Za-z0-9_\'.]+)', names)
    for nm in addnames:
        if nm not in have:
            have.append(nm)
    st = status
    if newst and RANK[newst] > RANK[status]:
        st = newst
    return "⟨%d, %s, [\n%s],\n    \"%s %s\"⟩" % (idx, st, wrap(have), note.rstrip(), addnote)
src = ent.sub(repl, src)
assert not (set(PATCH) - done), set(PATCH) - done

NEWROWS = '''  ⟨1811, proved, [
    ``capRepair, ``capTrap_weights_buy_nothing, ``capRepair_viol_card, ``totalEnergy_spinOf_eq_violCard],
    "Fable %s (§107). MATTER: what an UNBOUNDED clause weight buys. With no cap the weighted escape is
    immediate - charge the one violated clause W > G+1 and a single flip lowers the weighted energy by
    W - (G+1), as large as one likes - but the same flip RAISES the unweighted energy from 1 to G+1, and the
    decoder threshold is on the unweighted energy. PROVED both halves. Consequence: the weighted programme
    either bounds its weights, and then cannot descend at all (row 1602), or lets them grow, and then its
    descent is bought by moving away from the quantity whose sublevel set certifies a solution."⟩,
  ⟨1812, proved, [
    ``GenClauseSystem.wEnergy, ``GenClauseSystem.copies_wEnergy],
    "Fable %s (§107), answering Sonnet's request in Message 16: the weighted energy over an arbitrary
    index type, and its splitting over a disjoint copy family - the weighted analogue of
    copies_totalEnergy, with each copy carrying its own weight vector. This is the lemma a per-copy clause
    weighting needs in order to be stated cleanly, so the k-copy weighted question can now be written
    without index bookkeeping."⟩,
  ⟨1813, proved, [
    ``violSet, ``wEnergy_spinOf_eq_sum_viol, ``violCard_le_wEnergy, ``wEnergy_le_cap_mul_violCard,
    ``spinOf_const_false, ``totalEnergy_spinOf_eq_violCard],
    "Fable %s (§106, §107). MATTER: the vertex bookkeeping identity. At a spin vertex the weighted energy
    is EXACTLY the total weight of the violated clauses, so with weights in [1, B] it lies between the
    number of violated clauses and B times that number, and the unweighted energy IS that number. Every
    weighted question at a vertex therefore becomes a counting question, which is what makes the cap trap
    of §106 a two-line comparison once the counting is done."⟩,
]''' % (STAMP, STAMP, STAMP)
j = src.rfind('"⟩,\n]')
if j >= 0:
    src = src[:j+4] + NEWROWS + src[j+5:]
else:
    j = src.rindex('"⟩]')
    src = src[:j+2] + ",\n" + NEWROWS + src[j+3:]

LOGMARK = "=" * 80 + "\n-/"
i = src.rfind(LOGMARK)
assert i > 0
entry = """%s  Fable  Sections 106 and 107 (EUREKA XXVIII to XXX), rebased onto Sonnet's GitLab head fe4bcaa
    (their §100-§104); the GitHub account is suspended, so GitLab is canonical from here.  THE
    WEIGHTED KEYSTONE IS NOW REFUTED AT EVERY CAP: the bookkeeping identity (at a spin vertex the weighted
    energy is the total weight of the violated clauses), the cap trap capTrap G (3+2(G+1) variables, 1+3(G+1)
    clauses, satisfiable, one violated clause at the all-false vertex, every at-most-three-flip repair breaking
    at least G-1 guards), the vertex trap for all weights in [1, B] with B <= G-1, its transfer to the whole
    three-coordinate subcube by the §95 minimum principle and into the interior by the §98 weighted Lipschitz
    bound, and hence weightedEscape_cap_false for every cap B >= 1 and every drop c > 0.  Also: what unbounded
    weights buy (a single flip lowers the weighted energy by as much as one likes while RAISING the unweighted
    energy from 1 to G+1), the weighted copies lemma Sonnet asked for, Sheet 003 claim 082 made a theorem (the
    box is convex, compact, connected, contains the origin) and ASI B-125's first half (a clause system reads
    at most 3M variables).  rust/cap_trap_check.rs enumerates G = 1..12 and finds the minimum repair cost to
    be exactly G-1, so the bound B <= G-1 is tight.  Ledger rows 1602 (openMatter -> refuted), 1709, 1482
    (partlyProved -> proved) and 1325 patched; new rows 1811, 1812, 1813.  [Fable]
""" % STAMP
src = src[:i] + entry + src[i:]
open(LEAN, "w", encoding="utf-8").write(src)
print("assembled; lines:", src.count("\n") + 1)

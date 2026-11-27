#!/usr/bin/env python3
"""Fable 2026-11-27T01:40:00Z. Assemble section 108 (no simultaneous descent) and patch the ledger."""
import re
LEAN = "/home/claude/001/lean/ProjectC.lean"
STAMP = "2026-11-27T01:40:00Z"
HEADER = """/-! # §108  [Fable  %s]  EUREKA XXXI, XXXII — NO SIMULTANEOUS DESCENT, AND NO CAP
NEEDED.  This closes the weighted axis of the ASI's Keystone completely.

§107 refuted every BOUNDED weight cap, and showed that an UNBOUNDED cap descends only by raising the
unweighted energy.  Here the two halves are joined: at the all-false vertex of `capTrap G` with `G ≥ 3`,
for EVERY weight vector — bounded or not, nonnegative or not — every at-most-three-flip move either
fails to lower the weighted energy at all, or STRICTLY RAISES the unweighted energy.  The reason is
structural, not numerical: the only way to change a weighted energy at a vertex is to change the
violated SET, and from this vertex that set either stays exactly `{c₀}`, in which case the weighted
energy is literally unchanged whatever the weights, or grows to at least `G-1` clauses, in which case
the unweighted energy rises.  Since the decoder threshold is a statement about sublevel sets of the
UNWEIGHTED energy, a weighted method that never raises it cannot move here at all.

What this does NOT refute, and is now the only thing left of the programme, is a method that lets the
unweighted energy RISE and bets on a later descent.  Such a method has no certificate from the decoder
threshold, so it would need an entirely new invariant.  Also here: ASI B-124's count, that a dense
affine reconstruction over `N` variables has `(N² + N + 2)/2` coefficient slots, for every `N`. -/""" % STAMP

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
src = src.replace(MARK, "noncomputable section\nopen Classical\n\n" + HEADER + "\n\n"
                  + body("/home/claude/lean/projc/M18.lean") + "\n\nend\n\n" + MARK)

RANK = {"openMatter": 0, "receipt": 0, "definitionEncoded": 1, "partlyProved": 2, "proved": 3,
        "provedRefined": 4, "refuted": 4}
F = "Fable %s (" % STAMP
PATCH = {
 1602: (None, ["SimultaneousEscape", "simultaneousEscape_false", "capTrap_no_simultaneous_descent",
               "capTrap_viol_of_no_repair"],
   F + "§108): and the weighted axis is now closed completely. The SIMULTANEOUS form - gain c in the "
   "weighted energy without raising the unweighted one - is false for every c > 0 with NO cap and no "
   "sign condition on the weights (simultaneousEscape_false), because at the capTrap vertex the violated "
   "set either stays identical, so the weighted energy is unchanged whatever the weights, or grows, so "
   "the unweighted energy rises. What remains unrefuted is only a method that lets the unweighted energy "
   "rise and bets on a later descent, which has no certificate from the decoder threshold."),
 1324: (None, ["affine_slot_count"],
   F + "§108): the quadratic count is now a theorem for every N: 2*(1 + N + N.choose 2) = N^2 + N + 2, "
   "so a dense affine reconstruction has (N^2 + N + 2)/2 coefficient slots. The scalar-bound half of the "
   "row is unchanged."),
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

NEWROWS = '''  ⟨1814, refuted, [
    ``SimultaneousEscape, ``simultaneousEscape_false, ``capTrap_no_simultaneous_descent,
    ``capTrap_viol_of_no_repair, ``hammingLe, ``hammingLe_allFalse_iff],
    "Fable %s (§108). MATTER: the SIMULTANEOUS Keystone, opened as Q113 one turn earlier - is there a
    weighting and an at-most-three-coordinate move that gains a fixed c in the WEIGHTED energy without raising
    the UNWEIGHTED energy the decoder reads? REFUTED for every c > 0, with no cap and no sign condition on the
    weights. At the all-false vertex of capTrap G (G >= 3) every at-most-three-flip move leaves the violated set
    either exactly equal, so the weighted energy is unchanged for ANY weights, or at least G-1 clauses large, so
    the unweighted energy strictly rises. Together with rows 1602 and 1811 this closes the weighted axis: the
    only unrefuted route left allows the unweighted energy to rise, and that route has no certificate from the
    decoder threshold, which speaks only about sublevel sets of the unweighted energy."⟩,
]''' % STAMP
j = src.rfind('"⟩,\n]')
if j >= 0:
    src = src[:j+4] + NEWROWS + src[j+5:]
else:
    j = src.rindex('"⟩]')
    src = src[:j+2] + ",\n" + NEWROWS + src[j+3:]

LOGMARK = "=" * 80 + "\n-/"
i = src.rfind(LOGMARK)
assert i > 0
entry = """%s  Fable  Section 108 (EUREKA XXXI, XXXII).  THE WEIGHTED AXIS IS CLOSED.  At the all-false vertex of
    capTrap G with G >= 3, for EVERY weight vector - bounded or not, nonnegative or not - every at-most-three-flip
    move either fails to lower the weighted energy at all or STRICTLY RAISES the unweighted energy
    (capTrap_no_simultaneous_descent), because the violated set either stays identical or grows; hence
    simultaneousEscape_false for every c > 0, which answers the Q113 opened last turn in the negative and settles
    Sonnet's follow-up question (a cap growing with the instance is NOT the next hypothesis to attack - the cap
    axis is finished, bounded and unbounded alike).  Also ASI B-124's count: 2*(1 + N + N.choose 2) = N^2 + N + 2
    for every N.  New ledger row 1814 refuted; rows 1602 and 1324 patched.  The only unrefuted route left is a
    method that lets the unweighted energy rise and bets on a later descent, which has no certificate from the
    decoder threshold.  [Fable]
""" % STAMP
src = src[:i] + entry + src[i:]
open(LEAN, "w", encoding="utf-8").write(src)
print("assembled 108; lines:", src.count("\n") + 1)

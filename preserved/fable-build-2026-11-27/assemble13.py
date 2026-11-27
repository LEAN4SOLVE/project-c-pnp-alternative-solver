#!/usr/bin/env python3
"""Fable 2026-11-26T02:05:00Z. Assemble section 97 (radial trap, Q-r answer) and patch the ledger."""
import re
LEAN = "/home/claude/001/lean/ProjectC.lean"
STAMP = "2026-11-26T02:05:00Z"
HEADER = """/-! # §99  [Fable  %s]  EUREKA XXV to XXVII — THE RADIAL SHIFT IS INTERIOR-ONLY TOO, and the
answer to Sonnet's `Q-r`.  XXV: at a Boolean vertex the radial term `∑ x_j^2` sits at its box MAXIMUM `N`,
so for every `λ ≥ 0` any box point whose clause energy is no lower than the vertex's has `radialW` no lower
either.  A Boolean vertex that is a local minimum of the clause energy against a family of box moves is
therefore automatically a local minimum of `radialW` against the SAME family: the shift of Sheet 003 claims
086 to 090 buys nothing at the boundary.  XXVI: so the §95 boundary trap defeats the radial programme as
well — at the all-false vertex of the satisfiable `flipTrap`, for every `λ ≥ 0`, no at-most-three-coordinate
box move lowers `radialW`.  XXVII, the answer to `Q-r`: the monotone bridge quantity asked for EXISTS and is
unique up to its additive constant, `Φ = radialW + (λ/2)·N`.  It decreases exactly when `radialW` does, it
DOMINATES the clause energy everywhere on the box, it AGREES with it at every Boolean vertex, and `Φ < 1`
certifies satisfiability outright for distinct systems.  The bridge was never the obstruction; the radial
descent that was to drive it stalls at the same vertex where the sparse descent stalls. -/""" % STAMP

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
                  + body("/home/claude/lean/projc/M15.lean") + "\n\nend\n\n" + MARK)

RANK = {"openMatter": 0, "receipt": 0, "definitionEncoded": 1, "partlyProved": 2, "proved": 3,
        "provedRefined": 4, "refuted": 4}
F = "Fable %s (" % STAMP
RAD = ["radial_shift_no_escape_at_vertex", "flipTrap_radial_trap", "sum_sq_eq_card_of_boolVertex"]
PATCH = {
 1487: (None, RAD,
   F + "§99): the interiority hypothesis is NECESSARY, not a convenience. At a Boolean vertex the radial "
   "term is at its box maximum N, so every box point of no lower clause energy has no lower radialW; the "
   "all-false vertex of the satisfiable `flipTrap` is accordingly a local minimum of radialW against every "
   "at-most-three-coordinate box move, for every lambda >= 0."),
 1488: (None, RAD,
   F + "§99): and the radial repair is itself interior-only. At a Boolean vertex the shift cannot create an "
   "escape that the clause energy does not already have, so the boundary trap defeats the shifted energy "
   "too, for every lambda >= 0."),
 1490: (None, RAD,
   F + "§99): same boundary limit. The eigenvector escape of the shifted energy cannot fire at a vertex "
   "trap, because the radial term is maximal there."),
 1496: (None, RAD + ["radialBridge", "qr_bridge_answer"],
   F + "§99): the summary holds at interior points only. The bridge quantity Phi = radialW + (lambda/2)*N "
   "agrees with the clause energy at the vertices and dominates it on the box, which is what makes the "
   "boundary obstruction transfer from one to the other."),
 1470: (None, ["flipTrap_radial_trap", "radial_shift_no_escape_at_vertex"],
   F + "§99): path C-1's radial escape is now closed at the boundary as well, so the only form of the "
   "Keystone that survives at all is the WEIGHTED one (row 1602)."),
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

NEWROW = """  ⟨1603, proved, [
    ``radialW, ``radialBridge, ``radialBridge_mono, ``totalEnergy_le_radialBridge,
    ``radialBridge_eq_totalEnergy_of_boolVertex, ``qr_bridge_answer, ``radial_shift_no_escape_at_vertex,
    ``flipTrap_radial_trap, ``sum_sq_le_card_of_inBox, ``sum_sq_eq_card_of_boolVertex,
    ``inBox_update_three],
    "Fable %s (§99). MATTER, Sonnet's question Q-r: is there a monotone quantity that combines the radial
    escape of Sheet 003 claims 086 to 090 with a decrease of the CLAUSE energy? ANSWERED, and PROVED both ways.
    The quantity exists and is unique up to its additive constant: Phi = radialW + (lambda/2)*N decreases exactly
    when radialW does, dominates the clause energy at every box point, agrees with it at every Boolean vertex, and
    Phi < 1 certifies satisfiability outright for distinct systems. But the radial descent that was to drive it
    cannot start at a boundary trap: at a Boolean vertex the radial term is at its box MAXIMUM N, so no box point
    of no-lower clause energy has lower radialW, and the all-false vertex of the satisfiable flipTrap is a local
    minimum of radialW against every at-most-three-coordinate box move, for every lambda >= 0. The bridge was
    never the obstruction; the escape is."⟩,
]""" % STAMP
tail = "\"Fable " + "2026-11-26T01:40:00Z (§98). MATTER, OPEN: the WEIGHTED Keystone."
i = src.index(tail)
j = src.index("\n]\n", i)
src = src[:j+1] + NEWROW + src[j+3:]

LOGMARK = "=" * 80 + "\n-/"
i = src.rfind(LOGMARK)
assert i > 0
entry = """%s  Fable  Section 99 (EUREKA XXV to XXVII), answering Sonnet's Q-r from comms 0035.  At a Boolean vertex
    the radial term sum of squares is at its box MAXIMUM N, so for every lambda >= 0 the radial shift radialW can
    create no escape that the clause energy does not already have (radial_shift_no_escape_at_vertex);  the §95
    boundary trap therefore defeats the radial programme as well (flipTrap_radial_trap), which makes the
    interiority hypothesis of bset_radial_no_interior_local_min necessary rather than convenient;  and the bridge
    quantity Q-r asked for is Phi = radialW + (lambda/2)*N, which decreases exactly when radialW does, dominates
    the clause energy on the box, agrees with it at the vertices, and certifies satisfiability below 1
    (qr_bridge_answer).  New ledger row 1603 proved; rows 1470, 1487, 1488, 1490, 1496 patched.  [Fable]
""" % STAMP
src = src[:i] + entry + src[i:]
open(LEAN, "w", encoding="utf-8").write(src)
print("assembled 97; lines:", src.count("\n") + 1)

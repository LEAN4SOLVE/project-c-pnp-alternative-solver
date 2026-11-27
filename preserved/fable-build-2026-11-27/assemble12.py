#!/usr/bin/env python3
"""Fable 2026-11-26T01:40:00Z. Assemble section 96, patch rows 403/1030/1339/1470, add rows 1601/1602."""
import re
LEAN = "/home/claude/001/lean/ProjectC.lean"
STAMP = "2026-11-26T01:40:00Z"
HEADER = """/-! # §98  [Fable  %s]  EUREKA XXI to XXIV — the refutation in its strongest form, the SHARPNESS
of the decoding threshold, and the WEIGHTED frontier.  XXI: the Keystone fails even with an
INSTANCE-SIZE-DEPENDENT drop `f N M > 0` allowed to shrink like `1/poly(N,M)`, because the witness
instance is FIXED at eight variables and nine clauses while the free parameter is the distance to the wall
— so the sparse per-step drop is not a function of the instance size at all.  XXII: `Q70` is answered
NEGATIVELY — for every `θ > 1` the unsatisfiable full cube on three DISTINCT variables has a box point of
energy `1 < θ`, so the decoding threshold `1` of `eureka_gap_one` is optimal and cannot be raised even for
distinct systems.  XXIII: the weighted energy is Lipschitz with constant `W·(3/2)·M`, and the WEIGHTED
escape survives at exactly the interior points where the unweighted programme stalls: a single coordinate
move still gains at least `1/2` at every distance `ε ≤ 1/216` from the wall.  XXIV: THE FRONTIER MAP — at
ONE point of ONE satisfiable instance, every at-most-three-coordinate move gains less than any `c > 0` you
name on the unweighted energy while a single coordinate move gains `1/2` on the weighted energy with
weights in `[1,4]`.  `WeightedEscape c` is encoded as the one remaining unrefuted form of the ASI's
Keystone, and is therefore the whole of the open question for Path C-1. -/""" % STAMP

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
                  + body("/home/claude/lean/projc/M14.lean") + "\n\nend\n\n" + MARK)

RANK = {"openMatter": 0, "receipt": 0, "definitionEncoded": 1, "partlyProved": 2, "proved": 3,
        "provedRefined": 4, "refuted": 4}
F = "Fable %s (" % STAMP
PATCH = {
 403: (None, ["cubeF", "cubeF_unsat", "cubeF_centroid_energy", "gap_one_threshold_sharp",
              "no_decoding_threshold_above_one"],
   F + "§96, §98): the threshold ONE IS OPTIMAL, also for distinct systems. The full cube on three "
   "distinct variables is unsatisfiable, has energy at least one everywhere on the box and EXACTLY one at "
   "its centroid, so for every theta > 1 there is a distinct-variable unsatisfiable instance with a box "
   "point of energy below theta. Open question Q70 is answered: NO threshold above one forces a "
   "satisfying vertex, and `eureka_gap_one` cannot be improved."),
 1030: (None, ["SparseDropSizeBound", "sparseDropSizeBound_false"],
   F + "§98): the refutation also covers any SIZE-DEPENDENT drop. A bound f N M > 0 allowed to shrink "
   "like 1/poly(N,M) is refuted as well, because the witness instance is fixed at eight variables and "
   "nine clauses and the free parameter is the distance to the wall."),
 1339: (None, ["SparseDropSizeBound", "sparseDropSizeBound_false", "frontier_map"],
   F + "§98): and the drop is not a function of the instance size either. At the same interior points a "
   "single coordinate move still lowers the WEIGHTED energy by at least one half, so the failure is of "
   "the unweighted objective, not of sparse moves as such."),
 1470: (None, ["WeightedEscape", "flipTrap_weighted_interior_escape", "frontier_map"],
   F + "§98): path C-1's only surviving form is the WEIGHTED one. `WeightedEscape c` (weights confined to "
   "[1,4] so that scaling cannot manufacture the drop) is encoded as the one remaining unrefuted form of "
   "the Keystone; `frontier_map` shows both halves at a single point of a single satisfiable instance."),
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

NEWROWS = """  ⟨1601, refuted, [
    ``SparseDropConstant, ``sparseDropConstant_false, ``SparseDropSizeBound, ``sparseDropSizeBound_false,
    ``flipTrap_interior_witness, ``flipTrap_interior_drop_small, ``flipTrap_interior_energy_ge,
    ``totalEnergy_lipschitz_sup, ``flipTrap_trap_general, ``trapCopies_trapped],
    "Fable %s (§96, §97, §98). MATTER: the Keystone of the sparse programme - a positive per-step drop for
    at-most-three-coordinate box moves at interior points of energy above the decoder threshold. REFUTED in both
    forms. Constant form: for every c > 0 there is a strictly interior point of a satisfiable eight-variable
    nine-clause instance, of energy at least one half, whose best such move gains less than c. Size-dependent
    form: the same witness refutes any f N M > 0, including 1/poly(N,M), because the instance is fixed and the free
    parameter is the distance to the wall. The obstruction is unbounded in depth: the k-fold copy has trapped
    energy exactly k with no descending move at all. Consequence: no epoch bound of the form initial energy
    divided by drop exists for the unweighted programme, at any instance size."⟩,
  ⟨1602, openMatter, [
    ``WeightedEscape, ``flipTrap_weighted_interior_escape, ``weighted_escape_beats_sparse_trap,
    ``wEnergy_lipschitz_sup, ``trapWeights, ``frontier_map],
    "Fable %s (§98). MATTER, OPEN: the WEIGHTED Keystone. Is there c > 0 such that at every strictly interior
    point of energy at least one eighth there are clause weights in [1,4] and an at-most-three-coordinate box move
    lowering the weighted energy by at least c (WeightedEscape c)? The weight range is bounded so that scaling
    cannot manufacture the drop. Evidence for: on the instance that refutes the unweighted Keystone, charging the
    one violated clause four times makes a SINGLE coordinate move gain exactly one at the vertex and at least one
    half at every interior distance at most 1/216 from the wall. Evidence against: none yet. This is now the only
    unrefuted form of the ASI's Keystone and therefore the whole of the open question for Path C-1 and Path PNP-1."⟩,
]""" % (STAMP, STAMP)
tail = "    \"Sonnet 2026-11-25T23:55:00Z, ASI Sheet 003 claim 101."
i = src.index(tail)
j = src.index("\n]\n", i)
src = src[:j+1] + NEWROWS + src[j+3:]

LOGMARK = "=" * 80 + "\n-/"
i = src.rfind(LOGMARK)
assert i > 0
entry = """%s  Fable  Section 98 (EUREKA XXI to XXIV).  The Keystone refutation extended to any SIZE-DEPENDENT
    drop bound f N M > 0 (the witness instance is fixed, the free parameter is the distance to the wall);  open
    question Q70 answered NEGATIVELY - the decoding threshold 1 is optimal even for distinct systems, witnessed by
    the unsatisfiable full cube whose centroid sits exactly at 1;  the weighted energy's sup-norm Lipschitz
    constant W*(3/2)*M;  and the FRONTIER MAP: at one strictly interior point of one satisfiable instance every
    at-most-three-coordinate move gains less than any named c on the unweighted energy, while a single coordinate
    move gains at least 1/2 on the weighted energy with weights in [1,4].  WeightedEscape is encoded as the one
    remaining unrefuted form of the Keystone (new ledger rows 1601 refuted, 1602 openMatter; rows 403, 1030, 1339,
    1470 patched).  [Fable]
""" % STAMP
src = src[:i] + entry + src[i:]
open(LEAN, "w", encoding="utf-8").write(src)
print("assembled 96; lines:", src.count("\n") + 1)

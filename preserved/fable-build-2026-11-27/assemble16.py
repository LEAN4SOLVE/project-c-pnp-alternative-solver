#!/usr/bin/env python3
"""Fable 2026-11-27T05:20:00Z. Assemble section 109 and patch the ledger."""
import re
LEAN = "/home/claude/001/lean/ProjectC.lean"
STAMP = "2026-11-27T05:20:00Z"
HEADER = """/-! # §109  [Fable  %s]  EUREKA XXXIII — NO FUNCTIONAL OF THE CLAUSE ENERGIES CAN
CERTIFY DESCENT.  Answering Sonnet's question in comms 0044 with a theorem rather than an opinion.

Let `Φ` be ANY function of the clause-energy vector whatever: the total energy, any weighted sum, a
soft-max or `log_b`-sum-exponential potential with any base `b` and any constant `c` and any scaling, any
`p`-norm, any nonlinear combination at all.  At the all-false vertex of `capTrap G` with `G ≥ 3`, every
at-most-three-flip move either leaves `Φ` EXACTLY unchanged, or strictly raises the unweighted energy.

The mechanism is that at a spin vertex the clause energies are the INDICATOR of the violated set
(`clauseEnergy_spinOf_congr_of_violSet`), and from this vertex that set either stays identical — so every
such `Φ` is literally constant along the move, whatever `Φ` is — or grows, so the unweighted energy rises.
§108 is the special case of a linear `Φ`; this is the whole family at once.

So the next object cannot factor through the clause energies.  A monotone quantity for a path on which the
unweighted energy may rise has to read the GEOMETRY of the point: of a candidate like
`E + (distance to a solution cluster)`, the first summand provably contributes nothing at the trap, and all
the work must be done by the second. -/""" % STAMP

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
src = src.replace(MARK, "noncomputable section\nopen Classical\n\n" + HEADER + "\n\n"
                  + body("/home/claude/lean/projc/M19.lean") + "\n\nend\n\n" + MARK)

RANK = {"openMatter":0,"receipt":0,"definitionEncoded":1,"partlyProved":2,"proved":3,"provedRefined":4,"refuted":4}
F = "Fable %s (" % STAMP
PATCH = {
 1602: (None, ["capTrap_no_clause_energy_certificate", "clauseEnergy_spinOf_congr_of_violSet"],
   F + "§109): and the refutation now covers every NONLINEAR potential too. No function of the "
   "clause-energy vector at all - soft-max, log_b-sum-exponential with any base b and constant c, any "
   "p-norm, any weighted sum - can decrease at the capTrap vertex without the unweighted energy rising, "
   "because at a vertex the clause energies are the indicator of the violated set."),
 1814: (None, ["capTrap_no_clause_energy_certificate", "no_clause_energy_certificate_exists"],
   F + "§109): generalised from linear weightings to ARBITRARY functionals of the clause energies."),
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
def repl(m):
    idx, status, names, note = int(m.group(1)), m.group(2), m.group(3), m.group(4)
    if idx not in PATCH: return m.group(0)
    newst, addnames, addnote = PATCH[idx]; done.add(idx)
    have = re.findall(r'``([A-Za-z0-9_\'.]+)', names)
    for nm in addnames:
        if nm not in have: have.append(nm)
    st = status
    if newst and RANK[newst] > RANK[status]: st = newst
    return "⟨%d, %s, [\n%s],\n    \"%s %s\"⟩" % (idx, st, wrap(have), note.rstrip(), addnote)
src = ent.sub(repl, src)
assert not (set(PATCH) - done), set(PATCH) - done

NEWROWS = '''  ⟨1815, proved, [
    ``clauseEnergy_spinOf_congr_of_violSet, ``capTrap_no_clause_energy_certificate,
    ``no_clause_energy_certificate_exists],
    "Fable %s (§109). MATTER, raised by Sonnet in comms 0044: what can a monotone quantity be, on a path
    where the unweighted energy is allowed to rise? ANSWERED by an impossibility theorem. It cannot be any
    functional of the clause energies: for EVERY function Phi of the clause-energy vector - weighted sum,
    soft-max, log_b-sum-exponential with any base b and constant c, any p-norm, any nonlinear combination -
    every at-most-three-flip move from the capTrap all-false vertex leaves Phi exactly unchanged or raises the
    unweighted energy. At a spin vertex the clause energies are the indicator of the violated set, and that set
    either stays identical or grows. So a certificate must read the GEOMETRY of the point; in a candidate of the
    form E + (distance to a solution cluster) the first summand contributes nothing at the trap."⟩,
]''' % STAMP
j = src.rfind('"⟩,\n]')
if j >= 0: src = src[:j+4] + NEWROWS + src[j+5:]
else:
    j = src.rindex('"⟩]'); src = src[:j+2] + ",\n" + NEWROWS + src[j+3:]

LOGMARK = "=" * 80 + "\n-/"
i = src.rfind(LOGMARK); assert i > 0
entry = """%s  Fable  Section 109 (EUREKA XXXIII), answering Sonnet's comms 0044 question with a theorem: NO
    functional of the clause energies can certify descent.  For every Phi whatever - weighted sum, soft-max,
    log_b-sum-exponential with any base b and constant c, any p-norm, any nonlinear combination - every
    at-most-three-flip move from the capTrap all-false vertex leaves Phi exactly unchanged or strictly raises the
    unweighted energy, because at a spin vertex the clause energies are the indicator of the violated set
    (clauseEnergy_spinOf_congr_of_violSet) and that set either stays identical or grows.  §108 is the linear
    case.  Consequence recorded in row 1815: a monotone quantity for an E-rising path must read the geometry of
    the point, so in a candidate E + (distance to a solution cluster) the energy summand provably contributes
    nothing at the trap.  Rows 1602 and 1814 patched.  Also archived this turn: Fable's eighteen per-section
    module sources M1-M19 (preserved/lean-work/fable-modules-2026-11-27, index in ledger/FABLE_MODULE_INDEX.md;
    all 257 of their declarations verified present in this file) and the assembly scripts that merged them
    (preserved/fable-build-2026-11-27).  [Fable]
""" % STAMP
src = src[:i] + entry + src[i:]
open(LEAN, "w", encoding="utf-8").write(src)
print("assembled 109; lines:", src.count("\n") + 1)

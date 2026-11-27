#!/usr/bin/env python3
"""Fable 2026-11-26T01:10:00Z. Assemble sections 93-95 into the ONE canonical Lean file and patch the ledger."""
import re, sys

LEAN = "/home/claude/001/lean/ProjectC.lean"
SRC = "/home/claude/lean/projc/%s.lean"
STAMP = "2026-11-26T01:10:00Z"

HEADERS = {
 "M11": """/-! # §95  [Fable  %s]  EUREKA XIV, XV — the BOX MINIMUM PRINCIPLE and the two WITNESSES that pin the
exact reach of the ASI's `{1,2,3}`-sparse programme.  The principle: if a weighted energy is at least `c` at
every Boolean vertex of a `T`-face of the box, it is at least `c` on the whole face (Finset induction over `T`
through the coordinatewise interpolation identity; no Taylor series, no derivatives).  WITNESS ONE, interior
(`doubleXor`, answering Sonnet's `Q-r`): a SATISFIABLE formula whose centroid has energy EXACTLY `1` — the
decodability threshold — and whose energy is CONSTANT `1` on every one- and two-coordinate subcube, so every
first and second difference vanishes and the sheet's `O(1)` pair escape `e_i - sign(H_ij) e_j` has nothing to
act on; the three-coordinate diagonal gives `1 - t^3/2`, so only a genuine triple move escapes.  WITNESS TWO,
boundary (`flipTrap`): a SATISFIABLE formula on eight variables and nine clauses, found and minimised by
`rust/search_flip_minima.rs`, all of whose solutions are at Hamming distance at least four from the all-false
vertex, so the energy stays at least `1` on EVERY three-coordinate subcube through that vertex.  Interior yes,
boundary no — the programme's reach is now exact. -/""" % STAMP,
 "M12": """/-! # §96  [Fable  %s]  EUREKA XVI to XIX — the four quantitative consequences.  XVI: the
gap-one threshold is SHARP; the full cube on three variables is unsatisfiable with energy at least `1`
everywhere on the box and exactly `1` at its centroid, so `satisfiable <-> inf_box E < 1` cannot be weakened to
`<= 1`.  XVII: the total energy is Lipschitz in the sup norm with constant `(3/2)*M`, by summing the per-clause
bound of §30.  XVIII: THE KEYSTONE CONSTANT-DROP HYPOTHESIS IS FALSE.  For every `c > 0` there is a STRICTLY
INTERIOR point of a satisfiable instance, of energy at least `1/2` (far above the decoder threshold `1/8`), at
which NO at-most-three-coordinate box move lowers the energy by `c`: the boundary trap of §95 propagates inward
by the Lipschitz bound, with the best sparse drop at most `27 epsilon` at distance `epsilon` from the wall.  So
the sparse programme admits no size-independent per-step drop and its epoch count is not bounded by `E_0/c`,
whichever `c` is chosen.  XIX: THE EXACT PRICE OF THE TRAP — on that same instance a SINGLE coordinate move
lowers the WEIGHTED energy by `1` once the violated clause is charged four times, so clause weights (the memory
layer `a`) strictly extend the reach of sparse descent and EUREKA XVIII is an obstruction to the UNWEIGHTED
programme only.  That is the one door the ASI's Path C-1 still has. -/""" % STAMP,
 "M13": """/-! # §97  [Fable  %s]  EUREKA XX — the trap in GENERAL form (any released coordinate set of
size at most three, any box values) and the ALL-`k` FAMILY OF UNBOUNDED DEPTH.  For every `k` the `k`-fold
disjoint copy of the boundary witness is a satisfiable 3-CNF on `8k` variables and `9k` clauses whose all-false
vertex carries energy EXACTLY `k` and from which NO at-most-three-coordinate box move lowers the energy at all.
The gap between the trapped value and the optimum `0` is therefore unbounded, and the boundary failure of §95 is
not a small-instance artefact: it scales linearly in the instance size, for every `N` and every `M`. -/""" % STAMP,
}

def body(tag):
    s = open(SRC % tag, encoding="utf-8").read()
    lines = s.split("\n")
    out, started = [], False
    for ln in lines:
        if not started:
            if ln.startswith("import ") or ln.strip() == "" or ln.startswith("noncomputable section") or ln.startswith("open Classical"):
                continue
            started = True
        out.append(ln)
    while out and out[-1].strip() == "":
        out.pop()
    assert out[-1].strip() == "end", out[-1]
    out.pop()
    while out and out[-1].strip() == "":
        out.pop()
    return "\n".join(out)

src = open(LEAN, encoding="utf-8").read()
MARK = "/-! # §10  The ledger"
assert src.count(MARK) == 1
block = ""
for tag in ("M11", "M12", "M13"):
    block += "noncomputable section\nopen Classical\n\n" + HEADERS[tag] + "\n\n" + body(tag) + "\n\nend\n\n"
src = src.replace(MARK, block + MARK)

# ---------- ledger row patches ----------
RANK = {"openMatter": 0, "receipt": 0, "definitionEncoded": 1, "partlyProved": 2, "proved": 3,
        "provedRefined": 4, "refuted": 4}
F = "Fable %s (" % STAMP
PATCH = {
 1337: ("provedRefined",
   ["flipTrap", "flipTrap_satisfiable", "flipTrap_solutions_far", "flipTrap_boundary_trap",
    "flipTrap_trap_general", "trapCopies_trapped"],
   F + "§95, §97): now PROVED in Lean and strengthened twice. The 31-clause example is minimised to `flipTrap` "
   "(eight variables, nine clauses, satisfiable by `decide`); every satisfying assignment has at least four true "
   "variables, so no change of at most three Boolean coordinates reaches a solution, and by the box minimum "
   "principle the energy stays at least one on the WHOLE three-coordinate subcube of the box through that vertex, "
   "not merely at its corners. The obstruction scales: the k-fold copy has 8k variables, 9k clauses, trapped "
   "energy exactly k and no descending at-most-three-coordinate move at all. Reparameterizing the boundary does "
   "not rescue the sign flip; the failure is of the move set, not of the chart."),
 1006: ("provedRefined",
   ["doubleXor", "doubleXor_satisfiable", "doubleXor_energy", "doubleXor_interior_trap"],
   F + "§95): the pair-flip escape is REFUTED as a universal step. `doubleXor` is satisfiable, its centroid has "
   "energy exactly one (the decodability threshold) and its energy is CONSTANT one on every one- and "
   "two-coordinate subcube of the box, so every first and second difference vanishes there and the direction "
   "e_i - sign(H_ij) e_j does not exist. Only a genuine three-coordinate move escapes: the diagonal gives "
   "1 - t^3/2. The decoder half of the row stands; the pair-flip half is false as displayed."),
 1021: ("provedRefined",
   ["doubleXor_interior_trap", "doubleXor_energy"],
   F + "§95): the escape that was to rescue the stuck start is refuted on a satisfiable instance. At the "
   "`doubleXor` centroid the energy is exactly one with ALL pair coefficients zero, so there is no pair-flip to "
   "iterate and no second-order direction to compute. The polynomiality of that route is therefore not merely "
   "open: the route itself fails."),
 1030: (None,
   ["SparseDropConstant", "sparseDropConstant_false", "flipTrap_interior_drop_small"],
   F + "§96): the positive uniform drop is now REFUTED outright rather than left unproved. For every c > 0 there "
   "is a strictly interior point of a satisfiable instance, of energy at least one half, at which no "
   "at-most-three-coordinate box move lowers the energy by c. A hitting-time bound from a uniform drop therefore "
   "has no instance-independent form."),
 1333: (None, ["sparseDropConstant_false"],
   F + "§96): the interior strict descent proved here cannot be upgraded to a uniform drop. For every c > 0 "
   "`sparseDropConstant_false` exhibits a strictly interior point of a satisfiable instance, of energy at least "
   "one half, whose best at-most-three-coordinate box move gains less than c."),
 1334: (None, ["sparseDropConstant_false"],
   F + "§96): same caveat as B-133. The negative order exists at interior points but its size has no "
   "instance-independent positive lower bound."),
 1339: (None, ["sparseDropConstant_false", "flipTrap_interior_drop_small", "trapCopies_trapped"],
   F + "§96, §97): sharpened from inverse-polynomial to CONSTANT, and from a fixed-size family to all k. The drop "
   "fails to reach any fixed c > 0 at a strictly interior point of energy at least one half on a single "
   "satisfiable eight-variable instance, and the all-k family has trapped energy k with no descending "
   "at-most-three-coordinate move whatsoever."),
 1486: (None, ["doubleXor_interior_trap"],
   F + "§95): the disjunction is attained in its FIRST branch on a satisfiable instance. At the `doubleXor` "
   "centroid the energy is constant one on every one- and two-coordinate subcube, so the Hessian vanishes "
   "identically there and no negative eigenvalue exists."),
 1488: ("provedRefined", ["doubleXor_interior_trap"],
   F + "§95): as displayed the claim is FALSE for the bare energy. It asserts that every interior critical point "
   "is a strict unstable saddle of curvature at most -lambda < 0, escapable by one eigenvector computation; at "
   "the `doubleXor` centroid the energy is identically one on every one- and two-coordinate subcube, so the "
   "Hessian is ZERO and there is no negative curvature direction to compute, while the energy sits at the "
   "decodability threshold. Sonnet's proof for the radially shifted energy stands and is the correct form."),
 1490: ("provedRefined", ["doubleXor_interior_trap"],
   F + "§95): the shifted statement is exact. For the UNSHIFTED energy the second-order escape is refuted: at the "
   "`doubleXor` centroid the most negative eigenvector gives no descent because the Hessian is zero while the "
   "energy is one. The escape is conditional on the radial shift, not universal."),
 1495: (None, ["doubleXor_interior_trap", "doubleXor_energy"],
   F + "§95): strengthened. The earlier counterexample stalls at energy one half; `doubleXor` stalls at energy "
   "EXACTLY one with every pair coefficient zero, so the stall occurs at the decodability threshold itself and "
   "the min-eigenvalue step has nothing to act on."),
 1499: ("provedRefined", ["doubleXor_interior_trap"],
   F + "§95): the identity v^T H v = -2|H_ij| is proved and stands. Its universality is refuted: on the "
   "satisfiable `doubleXor`, at a point of energy exactly one, ALL pair coefficients vanish, so the prescribed "
   "two-sparse direction is not a descent direction anywhere on that subcube and the O(1) escape never fires."),
 1470: (None, ["sparseDropConstant_false", "weighted_escape_beats_sparse_trap"],
   F + "§96): path C-1 is now constrained from below by a Lean theorem. Its keystone, a size-independent "
   "per-step drop for at-most-three-sparse box moves, is FALSE for every c > 0, even at strictly interior points "
   "of energy at least one half. C-1 survives only with clause weights or memory, where the same trapped vertex "
   "is escaped by a SINGLE coordinate move once the violated clause is charged four times."),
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
    have = re.findall(r'``([A-Za-z0-9_'"'"'.]+)', names)
    for nm in addnames:
        if nm not in have:
            have.append(nm)
    st = status
    if newst and RANK[newst] > RANK[status]:
        st = newst
    return "⟨%d, %s, [\n%s],\n    \"%s %s\"⟩" % (idx, st, wrap(have), note.rstrip(), addnote)

src = ent.sub(repl, src)
missing = set(PATCH) - done
assert not missing, missing

# ---------- change log ----------
LOGMARK = "=" * 80 + "\n-/"
i = src.rfind(LOGMARK)
assert i > 0
entry = """%s  Fable  Sections 95, 96, 97 (EUREKA XIV to XX): the box minimum principle (a weighted energy at
    least c at every Boolean vertex of a face is at least c on the face), the INTERIOR witness `doubleXor`
    (satisfiable; centroid energy exactly 1; energy constant 1 on every one- and two-coordinate subcube; diagonal
    1 - t^3/2), the BOUNDARY witness `flipTrap` (satisfiable; 8 variables, 9 clauses from rust/search_flip_minima.rs;
    all solutions at Hamming distance at least 4; energy at least 1 on every three-coordinate subcube through the
    all-false vertex), the SHARPNESS of the gap-one threshold (the unsatisfiable full cube attains exactly 1 at its
    centroid), the sup-norm Lipschitz constant (3/2)*M for the total energy, the REFUTATION OF THE KEYSTONE
    CONSTANT-DROP HYPOTHESIS for every c > 0 at strictly interior points of energy at least 1/2, the WEIGHTED
    escape of that same trap by a single coordinate move, the general (released-set) form of the trap, and the
    all-k family of 8k variables and 9k clauses with trapped energy exactly k and no descending
    at-most-three-coordinate move at all.  Ledger rows 1006, 1021, 1030, 1333, 1334, 1337, 1339, 1470, 1486, 1488,
    1490, 1495, 1499 patched (B-006, B-021, B-137, sheet 003 claims 088, 090, 099 flipped to provedRefined).
    Verified against the `Base` prefix module and as three imported modules; 54 new declarations.  [Fable]
""" % STAMP
src = src[:i] + entry + src[i:]

open(LEAN, "w", encoding="utf-8").write(src)
print("assembled; file lines:", src.count("\n") + 1)

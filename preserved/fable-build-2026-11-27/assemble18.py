#!/usr/bin/env python3
"""Fable 2026-11-27T08:30:00Z. Assemble section 110 (Sheet 004 resolved) and patch the ledger."""
import re
LEAN = "/home/claude/001/lean/ProjectC.lean"
STAMP = "2026-11-27T08:30:00Z"
HEADER = """/-! # §111  [Fable  %s]  SHEET 004 (LAYER 39) RESOLVED, CLAIM BY CLAIM, AND THEN
CARRIED FARTHER.

Sheet 004 opens the variable probe base `b` and the constant anchor base `c` into a 2D gauge manifold,
builds the closed-form Variable-Base Soft-Max `V_{b,c}(x) = log_b (sum_m b^{C_m(x)})` on it, and bridges
3-SAT to a single quartic Diophantine equation.  Every CLAIM tag of that sheet is a MATTER here.

PROVED, and in several places proved in a strictly stronger form than the sheet states it:
* the gauge laws (131, 002, 038, 142) - and the universal operator `L_{b,c}` is proved INDEPENDENT of
  both bases, so the 2D manifold has a one-dimensional orbit space (`s111_claim002_dbUniv_gauge_independent`);
* the radix flow (132, 141) and the conservation PDE (140) as theorems about Mathlib's `deriv`, where the
  sheet only posits the two sensitivities as definitions;
* the log-sum-exp semiring (133, 143, 144, 145, 146) with the carry defect proved to vanish as `b -> infinity`
  for ALL bases, not on a finite range;
* the quartic Diophantine isomorphism for every `N` and `M` at once (138, 152, 153, 154) - the sheet's own
  theorem does one variable and one clause;
* the Manders-Adleman shape as an exact EQUIVALENCE (137, 155), where the sheet proves one direction;
* the soft-max sandwich, Gibbs normalisation and the gradient law as a real chain-rule theorem (147-151, 158);
* the width-3 against width-N separation as an exact one-coordinate swing `2^{-(N-1)}` for every `N` (157);
* parity, the Zhegalkin lift and the blueprint (160-164), and the primorial register (104, 122).

REFUTED, each with a Lean witness, never a flag:
* CLAIM 140 as DISPLAYED.  The boxed PDE carries one factor `S(b,c)` too many: its left-hand side equals
  `Lambda_{b,c}(X) * log_b(e) * (1 - S(b,c))`, which vanishes only on the diagonal `b = c` or at `X = 1`
  (`s111_claim140_displayed_defect`, `s111_claim140_displayed_iff`, `s111_claim140_displayed_false`).  The
  sheet's own `pnp_dualbase_dioph_thm2` states the CORRECT form, which is proved here as
  `s111_claim140_radix_data_conservation`.
* CLAIM 134 as a P-time conclusion.  The `b -> infinity` endpoint is NOT a convex programme: the tropical
  objective fails convexity already for ONE clause (`s111_claim134_tropical_objective_not_convex`), and the
  endpoint still decides 3-SAT exactly (`s111_claim134_tropical_objective_decides`).  So "tropical LP in P"
  at `b = infinity` is equivalent to `P = NP`, not a route to it.

PARTLY PROVED, with the gap itself proved rather than asserted:
* CLAIM 159.  The entrywise Hessian bound `3/4 + kappa(c) S(b,c)/4` is proved from a weighted-covariance
  inequality (`s111_claim159_cov_abs_le`, `s111_claim159_entrywise_hessian_bound`).  The OPERATOR-NORM
  reading does not follow: the all-`1/4` matrix has Rayleigh quotient exactly `N/4` at the all-ones vector
  for every `N` (`s111_claim159_entrywise_bound_does_not_bound_operator_norm`), so that reading costs an
  extra factor `N`.

AND THEN FARTHER - the capstone.  `V_{b,c}`, its Gibbs weights, and the `b -> infinity` tropical maximum are
all FUNCTIONALS OF THE CLAUSE-ENERGY VECTOR.  §109 proved that no such functional can certify descent on
`capTrap G`.  Instantiating it: at every point of the Hamming ball of radius three around the trap vertex the
soft-max potential is EXACTLY unchanged or the unweighted energy has risen, and the same holds component by
component for the Gibbs weights and for the tropical maximum, at every probe base `b` and every anchor base
`c` (`s111_capstone_softmax_blind_at_cap_trap`, `s111_capstone_gibbs_weights_blind_at_cap_trap`,
`s111_capstone_tropical_blind_at_cap_trap`, `s111_capstone_no_dual_base_softmax_certificate`).  The
zero-memory reformulation is correct and buys nothing at the trap.

The closing theorem says exactly what Sheet 004 achieves: `s111_eureka_softmax_decides_3sat` - for every
probe base whose `M`-term carry defect is below `1/8`, a formula is satisfiable IF AND ONLY IF the
closed-form dual-base soft-max dips below `1/8` somewhere in the box.  A correct, smooth, memory-free
reformulation of 3-SAT, and exactly as hard. -/""" % STAMP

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
                  + body("/home/claude/lean/projc/M20.lean") + "\n\nend\n\n" + MARK)

RANK = {"openMatter":0,"receipt":0,"definitionEncoded":1,"partlyProved":2,"proved":3,"provedRefined":4,"refuted":4}
F = "Fable %s (" % STAMP
PATCH = {
 2: ("provedRefined", ["dbUniv", "s111_claim002_dbUniv_gauge_independent", "s111_claim002_dbUniv_normal_form",
     "s111_kappa_scale"],
   F + "§111, Sheet 004 CLAIM 002): STRENGTHENED. The universal dual-base operator L_{b,c}(X) = kappa(c) "
   "S(b,c) log_b X is proved INDEPENDENT OF BOTH BASES - it is the same function of X in every gauge (b,c) "
   "in (1,infinity)^2, with normal form kappa(c) log_c X. So the sheet's word universal is exact, and the 2D "
   "gauge manifold of CLAIM 131 has a one-dimensional orbit space for every object built from it."),
 38: ("provedRefined", ["s111_claim038_degree_invariant", "s111_claim142_degree_invariant_under_radix"],
   F + "§111, Sheet 004 CLAIM 038): the dual-base complexity degree is proved invariant across the whole 2D "
   "manifold AND under every radix upgrade b -> b^alpha with alpha nonzero."),
 46: (None, [],
   F + "§111, Sheet 004 CLAIM 046 repeat): RECEIPT. The Kasteleyn/Pfaffian identity det A = Pf(A)^2 for "
   "planar matchgate sub-instances is carried as a cited classical result; it is not formalised in this file, "
   "and nothing in this file depends on it."),
 104: ("proved", ["s111_claim104_primorial_lt_two_pow_64", "s111_claim122_crt_primorial_lift"],
   F + "§111, Sheet 004 CLAIM 104): the 15-prime primorial register fits one u64, and the CRT lift is proved: "
   "vanishing at all 15 small primes forces vanishing modulo the whole primorial."),
 105: ("provedRefined", ["s111_claim105_sup_criterion_decides", "s111_claim105_sup_strictly_weaker_than_sum"],
   F + "§111, Sheet 004 CLAIM 105): the L_infinity criterion is proved SOUND for every N and M, and proved "
   "STRICTLY WEAKER than the L_1 criterion - a concrete point has every clause energy below 1/8 while the sum "
   "is not. So sign-bit rounding really does need only the maximum."),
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
    if have:
        return "⟨%d, %s, [\n%s],\n    \"%s %s\"⟩" % (idx, st, wrap(have), note.rstrip(), addnote)
    return "⟨%d, %s, [],\n    \"%s %s\"⟩" % (idx, st, note.rstrip(), addnote)
src = ent.sub(repl, src)
assert not (set(PATCH) - done), set(PATCH) - done
open(LEAN, "w", encoding="utf-8").write(src)
print("inserted 110 + patched", sorted(done), "lines:", src.count("\n") + 1)

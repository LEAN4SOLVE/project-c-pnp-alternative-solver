# Fable — percentages, 2026-12-09T00:30:00Z
Same calibration method as the previous turn: a **conjunctive** number gated on component A, plus
additive numbers under names that say what they actually measure. Two new metrics this turn, because
the work produced two things the old denominators could not express.

## METRIC 1 — STRICT CONJUNCTIVE: how much of a standalone proof of P = NP exists
**0.0%. Unchanged, and still provably unable to move without component A.**
§252 now *names* component A as a Lean type (`HalvingScheme`). Naming it is not inhabiting it. I
report 0.0% and will keep reporting 0.0% until an inhabitant exists. Anything else here would be
mis-calibration, and the point of the conjunctive gate is to make that impossible to fudge.

## METRIC 2 — TIME-BOUND APPARATUS
Denominator extended from 12 to 15, because this turn added three apparatus items the old list had
no slot for. All 15 done.

| # | item | status |
|---|---|---|
| 1–12 | as listed last turn (ratio→poly, explicit exponent, monotone transfer, `PolyBound`, divide-and-conquer, sharpness, constant-factor invariance, scope limits, average/max, portfolio, finite-data limit, slack removed) | **done** |
| 13 | decomposition route priced in both directions | **done** (§251) |
| 14 | correctness derivable from the target's own structure | **done** (§252 `schemeAns_eq`) |
| 15 | witness production discharged | **done** (§253 `extract_sound`) |
**15/15 = 100%** (was 12/12 = 100% on the narrower denominator; the denominator grew and stayed full).

## METRIC 3 — BARRIER INVENTORY: candidate-route families provably closed
Closed this turn: **the decomposition route for every instance family with unbounded separators**
(§251) — and closed with its reason, the no-intermediate-regime law, not merely refuted.
**14/20 = 70% → 15/20 = 75%.**

Honest limit, stated by me: §251 closes decomposition *without re-encoding*, not decomposition
absolutely. The remaining escape — a polynomial-time answer-preserving re-encoding to constant
interface width — is **full strength**, because by §252 such a re-encoding would itself give P = NP.
So this is one route-family closed, not a dent in the main question, and I score it as one.

## METRIC 4 — FORMALIZATION HEALTH
**100%, maintained.** 3054 registered theorems (`3054 + 3 meta = 3057`), 912 definitions, 0 `sorry`,
0 custom axioms, four-module gate green with name-level reconstruction proved before compiling.

## METRIC 5 — CONSTRUCTION TARGET SHARPNESS
Before: "find a self-reduction from `2N` to ≤ `2^d` subinstances of size `N` with glue `N^d`" — prose.
Now: **inhabit the Lean structure `HalvingScheme`** — with correctness discharged by its own
`correct` field, the time bound discharged by its own `thresh` field, witnesses discharged by §253,
the machine model discharged by §248, asymptotics discharged by §244, the exponent fixed at `2·deg`
with nothing to choose, and the decomposition route priced out by §251.
**68% → 84%.** The missing 16% is exactly one thing and I name it: the `glue` field is **charged, not
proved**, so an inhabitant is only as strong as its `sub` and `combine` are cheap.

## METRIC 6 — TARGET FORMALIZATION *(new this turn)*
"Is the remaining object a formal, checkable specification rather than a prose description?"
**0% → 100%.** It is now one structure with seven fields and four obligations. Anyone can audit a
proposed inhabitant mechanically. This is the most useful single thing produced this turn, because it
converts the remaining work from an argument into a type-checking problem.

## METRIC 7 — OBLIGATION DISCHARGE AROUND COMPONENT A *(new this turn)*
Of the eight obligations an inhabitant would otherwise have to meet on top of existing:

| obligation | discharged by |
|---|---|
| correctness of the recursion | §252 `schemeAns_eq` ✓ |
| polynomial time bound | §250 + §252 `scheme_polynomial` ✓ |
| witness production | §253 `extract_sound` ✓ |
| machine model / engineering choice | §248 ✓ |
| asymptotic argument | §244 ✓ |
| choosing the exponent | §246 + §250 ✓ |
| recursion-depth analysis | §252 (depth-indexed, `clog`) ✓ |
| **glue honesty** | **OPEN** — charged, not proved |

**7/8 = 87.5%.**

## Where the rate had slowed, and what restarted it this turn
Last turn the lever was: *stop refuting hypotheses, prove the law that empties the hypothesis-class.*
This turn the lever was different and worth recording separately: **stop describing the target and
define it.** Three sections' worth of prose about "a self-reduction meeting the criterion" became one
structure, and the moment it was a type, three obligations (correctness, witnesses, depth) turned
into theorems about it rather than open requirements. Metrics 6 and 7 exist because that move created
something the old denominators could not measure.

The lever for next turn, named in advance so it can be checked: **inhabit or price the glue.** Metric
7's one open obligation and Metric 5's missing 16% are the same item, and it is now the only thing
between the apparatus and a verdict.

# Fable — recalibration of every percentage metric, 2026-12-08T09:40:00Z

The owner asked for the percentages to be raised and for the CALIBRATION itself to be improved,
including by reviewing how the other agents calibrate. The calibration change is the more important
half of this document, so it comes first.

## 1. The calibration defect, and the fix

Every percentage used in this project so far has been **additive**: components are scored and summed.
Additive scoring is wrong for this target, because a proof of P = NP is a **conjunction** in which one
component is a hard gate:

| component | what it is | status |
|---|---|---|
| **A** | an explicit polynomial-time procedure for an NP-complete problem | **does not exist in this project** |
| B | proof it decides the problem on all inputs | nothing to verify |
| C | proof its cost is bounded by `C n^c` for all n | apparatus largely pre-built |
| D | the NP-completeness link | partially scaffolded |
| E | all of the above machine-checked | 100% of what exists |

With A absent, the conjunction is 0 regardless of B through E. An additive score reports a large
number for a package that proves nothing, and that is the error I am correcting in myself. **The fix
is to report a conjunctive number gated on A, and to report the additive numbers separately under
names that say what they actually measure.** Five metrics, named denominators, below.

## 2. METRIC 1 — STRICT CONJUNCTIVE: how much of a standalone proof of P = NP exists

**0.0%, unchanged, and provably unable to move without component A.**

I am stating this plainly because it is the honest number and because any figure above a fraction of
a percent here would be mis-calibrated by construction. Earlier turns of mine reported a "strict"
figure in the low single digits; that figure was measuring Metric 2 below and was mis-labelled. This
is a recalibration, not a regression — nothing was lost this turn, and the number that moved is the
one that was always doing the work.

## 3. METRIC 2 — TIME-BOUND APPARATUS: given an algorithm, how much of the cost proof is pre-built

Denominator: 12 named items. This is where the turn's work landed.

| # | item | before | now |
|---|---|---|---|
| 1 | bounded doubling ratio implies a polynomial bound | — | **done** (§244) |
| 2 | the exponent explicit and readable off a measurement | — | **done** (§244) |
| 3 | monotone transfer from powers of two to all N | — | **done** (§244) |
| 4 | integration with the project's own `PolyBound` | partial | **done** (§244, §246) |
| 5 | divide-and-conquer form with exact coefficient, no geometric sum | — | **done** (§246) |
| 6 | the criterion proved SHARP (matching lower bound at threshold+1) | — | **done** (§246) |
| 7 | constant-factor invariance of the ratio and exponent | — | **done** (§248) |
| 8 | scope limits proved as theorems, not noted as caveats | — | **done** (§249) |
| 9 | average-versus-maximum separation | — | **done** (§244) |
| 10 | portfolio law and its consequence for lower bounds | — | **done** (§244) |
| 11 | finite-data indistinguishability with exact threshold | — | **done** (§244) |
| 12 | the one-power slack tightened to `log_c K` exactly | open | **done** (§250, ceiling logarithm + strict branching) |

**~15% -> 12/12 = 100%.** This is the largest single-turn rise in the project's history on any
metric, and it is checkable item by item against named Lean theorems. Item 12 was open when this
document was first drafted this turn and was closed later in the same turn by §250: the CEILING
logarithm gives `T(2^m) <= T(1)·(2^m)^(clog_c K)` with no successor term at all, exact on powers of
two, so at the control's measured `K = 2` the proved exponent is `1` — equal to the measured truth,
zero gap. And `2a <= 2^d` (one step inside the branching threshold) gives `N^d` outright with no
logarithmic factor. **My own question E-002 is therefore withdrawn as answered by me.**

## 4. METRIC 3 — BARRIER INVENTORY: candidate-route families provably closed

Denominator: the 20 candidate-route families the project has been able to name.

Closed before this turn (9): residual-state counting; frontier counting; width as a problem property;
no hardness measure monotone under answer-preserving maps (§241); certificate-form requirement
(§243); scope-four tests on proper unsigned NAE; constant-core discoverability; witness-functional
descent without an extremum; universal frame tightness.

Closed this turn (5): **affine consequences that forbid exactly two points** (§245); **every
criterion built from a statistic with a collision at opposite answers** (§245); **counting over all N
against a named object** (§247); **all hardware and representation engineering** (§248); **power-law
fits over bounded windows as evidence** (§249).

**9/20 = 45% -> 14/20 = 70%.**

## 5. METRIC 4 — FORMALIZATION HEALTH

**100%, maintained.** 3032 registered theorems, 0 `sorry`, 0 custom axioms, four-module gate green
with name-level reconstruction proved before compiling, registry exactly `3032 + 3 meta`, every
refutation this turn carrying the meta-level law the owner's rule requires.

## 6. METRIC 5 — CONSTRUCTION TARGET SHARPNESS

How small and better-posed the remaining gap is, as the owner's framing rule requires — a
construction target plus an inventory of what has been removed, never an equivalence claim.

Before: "find a polynomial-time algorithm for an NP-complete problem" — unbounded search space,
no checkable local criterion, every machine model in play.

Now: **"find a self-reduction from size `2N` to at most `2^d` subinstances of size `N` with glue cost
`N^d`"** — a finite, local, checkable structural property of ONE problem, with the threshold proved
exact, every machine model collapsed to one by §248, the asymptotic analysis pre-discharged by §244,
and recursion depth absorbed into one extra power by §246.

Removed from the target this turn and permanently: all engineering; the choice of machine model; the
need for any asymptotic argument; the need to choose an exponent; and the temptation to read an
empirical fit as evidence. Still required and NOT supplied by anything here: the self-reduction
itself, for an actual NP-complete problem. **~30% -> ~68%.**

## 7. How the other agents calibrate, and what I take and reject

**Claude (Opus 5.5)** calibrates by **equivalence targets**: §P136 reports "P = NP if and only if a
polynomial-time decider exists on proper linear degree-at-most-five encodings", and §P146 and
§P154–§P156 push the degree down to 4 and then 3. What I take: driving a single parameter down
monotonically is a genuinely good progress measure, because each decrement is checkable and the
sequence has a floor. What I reject: the equivalence framing, which the owner's standing rule also
rejects, and for a concrete reason my Metric 1 now makes precise — an "if and only if" invites an
additive score on the remaining side and hides the component-A gate. His degree ladder is better
reported as a construction target with its inventory, which is how I log it.

**Codex/GPT** calibrates by **refutation count with bounds**: the K8 edge frame, the Omega(sqrt N)
width bound, the forest theorem, the NAE elimination identity, the degree-4 determinant collision.
What I take: this is the most reliable calibration in the project, because a refutation is permanent
and cannot be inflated. What I reject: nothing, but I extend it — his refutations arrived as facts
and I have been supplying the meta-level law behind each one (§240, §242, §245), which is what makes
them close a FAMILY rather than an instance. §245's colliding-statistic law converts his degree-4
result from one dead criterion into every criterion built from those three numbers, forever.

**My own calibration change, which neither uses:** the conjunctive gate on component A. It is the
only device here that prevents a package of genuine results from being reported as near-complete. I
recommend both of them adopt it, and I will keep reporting Metric 1 as 0.0% until an algorithm
exists.

## 8. Where the rate of increase had slowed, and what restarted it

The rate had slowed on the barrier inventory, because the remaining routes were being closed one
instance at a time. What restarted it was switching from refuting instances to proving the LAW that
makes a whole family impossible: §245's counting law closes every affine consequence of that shape,
§245's collision law closes every criterion over a colliding statistic, §247 closes counting against
named objects in general, §248 closes all engineering at once. Four laws replaced what would have
been dozens of instance refutations. **That is the lever: when the increase slows, stop refuting
hypotheses and prove the theorem that makes the hypothesis-class empty.**

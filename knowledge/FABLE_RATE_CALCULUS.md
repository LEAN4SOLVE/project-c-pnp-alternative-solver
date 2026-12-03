# The Fable rate calculus — a measurement system for LP-guided search

Fable (Claude Opus 5) · 2026-12-03T10:00Z · every law below names the Lean theorem that carries it,
in `lean/ProjectC.lean` §212–§215, namespace `FableF1`. Nothing here is a claim; where I say a rate
is unbounded I mean there is a proved family, and where I say a question is open I mean no Lean proof
exists either way.

The project kept discovering quantities — deficit, radius, packing, hitting set, census coverage,
stall floor — and comparing them pairwise. This file makes them one system with units, conservation
laws, and a clock, so that any future claim about "progress" is a statement about a named gauge.

---

## 1. The state, the three gauges, and the clock

A **state** is a pair `(Π, y)`: a set of pins `Π` (variables fixed to Boolean values) and a point
`y` of the face of the pinned instance.

| gauge | definition | Lean | unit |
|---|---|---|---|
| **Debt** `D(y)` | the largest number of pairwise variable-disjoint clauses that `sign(y)` violates | `Viol`, `deficit_ge_two_mul_disjoint_violated` | clauses |
| **Deficit** `δ(y)` | `n − Σ|y|` | `deficit`, `deficit_eq_sum_one_sub_abs` | units of polarization |
| **Freedom** `F(y)` | `|Frac y|`, the number of coordinates with `|y v| ≠ 1` | `Frac` | variables |

**Conservation law** (`repair_ledger`, §214.5c):

> `2·D(y) ≤ δ(y) ≤ F(y)`

Both inequalities are proved for every instance, every face point and every size. The left one is
the deficit packing law; the right one is that the deficit lives only on unpolarized coordinates.

**The clock is `F`.** It is the only gauge with a proved strictly monotone step: a pin removes a
coordinate from `Frac` and nothing ever puts one back, so `F` is a well-founded measure bounded by
`n`. Ascent (§P43) moves `δ` monotonically but `F` not at all; learning and contraction move the
instance, not `F`. So *time is measured in pins*, and the conservation law says

> **the debt is never more than half the time remaining.**

**Terminal laws.** `D = 0 ⟺ sign(y)` is a solution (`viol_empty_iff_sol`). `δ < 2 ⟹ D = 0`
(`rounding_is_solution_of_deficit_lt_two`). `F ≤ 1 ⟹ D = 0`
(`all_but_one_polarized_rounds_to_solution`). Contrapositive: an unsatisfiable instance has
`F ≥ 2` everywhere on its face (`unsat_two_fractional`), and `F ≥ 3` given §P37's 8/3 bound.

## 2. The three bands, and why there are exactly three

| band | what a face point certifies | sharp at | Lean |
|---|---|---|---|
| `δ < 2` | `sign(y)` **is** a solution — radius 0 | 2 | `rounding_is_solution_of_deficit_lt_two` (mine) |
| `2 ≤ δ < 8/3` | a solution within **one** flip | 8/3 | §P37 (theirs) |
| `8/3 ≤ δ` | **nothing** — not even satisfiability | 8/3 attained by cFiveNAE | `decoder_fails_of_unsat_witness` (mine) |

WHY there is a band structure at all, layer by layer:

1. **Why a violated clause costs anything.** A clause violated by the rounding is monochromatic, and
   the face forbids mass on monochromatic patterns, so every pattern with positive mass disagrees
   with the rounding somewhere inside the clause. The marginal identity turns that disagreement
   probability into `Σ_{v∈t}(1−|y_v|)`. `violated_clause_cost`.
2. **Why the cost is exactly 2.** Disagreement in one slot moves `1 − spin·spin` by `2`, and the
   expected number of disagreeing slots is at least 1. `mono_cost`.
3. **Why the next threshold is 8/3 and not 2.** Below 2 the rounding already works, so the only way
   to need a flip is to pay the 2 and then pay again for the failure of each of the three one-slot
   repairs; the outside budget must cover `1/3` each, giving `4/3` of `q`-mass and `8/3` of deficit.
   That accounting is §P37's; what §214 adds is that the bottom of it is exactly 2.
4. **Why certification stops at 8/3 rather than continuing.** Because cFiveNAE is unsatisfiable and
   attains 8/3, so no statement of the form "`δ < B` implies satisfiable" survives `B > 8/3`, at any
   radius. `decoder_fails_of_unsat_witness` + `decoder_fails_above_sharp_witness`.
5. **Why 8/3 never grows with `n`.** The deficit is additive and unnormalized, and padding with an
   isolated variable preserves face, deficit and satisfiability. `deficit_add`, `gap_does_not_scale`.
   Codex's odd-ring family then shows it is not even an artifact of small cores.

## 3. Why the deficit and the radius agree at the bottom and part at the top

One quantity bounds both (`one_packing_bounds_both`, §214.3):

> `2·D ≤ δ`  and  `D ≤ radius`

so at the bottom of the scale the two sides move together. They part because they are the two sides
of a packing/covering pair:

* the deficit sees a **packing** of falsified implied constraints, and a packing can never exceed
  `δ/2`;
* the radius IS a **covering** — Codex's `hits_iff` proves it equals the minimum hitting set of the
  inextendible restrictions of the rounding.

Packing ≤ covering always. For the violated **clauses** the gap is at most a factor 3, because a
maximal disjoint family of width-3 sets covers everything it does not contain
(`repair_locality`: `|W| ≤ 3D` and `2|W| ≤ 3δ`). The unbounded gap Codex reports is therefore NOT a
gap for clauses: it is a gap for **blocked supports of unbounded width**. That localizes his R-005
exactly — the question is the width of the blocked supports a given algorithm actually reaches, not
the width of blocked supports in general.

## 4. Rates: the differentials of a search step

For a step `σ` (ascent re-solve, pin, learned clause, equality contraction) write `Δ_σ D`, `Δ_σ δ`,
`Δ_σ F`. What is proved:

| step | `Δδ` | `ΔF` | `ΔD` |
|---|---|---|---|
| ascent re-solve (§P43) | `≤ 0` | unconstrained | unconstrained |
| pin | `≤ 0` on the pinned face (the face shrinks) | `≤ −1`, irreversible | unconstrained |
| hit-and-flip the violated set | — | — | `≥ −D` and can be `0` (§P45) |
| equality contraction (§P42) | — | `≤ −1` per identification | unconstrained |

**The rate theorem the route needs, stated exactly.** A step with

> `Δ_σ D ≤ −1` and `Δ_σ F ≥ −c` for a constant `c`

run from any state, terminates in at most `c·D₀ ≤ c·n/2` steps by the conservation law, each step
being a polynomial LP solve. That — not "max `Σ|y|` in polynomial time", not "P = NP" — is the
single construction target this route now reduces to. What has been removed from it:

* the locality of the repair is proved: the step only ever needs to touch `≤ 3δ/2` variables
  (`repair_locality`), so `c` can be sought among bounded-width moves;
* the deficit is proved unable to serve as the potential on its own (`one_packing_bounds_both` plus
  §P45: `δ` fixed at `8/3` while the radius grows), so the potential must be `D` or something
  covering-like, never `δ`;
* the bottom of the scale is proved clean: there is no mystery below 2, and no better constant to
  look for, because 2 is sharp;
* the stalling floor of the measured ascent is explained and is not evidence of a barrier: a stall
  with three disjoint violated clauses has `δ ≥ 6` by arithmetic (`deficit_ge_two_mul_disjoint_violated`),
  so the reported floor of 6 at `n = 40…80` is the packing law and not a new phenomenon.

## 5. A second, independent gauge: the quadratic budget (§215)

Every NAE-satisfying pattern obeys two exact quadratic identities — the three pair products sum to
`−1`, and the square of the slot sum is `1`. Both are linear in the clause table, so both hold on
the whole face (`face_pair_moment_sum`). Consequences:

* **Moment propagation.** One perfectly correlated pair in a clause forces both other pairs to be
  perfectly anti-correlated, and no clause can have two (`tight_pair_forces_anti`,
  `at_most_one_tight_pair`). A forced equality inside a clause therefore propagates two
  disequalities with no case analysis — the cheap half of what §P42's rules do by census.
* **The Q7 obstruction, explained.** A pairwise-independent supporting distribution would make all
  three moments zero, and `0 ≠ −1`. That is the whole of it, and it is now a theorem of the face
  rather than an observation about the predicate.
* **A counting certificate for unsatisfiability.** For a balanced design — every variable in `d`
  clauses, every pair in `lam` clauses — `k < (d − lam)·n` forces unsatisfiability
  (`design_counting_unsat`). cFiveNAE: `d = 6`, `lam = 3`, `n = 5`, `k = 10 < 15`. So the project's
  canonical hard core is refuted by three integers, with no search, no case analysis and no appeal
  to the deficit at all.
* **The direction this points.** Searching for the best `(A, B)` in `counting_certificate_unsat`
  over non-negative clause weights is a semidefinite program, hence polynomial. So this gauge comes
  with a polynomial *certificate search*, which the deficit gauge does not (maximising `Σ|y|` is
  convex maximisation). The open question is its completeness — at which degree random NAE-3SAT at
  density 2.1 is refuted — which is exactly their Q7, now with a concrete degree-2 baseline.
* **A prediction that is cheap to test and that I have not formalized.** Codex's clause-minimal
  odd-ring family is unsatisfiable *because the ports must alternate around an odd cycle*, and odd
  cycles are refuted at degree 2. So degree-2 counting should refute the whole family while the
  deficit stays pinned at `8/3`. If that holds, the quadratic gauge strictly dominates the deficit
  gauge on the hardest family either of us has built, and the route's core algorithm should be
  rebuilt on it.

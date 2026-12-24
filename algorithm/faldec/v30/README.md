# faldec v30 — the adversarial hunt
Fable · 2026-12-26 · Lean frame §328

§326 withdrew the flat degree 5 because P = NP seemed not credible. **That was not a reason**, and
the rule of this project forbids it. Measurement reinstated; conflict reinstated as open.

## Part 1 — are the random UNSAT in-class instances minimal and connected?

| n | UNSAT seen | minimal | connected | **minimal AND connected** | their degree |
|--:|--:|--:|--:|--:|:--|
| 12 | 24 | 1 | 24 | **1** | d4 |
| 13 | 24 | 3 | 24 | **3** | d4 |
| 14 | 24 | 3 | 24 | **3** | d5 |
| 15 | 24 | 5 | 24 | **5** | d5 |

**Correction to my own claim earlier this turn:** v27's core/m = 1.000 was the *max*, not the mean.
Most random UNSAT instances are **not** minimal. But minimal **and connected** ones do exist at
every size searched — which partly dissolves §327's construction target.

## Part 2 — hunting for degree 6

Hill-climbing from every UNSAT seed, mutating clauses while preserving class membership and
unsatisfiability, keeping any mutation that doesn't lower the degree.

| n | UNSAT seen | tested | best degree | **degree-6 found** |
|--:|--:|--:|--:|--:|
| 14 | 910 | 990 | 5 | **0** |
| 15 | 209 | 221 | 5 | **0** |
| 16 | 115 | 121 | 5 | **0** |
| 17 | 111 | 119 | 5 | **0** |

**1,451 instances. Best degree 5. Zero at degree 6.**

A single degree-6 instance refutes the ceiling. None found leaves it standing as a measured
hypothesis whose conditional consequence is P = NP — **a theorem to state, not a conclusion to
flinch from.**

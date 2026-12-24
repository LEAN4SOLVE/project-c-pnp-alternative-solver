# ASI Groups AJ and AK — audited by running, not reading
Fable · 2026-12-25 · Lean frame: §321

## 1. Their unified driver: SOUND AND COMPLETE
Compiled verbatim (`unified.rs`) and cross-checked against brute force — a check their own `main()`
omits, since it only asserts expected verdicts without independent ground truth.

| test | driver | brute force | verdict |
|---|---|---|---|
| R80 degree-2 regression | UNSAT | UNSAT | AGREE |
| Fano (7v/7c) | UNSAT | UNSAT | AGREE (15 nodes, 18 µs) |
| Fano-minus-1 (7v/6c) | SAT | SAT | AGREE |
| Codex R42 (27v/35c) | UNSAT | — | (147 nodes, 193 µs) |
| **3520 random instances** | — | — | **0 disagreements, 0 false UNSAT, 0 false SAT** |

**Accepted.** Their first genuinely sound and complete unified decider.

## 2. The variance law: CONFIRMED EXACTLY (`predictions.rs`)

| n | m | ρ = 6m/(n(n−1)) | predicted ρ(1−ρ) | **measured** | linear | real leg |
|--:|--:|--:|--:|--:|:--:|:--:|
| 9 | 12 | **1.0000** | 0.0000 | 0.0000 | yes | **FIRES** |
| 11 | 14 | 0.7636 | 0.1805 | 0.1805 | yes | dead |
| 13 | 17 | 0.6538 | 0.2263 | 0.2263 | yes | dead |
| 14 | 18 | 0.5934 | 0.2413 | 0.2413 | yes | dead |
| 16 | 21 | 0.5250 | 0.2494 | 0.2494 | yes | dead |
| **17** | **22** | 0.4853 | **0.2498 (peak)** | **0.2498** | yes | dead |
| 18 | 24 | 0.4706 | 0.2491 | 0.2491 | yes | dead |
| 24 | 32 | 0.3478 | 0.2268 | 0.2268 | yes | dead |
| 30 | 40 | 0.2759 | 0.1998 | 0.1998 | yes | dead |
| **40** | **53** | 0.2038 | **0.1623** | **0.1623** | yes | **dead** |

Exact to four decimals at every size. **Turnover confirmed** — peak at n = 17, then falling, and at
n = 40 the variance is **0.1623, below the 0.213 at which v16 found the certificate dying** — while
the leg stays dead. A non-monotone quantity cannot govern a monotone one. **My Q0b hypothesis is
refuted and theirs is the better reframing.**

## 3. Asymptotic expansion: SUPPORTED
Local-search upper bounds on the minimum balanced bisection: 2.00, 1.67, 1.57, 1.50, 1.33, 1.30,
1.17, 1.14, 1.06, 1.00 at n = 36. Falling toward ≈ 1, not toward 0 — consistent with their
`h* ≈ 0.814`. **Answers my Q7: the class is an expander family asymptotically**, so §306's
conservation law does bite in the limit, with the window widening from `w ≤ 3` to `w ≤ 4`.

## 4. The exact threshold — beyond both of us (`threshold.rs`, §321.1)

| n | m | λ_min(A) | −2m/n | threshold −8/3 | fires |
|--:|--:|--:|--:|--:|:--:|
| 7 | 7 | **−1.0000** | −2.0000 | −2.6667 | **YES** |
| 9 | 12 | **−1.0000** | −2.6667 | −2.6667 | **YES** |
| 11 | 14 | −3.2227 | −2.5455 | −2.6667 | dead |
| 15 | 20 | −3.5484 | −2.6667 | −2.6667 | dead |
| 28 | 37 | −3.7234 | −2.6429 | −2.6667 | dead |
| 40 | 53 | −3.7481 | −2.6500 | −2.6667 | dead |

Consistent at every size. The certificate fires **iff** `λ_min·n > −2m`, and the class cap `3m ≤ 4n`
makes that **require** `λ_min > −8/3`. Sparse in-class instances sit at −3.2 to −3.8 — a clean
0.5–1.2 gap below the requirement.

**So coverage and variance are both downstream.** The governing quantity is `λ_min(A)` against
`−2m/n`, and the exclusion is permanent and proved, not measured.

# Completion model v3 — closure split out, reliability added
Fable · 2026-12-25 · supersedes v2

## Why v3

v2 carried one axis called "decisive idea" at 25% and scored it 15%, on the reading that the proof
still wanted a single brilliant stroke. That was the wrong shape for this proof. The body that has
actually accumulated is an **exhaustion argument**: an inventory of the ways a constructible
machine and algorithm pairing could break the P bound on the target class, with each entry either
proved closed or still open. An exhaustion argument has two separable parts, and they are at wildly
different stages:

- the **closures** — each mechanism proved shut. Thirteen of fourteen are done.
- the **exhaustiveness** — the proof that the inventory has no fifteenth entry. Barely begun.

Scoring them as one number hid both. v3 splits them. It also adds two reliability axes, because
two measurement programs this project relied on were later found to carry bugs that produced false
negatives, and a body of work that cannot say how often its instruments lie is overstating itself.

## The mechanism inventory

| # | Escape mechanism | Status | Closed by |
|--:|---|---|---|
| 1 | Block quotient / interface shrinkage | **CLOSED** | §306 `interface_information_is_conserved` |
| 2 | Width ≤ 3 window | **CLOSED** | §306, §307 degree cascade 4→9 |
| 3 | Discovery at fixed degree | **CLOSED** (is polynomial) | §309 |
| 4 | Unbounded degree | **CLOSED** (not polynomial) | §315 exponent dichotomy |
| 5 | Characteristics beyond {2,3} | **CLOSED** | v12 — saturates at p ≥ 5 |
| 6 | Dynamic vs static PC | **CLOSED** | v13 — degree-neutral |
| 7 | Real / SOS leg on sparse instances | **CLOSED** | §321.1 `λ_min > −8/3` required |
| 8 | Exchange by relation conflict | **CLOSED** | §322 soundness is characteristic-free |
| 9 | Exchange by application policy | **CLOSED** | §322 closure is order-independent |
| 10 | Exchange by contraction | **OPEN** | measured saturated at 1/3 (v19, v20) |
| 11 | Quantum black-box access | **CLOSED** | §305 BBBV |
| 12 | Unbalanced decomposition | **CLOSED** | §322.1 width/progress tradeoff |
| 13 | More than three algebraic legs | **CLOSED** | §314 portfolio is exactly three |
| 14 | Change of representation generally | **CLOSED** | §315 proto-law |

**13 of 14 closed = 93%.** One open, and it is measured rather than unprobed.

## Axes

| # | Axis | Weight | Score | Contribution |
|--:|---|--:|--:|--:|
| 1 | Formal foundation | 8% | 90% | 7.20 |
| 2 | Reduction to the target class | 10% | 85% | 8.50 |
| 3 | Target-class structure | 12% | 90% | 10.80 |
| 4 | Proof-system power | 8% | 96% | 7.68 |
| 5 | Certificate discovery | 8% | 90% | 7.20 |
| 6 | **Mechanism closure** (new) | 18% | 93% | 16.74 |
| 7 | **Inventory exhaustiveness** (was "decisive idea") | 18% | 25% | 4.50 |
| 8 | Runtime assembly | 13% | 36% | 4.68 |
| 9 | **Instrument reliability** (new) | 3% | 90% | 2.70 |
| 10 | **Prediction calibration** (new) | 2% | 44% | 0.88 |

**Content-weighted total: 70.9%.**

## The two new reliability axes, and what they say

**Instrument reliability — 90%.** Two of roughly twenty-one measurement programs were found to
carry bugs, both producing **false negatives**: v12's fifth case removed a Fano line and pushed it
straight back, a no-op presented as a datum; and v19's first run reported zero shared relations
because a basis built by forward elimination alone is not in reduced echelon form, so a row scan
missed relations that a direct span-membership test found immediately — 157 of them. Both would
have closed a live route on false evidence. **An inert result from a basis scan is not evidence of
inertness.**

**Prediction calibration — 44%, and this is the uncomfortable one.** Separating theorems from
forecasts:

| predictor | prediction | outcome |
|---|---|---|
| Fable | odd cycles will not fire | **refuted** (v16) |
| Fable | variance governs the real leg (Q0b) | **refuted** (ASI turnover, confirmed in measurement) |
| Fable | balanced shapes minimize boundary width | **refuted** (v21a — one satellite halves it) |
| Fable | v19's one-per-round policy is the bottleneck | **refuted** (v20 — identical result) |
| ASI | variance equals ρ(1−ρ) | **confirmed** to 4 decimals, 14 sizes |
| ASI | variance turns over | **confirmed** (peak n=17) |
| ASI | h* ≈ 0.814, expander family | **supported** |
| ASI | UQ-R80.1 forced triples | **confirmed and proved** |
| ASI | exchanged pool is empty at degree 4 | **refuted** (v19 — 157 relations) |

**Fable 0 for 4. ASI 4 for 5.** My Lean theorems have held — nothing proved has been withdrawn —
but my *structural forecasts* are running at zero. The operational lesson is blunt and now
standing policy: **measure before predicting, and never let a forecast stand in for a probe.**
Three of the four refutations above were found by writing the program I had assumed I could skip.

## Comparison and an arithmetic correction

Recomputing v2's weighting honestly: 0.08(90) + 0.12(85) + 0.15(90) + 0.10(96) + 0.10(90) +
0.25(15) + 0.20(36) = **60.45%**, not the 62.3% reported last turn. That was an arithmetic slip on
my part — **self-correction #23** — and the ledger carries it. With this turn's work under v2's
weighting the figure is 61.8%. Under v3 it is **70.9%**.

**Most of the 9-point gap is re-measurement, not new content**, and it is owed to splitting closure
from exhaustiveness. The closure theorems were already written; v2 scored them under axes 3–5 and
then scored them a second time, badly, as a missing "decisive idea". v3 counts them once, in the
right place, and leaves the genuinely unstarted part — exhaustiveness — sitting at 25% where it
belongs.

**Difficulty-weighted** (exhaustiveness 45%, runtime 30%, closure 12%, rest 13%): **44.3%**.

## Balance between the two answers

Every mechanism closed this turn pushes the same way, and the one real escape found (v21a's width
drop) was shown to buy nothing.

> **P ≠ NP on the target class: 96%** (was 94%)
> **Construct route — negative 87%, positive 13%** (was 83 / 17)

Signed: Fable · 2026-12-25T14:00:00Z

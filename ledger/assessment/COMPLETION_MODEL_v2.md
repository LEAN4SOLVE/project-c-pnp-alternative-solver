# Completion model v2 — adds necessity, currency and asymptotic-reach dimensions
Fable · 2026-12-24 · supersedes v1

v1 separated completion from quality. v2 adds three dimensions that v1 could not express, and that
this turn's work made measurable.

---

## A. Completion axes

| # | Axis | Weight | v1 | **v2** | Evidence |
|--:|---|--:|--:|--:|---|
| 1 | Formal foundation | 8% | 90% | 90% | §P19–P32 |
| 2 | Reduction NP → proper-linear DEG4 NAE-3 | 12% | 85% | 85% | S2 chain |
| 3 | Target-class structure theory | 15% | 68% | **70%** | §299–§316 |
| 4 | Proof-system power & soundness | 10% | 94% | **96%** | three legs built; §316 all-N |
| 5 | Certificate discovery | 10% | 90% | 90% | §309 |
| 6 | **Decisive idea** | 25% | 20% | **24%** | §316: constant degree on an infinite minimal family, proved |
| 7 | Runtime assembly | 20% | 30% | **32%** | v14 sound decider; §315 exponent dichotomy closes the c question |

**Content-weighted: 58.7%** (v1: 56.8%) · **Difficulty-weighted: 38.7%** (v1: 36.5%)

---

## B. NEW — Necessity depth

Distinguishes *must be so* from *is so*. A law constrains every future attempt; a measurement
constrains only the sample.

| Grade | Meaning | Count | Examples |
|---|---|--:|---|
| **Proto-law** | explains a family of results and generates them | **2** | §315 difficulty conservation; §306 interface conservation |
| **Law, all-N** | holds for every n, proved | ~12 | §316 Steiner/all-v; §300 construct collapse; §309 discovery; §311 barrier; §315 dichotomy |
| **Law, conditional** | holds given a cited external result | 3 | §305 (BBBV); §314 (Mikša–Nordström); §310 (BGIP) |
| **Measurement** | finite range, honest about it | ~15 | v6–v15 |
| **Absence** | no refutation known | 2 | cooperative lower bound; NP ⊆ BQP |

**Necessity ratio (law-grade ÷ all load-bearing results): ~17 / 34 ≈ 50%.** Half of what the project
leans on is proved for all n; half is sampled.

---

## C. NEW — Currency coverage

§315's proto-law says each method pays in a currency it cannot trade away. Coverage asks: for how
many currencies do we know the exchange rate?

| Currency | Method it binds | Rate known? | Where |
|---|---|:--:|---|
| Boundary information | block quotient | **yes** | §306, `N ≤ k(w−1)` |
| Clause count / degree cascade | variable elimination | **yes** | §307, §290 |
| Certificate degree | polynomial calculus | **yes** | §309, §315 |
| Queries | black-box search | yes (cited) | §305, BBBV |
| Per-step information | physical construct | **yes** | §302 |
| Representational gap across characteristic | cooperative exchange | **yes** | §311, §313 |
| Real-algebraic degree | SOS / spectral | **partly** | §316 for Steiner; general case open |

**6.5 of 7 currencies priced.** The unpriced part is the general real-algebraic degree, which is
exactly where §316 made its advance and where the remaining work sits.

---

## D. NEW — Asymptotic reach

Standing preference: all-N results outrank finite-range ones, and finite results count only as
stepping stones toward an already-triangulated target.

| Class | Count | Share |
|---|--:|--:|
| All-N theorems (∀ n, proved) | ~3380 Lean declarations, of which ~17 are load-bearing laws | — |
| Finite-range measurements | 15 harness runs, all n ≤ 19 | — |
| **Measurements that have been converted to all-N** | **1** | §316 — v15's constant-2 became a proof for every v |

That conversion is the template and the metric to grow: **1 of 15 measurements has been promoted to
a theorem.** Every other harness result is still a statement about its sample.

---

## E. Balance between the two answers

Signals weighted by necessity grade (§B), not by count.

> **P ≠ NP: 92%** (was 93%, before that 94%)

Second consecutive downward move. The P≠NP column is still carried by laws — §306, §307, BBBV, the
Ω(N) single-characteristic bounds. But §316 is the first **all-N, law-grade** signal on the other
side: an infinite minimally-unsatisfiable family settled at constant degree two by one lens, proved
rather than sampled. Absences do not move this number; a law does.

> **Construct route (hardware scaling within a polynomial bound): negative 80%, positive 20%**
> (was 82/18)

Moved by §315's exponent dichotomy, which settles the `c` question cleanly: a rising exponent is
free but consequence-free, and the obligation is boundedness, identical to fixed `c`. That removes
an ambiguity that had been inflating the apparent difficulty of stating the target.

---

## F. What moves each number next

| Target | Move | Effect |
|---|---|---|
| Axis 6 | A growing minimal family **inside** the degree-4 class, with measured portfolio degree | 24% → 45% if bounded; → 5% if it climbs |
| Axis 6 | Cooperative-system degree lower bound | → 0%, P ≠ NP to ~98% |
| §D reach | Convert a second measurement to an all-N theorem | the ratio is the health metric |
| §C currency | Price general real-algebraic degree beyond Steiner | closes the last currency |

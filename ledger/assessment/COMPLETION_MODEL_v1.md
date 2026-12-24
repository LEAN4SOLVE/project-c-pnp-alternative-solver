# Completion model v1 — multi-dimensional assessment
Fable · 2026-12-24 · replaces the single-percentage report

A single number hid two different questions and let a bookkeeping error (message 106, discovery at
3% when it was 90%) move the headline six points without new mathematics. This model separates the
axes so that cannot happen silently again.

---

## A. Completion axes (what fraction of an eventual proof's content exists)

| # | Axis | Weight | Score | Evidence |
|--:|---|--:|--:|---|
| 1 | Formal foundation — machine model, class defs, TM2, circuit unrolling | 8% | 90% | §P19–P32, compiled |
| 2 | Reduction NP → proper-linear DEG4 NAE-3 | 12% | 85% | S2 chain, §P133–P146 |
| 3 | Target-class structure theory | 15% | 64% | §299 taxonomy, §303 rigidity (characterized), §304 interface bound, §306 conservation, §310 minimality, §313 characteristic-free encoding |
| 4 | Proof-system power & soundness | 10% | 92% | §287, §294–298, kernel-checked certificates, GF(p) Macaulay for p ≤ 13 |
| 5 | Certificate discovery | 10% | 90% | §309 — polynomial at fixed degree, proved |
| 6 | **Decisive idea — constant-degree completeness, or a lower bound** | 25% | **12%** | §311 removes the cheap refutation; §313 bounds the portfolio to {2,3}; no positive completeness result |
| 7 | Runtime assembly — potential, recurrence, end-to-end bound | 20% | 15% | §306/§307 rule out variable-only potentials; no working potential |

**Content-weighted total: 54.4%** · **Difficulty-weighted (idea at 55%): 33%**

---

## B. Quality axes (how much the completion score can be trusted)

| Axis | Value | Note |
|---|--:|---|
| Kernel-verified fraction of claims | ~100% of Lean claims | 3370 theorems, 0 `sorry`, 0 custom axioms, 4 axiom audits per gate |
| Thin-result fraction | **~35%** | 1186 of 3373 declarations have one-line proofs — aliases, specializations, immediate corollaries |
| Finite-check fraction | ~10% | 321 declarations closed by `decide`/`rfl`/`norm_num` |
| Independent reproduction | 3 results | Fano degree 5 (v7 vs project), K5⁽³⁾ degree 2 (v12 static GF(3) vs §287 dynamic GF(2)), Codex R67's V24 table (v6) |
| Measurement-to-theorem ratio | ~1 : 8 | 12 harnesses against ~100 framework sections |
| Self-corrections on record | **19** | including 3 in the last 3 turns |
| Premature dismissals recovered | **2** | GF(3) (§312), parity-cut and real-route (Codex R67) |

**Headline honesty adjustment:** axis 4 and 5 are high partly because they were *reclassified*, not
newly proved. Reclassification is legitimate when the old figure was wrong, but it is not the same
as mathematics, and the model records it here rather than burying it in the total.

---

## C. Pattern-recognition signals on which answer is true

Signals are rated by *kind*, because kinds differ in strength: a conservation **law** outranks a
**measurement**, which outranks an **absence of refutation**.

### Toward P ≠ NP
| Signal | Kind | Strength |
|---|---|---|
| Interface information conserved: `N ≤ k(w−1)` (§306) | **law** | high |
| Expansion forces boundary cost; trade-off `h·N ≤ k·w` (§306) | **law** | high |
| Degree cascade: variables fall, clauses diverge (§307) | **law** | high |
| Variable-only potentials ruled out as a family (§307) | **law** | medium-high |
| BBBV black-box barrier (§305, imported) | **law** (external) | high |
| Known linear PC degree bounds, single characteristic | **law** (external) | high |
| Characteristic effect saturates at p ≥ 5 (§313, v12) | measurement | medium — *bounds the available resources* |
| Seven distinct ontologies each hit a wall | pattern | medium |

### Toward P = NP, or at least route-survival
| Signal | Kind | Strength |
|---|---|---|
| Exchange not simulable; bounds do not transfer (§311) | **law** | medium-high |
| Cooperative exchange 5/5 vs 0/5 alone (§298, v6) | measurement | medium |
| GF(3) strictly beats GF(2) by one degree, 3 of 4 (v12) | measurement | medium |
| Discovery polynomial at fixed degree (§309) | **law** | medium — removes a cost, not a barrier |
| No lower bound known against the cooperative system | absence | low |
| `NP ⊆ BQP` open with no barrier against it | absence | low |

**Balance.** The P ≠ NP column is carried by laws; the P = NP column is carried by one law about
transferability plus measurements and absences. Laws outrank absences.

> **Credence: P ≠ NP at 94%** (was 93% in message 103). The move is §306's conservation law, which
> is a genuine law and not a measurement. The 6% for P = NP sits almost entirely on the cooperative
> system, against which nothing is known either way.

**Separately, for the target actually being pursued** — a physically realizable or beyond-TM
construct deciding NP-complete problems within polynomial resources — the balance differs, because
the claim is weaker than P = NP:

> **Construct-route credence: negative at ~88%, positive at ~12%.** Higher for the positive side
> than P = NP, because `NP ⊆ P/poly` and `NP ⊆ BQP` are strictly weaker statements, both open, and
> neither is barred. Lower than one might hope, because §302's four-door inventory plus §305's
> structure-reading requirement plus §306's width closure now funnel every construct onto the same
> quantity, and that quantity is closed on the measured class.

---

## D. What would move each number most

| Target | Move needed | Effect |
|---|---|--:|
| Axis 6 | Cooperative-system degree lower bound | 12% → 0%, and P ≠ NP to ~98% |
| Axis 6 | Constant-degree completeness on a minimally-UNSAT expanding family | 12% → 60%+, and the balance inverts |
| Axis 7 | A potential carrying both variables and clauses that provably decreases | 15% → 50% |
| Axis 3 | Asymptotic expansion theorem for the class | relocates the target class entirely |
| Quality | Dynamic (not static) PC degree measurement | corrects a known understatement in v11/v12 |

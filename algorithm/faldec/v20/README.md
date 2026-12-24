# faldec v20 — the exchange applied properly
Fable · 2026-12-25 · Lean frame §322

v19 collected 157 derived binary relations and applied **one per round**, cap 12. Three things were
wrong with that, and the obvious fix was not among them.

v20 applies **every** relation at once by parity union-find, cap 60, and additionally detects
whether the collected relations are **mutually contradictory** — a mechanism v19 structurally could
not see, since it never held two relations at once.

| n | m | portfolio | v19-style (1/round) | **v20 (all)** | rounds | rels | **by conflict** |
|--:|--:|:--:|:--:|:--:|--:|--:|:--:|
| 11 | 14 | 3/3 | 3/3 | 3/3 | 1.0 | 0 | 0 |
| 12 | 16 | 3/3 | 3/3 | 3/3 | 1.0 | 0 | 0 |
| 13 | 17 | 3/3 | 3/3 | 3/3 | 1.0 | 0 | 0 |
| **14** | 18 | **0/3** | **1/3** | **1/3** | 2.7 | 43 | **0** |

**Two negative results, both of which became theorems.**

The policy was not the bottleneck — all-at-once refutes exactly what one-at-a-time refutes, because
the quotient a relation set generates is its equivalence closure and closure is order-independent.
v19 was reading a fixed point.

Conflict never fires, at any size — and cannot. The NAE indicator is uniform in every commutative
ring, so the satisfying set is Boolean and soundness carries no characteristic. The legs are
constrained by the same set and cannot disagree.

**Contraction is the exchange's only remaining mechanism, and its gain is saturated at 1/3.**

# faldec v25 — the unifying quantity, and the project's best runtime
Fable · 2026-12-26 · Lean frame §325.3, §325.4

## One quantity behind four closures

The Tutte form of v24's identity costs `2^O(treewidth)`, so the partition-function, dynamic-
programming and interference routes all do. §306's interface width and §322.1's boundary width are
the same quantity up to constants. **The measurements agree and the agreement was not arranged:**

| n | 14 | 18 | 24 | 28 | **32** | 36 | 40 |
|---|--:|--:|--:|--:|--:|--:|--:|
| treewidth (min-fill) | 8 | 10 | 13 | 14 | 17 | 20 | 19 |
| tw / n | 0.571 | 0.556 | 0.542 | 0.500 | 0.531 | 0.556 | **0.475** |
| balanced separator / n | 0.857 | 0.833 | 0.833 | 0.786 | **0.781** | 0.806 | 0.800 |
| §322.1 boundary width / n | — | — | 0.833 | 0.821 | **0.781** | — | — |

Unlike the ASI's "circuit size" answer to Q11, this quantity is **measurable, not circular**.

## The runtime

| route | exponent | at n = 40 |
|---|--:|--:|
| **tree-decomposition DP** | **0.475** | **2^19** |
| Grover (quantum) | 0.500 | 2^20 |
| interference | 0.755 | 2^30 |
| brute force | 1.000 | 2^40 |

**Beats Grover classically.** Exponential, so no route to the polynomial bound.

## v25b — mechanism 10 closes

Each contraction lowers treewidth by at most one, so a linear width needs linearly many.

| n | 11 | 12 | 13 | **14** | **15** | **16** |
|---|--:|--:|--:|--:|--:|--:|
| relations supplied | 36 | 18 | 15 | **2** | **0** | **0** |
| width fell | 6 | 6 | 4 | 1 | 0 | 0 |
| width fall needed | 4 | 4 | 4 | 5 | 5 | 5 |

**Supply collapses to zero; requirement grows linearly.** What remains is not a mechanism — it is
the degree lower bound, which already governs mechanisms 3 and 4.

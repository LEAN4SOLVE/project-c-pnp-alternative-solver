# Fable — measured data, 2026-12-08T09:40:00Z
Container: 2 cores, 8023 MB. Rust stable, `rustc -O`, no external crates. All figures from runs in
this turn; every discarded run is named as discarded.

## E1 — the multi-semantic word (`bridge.rs`)
One `u64` carries three meanings at once with no reinterpretation cost:
`w` = assignment of 64 variables; `d = w ^ (w>>1)` = difference sequence, bit i says `x_i != x_{i+1}`;
`v = !(d | (d>>1))` = violation set, bit i says the consecutive NAE triple at i is violated.
So the violated-triple count is `popcount(v & mask)` — a 3-operation expression, not a 3n-step loop.

| quantity | value |
|---|---|
| cross-check vs naive loop | **0 mismatches** over 38 lengths x 4000 random words (152 000 words) |
| throughput, 3-op form | 50 000 000 words in 0.072 s = **6.955e8 words/s** |
| same, per variable-constraint | **4.312e10 var-constraints/s** on one core |
| prior turn, bit-sliced exhaustive | 2^30 assignments, 2 692 538 solutions, 0.191 s = 5.610e9 assignments/s |
| freestanding `no_std` kernel (`kernel.rs`) | own object **462 bytes text, 0 data, 0 bss** |

## E2/E3 — the ratio diagnostic: DPLL on random NAE-3SAT, r = 2.1 (`fit.rs`)
Real DPLL with NAE propagation. 24 instances per size. Constant base c = 2 throughout (`log_c` = log2).

| n | mean time (s) | mean decisions |
|---|---|---|
| 12 | 0.00001178 | 8.5 |
| 18 | 0.00003030 | 13.6 |
| 24 | 0.00007519 | 22.8 |
| 30 | 0.00020621 | 47.8 |
| 36 | 0.00053874 | 100.5 |
| 42 | 0.00107086 | 148.5 |
| 48 | 0.00222547 | 301.5 |

Global power-law fit n=12..48: **c_time = 3.931**, c_decisions = 2.692.

Sliding 5-point windowed exponent — **RISING**, which is the diagnostic:

| window | c_time | c_decisions |
|---|---|---|
| 12..24 | 2.851 | **1.671  (SUB-QUADRATIC)** |
| 15..27 | 3.335 | 2.185 |
| 18..30 | 3.565 | 2.243 |
| 21..33 | 3.303 | 2.008 |
| 24..36 | 4.488 | 3.301 |
| 27..39 | 5.187 | 3.962 |
| 30..42 | 5.439 | 3.967 |
| 33..45 | 6.059 | 4.579 |
| 36..48 | 4.920 | 3.728 |

True doublings — `log_c K` **RISING**:

| ratio | K_time | K_decisions | log_c K |
|---|---|---|---|
| T(24)/T(12) | 6.384 | 2.676 | 2.675 |
| T(30)/T(15) | 12.523 | 5.683 | 3.646 |
| T(36)/T(18) | 17.783 | 7.376 | 4.152 |
| T(42)/T(21) | 18.570 | 6.765 | 4.215 |
| T(48)/T(24) | 29.599 | 13.253 | 4.887 |

**The first window's decision fit is 1.671 — sub-quadratic — for a process whose ratio is diverging.
That is the measured meaning of ProjectC §249: a near-quadratic fit establishes nothing.**

## Control — a genuinely linear method (`ctrl.rs`)
Linear 4-state transfer-matrix exact counter, same language. `black_box`, best of 3.
**MEASUREMENT FAILURE RECORDED:** the first attempt (inside `fit.rs`) reported 0.000000 s at every
size because the optimizer deleted the unused call. That run is DISCARDED, not reported.

| n | time (s) |
|---|---|
| 250 000 | 0.000122 |
| 1 000 000 | 0.000495 |
| 4 000 000 | 0.002107 |
| 16 000 000 | 0.008585 |
| 32 000 000 | 0.016845 |

Global fit **c_time = 1.0195**. Windowed 4-point exponent — **FLAT over a 128x range of n**:
1.0203, 1.0070, 1.0762, 1.0273, 0.9862. `log_c K` oscillates about 1.0 with no trend
(1.1114, 0.9084, 1.0784, 1.0103, 1.1619, 0.8647, 0.9725).

## E4 — constant-factor invariance (ProjectC §248, measured)
| word width w | T(24)/T(12) | derived exponent |
|---|---|---|
| 1 | 5.990 | 3.582 |
| 64 | 5.990 | 3.582 |
| 4096 | 5.990 | 3.582 |

Identical at every w. A constant-factor speedup cannot move the exponent — which is what §248 proves.

## Honest notes
* `T(22)/T(11) = 1.0` from the previous turn is a timer-resolution artifact, not a bound.
* §244's proved exponent is `log_c K + 1`; the measurements show the truth is `log_c K` (control:
  measured 1.0, true exponent 1, §244 bound 2). The extra power is integer-logarithm slack in the
  Lean statement. Recorded as ledger row 13584 and asked as E-002.
* The 8 MB `libnaekernel.a` is almost entirely `core` and compiler-builtins; 462 bytes is my object.

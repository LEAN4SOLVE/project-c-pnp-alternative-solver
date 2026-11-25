# Rust 1.96.0 benchmark results

Each of the 72 runs uses a 512-step cap. The instance and solver seeds are derived with distinct domain constants and SplitMix64 finalization. Three seeds per size limit inference. A first diagnostic reused an RNG stream when planting and searching, which leaked the planted assignment into a SWAR lane. The tables below use only the rerun with separated streams.

K and log(K)/log(N) are medians over verified witnesses. Time is median wall time across all three attempts including timeouts. A dash denotes no verified witness.

| Family | Start | N | Witnesses / 3 | K | Time (µs) | log(K)/log(N) |
|---|---|---:|---:|---:|---:|---:|
| critical | swar | 32 | 1 | 191 | 1254 | 1.515 |
| critical | swar | 64 | 2 | 20.0 | 150 | 0.699 |
| critical | swar | 128 | 0 | — | 5191 | — |
| critical | swar | 256 | 1 | 419 | 10974 | 1.089 |
| critical | swar | 512 | 0 | — | 23660 | — |
| critical | swar | 1024 | 0 | — | 55291 | — |
| hybrid | swar | 32 | 3 | 1 | 14 | 0.000 |
| hybrid | swar | 64 | 3 | 192 | 941 | 1.264 |
| hybrid | swar | 128 | 2 | 271.0 | 4644 | 1.021 |
| hybrid | swar | 256 | 0 | — | 10219 | — |
| hybrid | swar | 512 | 0 | — | 24402 | — |
| hybrid | swar | 1024 | 0 | — | 59808 | — |
| nae | centroid | 32 | 3 | 21 | 80 | 0.878 |
| nae | centroid | 64 | 3 | 52 | 275 | 0.950 |
| nae | centroid | 128 | 1 | 459 | 4792 | 1.263 |
| nae | centroid | 256 | 0 | — | 10190 | — |
| nae | centroid | 512 | 0 | — | 21464 | — |
| nae | centroid | 1024 | 0 | — | 50761 | — |
| nae | swar | 32 | 3 | 1 | 6 | 0.000 |
| nae | swar | 64 | 3 | 21 | 119 | 0.732 |
| nae | swar | 128 | 1 | 140 | 4431 | 1.018 |
| nae | swar | 256 | 1 | 110 | 9595 | 0.848 |
| nae | swar | 512 | 0 | — | 21189 | — |
| nae | swar | 1024 | 0 | — | 50091 | — |

## Stall observations

The condition uses maximum absolute proposed velocity below 2/1024 with at least one violated clause. The free-coordinate Hessian uses fixed weights at kick time. The Rayleigh-sign check rejects nonnegative directions before the pair fallback.

| N | Observed stalls | Minimum / median / maximum of largest free entry magnitude | Accepted kicks |
|---:|---:|---|---:|
| 32 | 3 | 0.773438 / 0.773438 / 0.773438 | 3 |
| 64 | 3 | 0.515625 / 0.773438 / 0.773438 | 3 |
| 128 | 3 | 0.515625 / 0.515625 / 0.773438 | 3 |
| 256 | 3 | 0.515625 / 0.515625 / 0.515625 | 3 |
| 512 | 3 | 0.515625 / 0.515625 / 0.515625 | 3 |
| 1024 | 3 | 0.515625 / 0.515625 / 0.773438 | 3 |

Across consistent sampled faces, the maximum extra GF(2) rank was 3 and the maximum number of additional forced singletons was 1. The rank compares with the input XOR equations and the current wall assumptions. A binary parity relation can remove a degree of freedom while leaving both variables individually free. Face sampling occurs at epoch 1 and every 64 epochs.

Critical inputs are ordinary random 3-CNFs with unknown satisfiability. Hybrid inputs contain planted three-variable XOR constraints in four-clause CNF form, their certified XOR rows, and planted ordinary clauses. Each NAE constraint uses a complementary pair of 3-clauses, with a planted assignment and its complement. A timeout supplies no UNSAT certificate.

[Run data](runs.csv) · [Stall data](stalls.csv) · [Verification run](https://github.com/bbarry88/001/actions/runs/45720451849)

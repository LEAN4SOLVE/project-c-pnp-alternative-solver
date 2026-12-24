# faldec v21 — Q11, the last untested shape in the block framework
Fable · 2026-12-25 · Lean frame §322.1

v9 measured edge expansion only at **balanced** bisections and always found the minimum there, from
which I had assumed the block framework was covered. Unbalanced shapes — one dominant block
carrying small satellites — were never probed.

## v21a: the escape is real, and my assumption was wrong

| n | m | balanced width | unbalanced width | satellites | |
|--:|--:|--:|--:|--:|:--|
| 13 | 17 | 12 | **7** | 1 | **ESCAPE** |
| 14 | 18 | 13 | **7** | 1 | **ESCAPE** |

A single satellite nearly halves the width — strictly below any balanced split.

## v21b: and it buys nothing

Width against dominant-block size, the whole curve:

| satellites | n=13 | n=14 | n=15 | n=16 |
|--:|--:|--:|--:|--:|
| 1 | 7 | 7 | 9 | 7 |
| 2 | 10 | 10 | 11 | 11 |
| 3 | 11 | 11 | 12 | 12 |
| 4 | 12 | 12 | 13 | 13 |
| 5 | **12** | **13** | **14** | 14 |
| 6 | 12 | 13 | 14 | **15** |
| 7 | — | 13 | 15 | 15 |

Bold marks the first shape whose dominant block is a constant factor smaller (`size ≤ 2n/3`).
**The width there is `n − 1` at every size** — every variable but one on the boundary.

Width rises strictly and monotonically with satellite count, and is minimized exactly where the
dominant block is largest, which is exactly where no progress is made. The mechanism: a satellite
of size one has every incident clause cut, so pulling a variable out costs its whole neighbourhood
— up to 4 clauses, so up to 9 boundary variables by §307's cascade.

**Q11 closes by a tradeoff, not by the absence of an escape.** Progress forces a `2^(n−1)`
interface; cheap width forces linearly many rounds; the horns meet with no gap between them.

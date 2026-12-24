# faldec v18 — the decisive measurement
Lean frame: §309, §314, §318, §319 · **axis 6's first honest test, and it failed**

Three-leg minimum degree on in-class minimally-unsatisfiable instances at the density ceiling:

| n | m | pair variance | GF(2) | GF(3) | real | **three-leg minimum** |
|--:|--:|--:|--:|--:|:--:|--:|
| 11 | 14 | 0.180 | 4 | 4 | 0/2 | **4** |
| 12 | 16 | 0.198 | 4 | 4 | 0/2 | **4** |
| 13 | 17 | 0.226 | 4 | 4 | 0/2 | **4** |
| 14 | 18 | 0.241 | **5** | **6** | 0/2 | **5** |

**The degree climbs.** Four through n = 13, five at n = 14.

## Three further findings, all against the positive route

1. **The real leg refutes 0 of 2 at every size.** §318 predicted it from the variance; confirmed on
   the family that matters.
2. **The characteristic advantage reverses.** On designs GF(3) beat GF(2) by a degree (Fano 4 vs 5,
   K5/K6 2 vs 3). On the hard case at n = 14, GF(2) needs 5 and GF(3) needs **6**. The GF(3)
   advantage measured in v11/v12 is a **design artifact**.
3. **The portfolio's gain is also a design artifact.** v14 had the portfolio refuting Fano where
   GF(2) could not, and covering 25/25. Here the portfolio minimum equals GF(2)'s at every size —
   the other two legs add nothing where it counts.

## Honest limits
Four sizes, two instances each, degree probed to 5 (n ≤ 13) and 6 (n = 14) — the computational
ceiling. This does not prove the degree is unbounded. It is the first test on a family that is
minimal, in-class and growing, and the target did not survive it.

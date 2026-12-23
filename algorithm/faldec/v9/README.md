# faldec v9 — exact edge expansion of the target class
Lean frame: §306 · 20 instances per size, exhaustive subset enumeration

§306 proves interface information is conserved whenever `w ≤ h·(w−1)`. The threshold depends on the
actual expansion, so it had to be measured, not assumed.

| n | m | min h | mean h | max h | `|S*|` at min | h ≥ 2 | h ≥ 1.5 |
|--:|--:|--:|--:|--:|--:|:--:|:--:|
| 9 | 12 | 2.500 | 2.500 | 2.500 | 4 | 20/20 | 20/20 |
| 10 | 13 | 2.000 | 2.000 | 2.000 | 5 | 20/20 | 20/20 |
| 11 | 14 | 1.800 | 1.830 | 2.000 | 5 | 3/20 | 20/20 |
| 12 | 16 | 1.500 | 1.717 | 1.833 | 6 | 0/20 | 20/20 |
| 13 | 17 | 1.500 | 1.717 | 1.833 | 6 | 0/20 | 20/20 |
| 14 | 18 | 1.286 | 1.486 | 1.571 | 7 | 0/20 | 10/20 |
| 15 | 20 | 1.429 | 1.607 | 1.714 | 7 | 0/20 | 18/20 |
| 16 | 21 | 1.250 | 1.406 | 1.500 | 8 | 0/20 | 7/20 |
| 17 | 22 | 1.375 | 1.469 | 1.625 | 8 | 0/20 | 14/20 |
| 18 | 24 | 1.111 | 1.394 | 1.556 | 9 | 0/20 | 2/20 |

**Expansion falls with n** — 2.5 at n=9 to 1.39 mean at n=18 — and the minimizing set is *always*
the balanced bisection. So `h ≥ 2` is false on this class from n=11, and §306's live threshold is
the `w ≥ 4` one: at ratio 14/10, conservation holds for every boundary width four or more.

Limits: exhaustive enumeration caps n at 18; the trend is clear but not an asymptotic theorem, and
nothing here proves expansion stays below two for all n.

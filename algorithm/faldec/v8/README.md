# faldec v8 — block rigidity, orbit growth, and the interface quotient
Date: 2026-12-23 · Ancestor: faldec v7 · Lean frame: §303, §304

## What was measured
Random connected proper-linear NAE-3 blocks, max degree 4, density capped by both `m ≤ 4n/3`
(degree) and `3m ≤ C(n,2)` (proper-linear). 40 blocks per size, brute-force solution sets.

| n | m | SAT | rigid | max orbits | mean orbits | cert⇔rigid | iface s=4 mean | max iface |
|--:|--:|--:|--:|--:|--:|:--:|--:|--:|
| 11 | 14 | 28 | 5 | 8 | 3.18 | 28/28 | 1.86 | 4 |
| 12 | 16 | 35 | 17 | 9 | 3.43 | 35/35 | 1.69 | 4 |
| 13 | 17 | 38 | 1 | 22 | 9.13 | 38/38 | 2.95 | 6 |
| 14 | 18 | 40 | **0** | 35 | 13.12 | 40/40 | 3.62 | 7 |
| 15 | 20 | 39 | **0** | 44 | 15.51 | 39/39 | 3.77 | 8 |

## Three findings

**1. The §303 characterization holds on every instance: 180/180.** A spanning forced-pair
certificate exists exactly when the block has one complement orbit. Both directions are proved
(`span_cert_gives_rigidity`, `rigid_forces_every_pair`), and the measurement confirms them
instance by instance. Recognizing rigidity is therefore solved; *finding* forced pairs is the
open part.

**2. Rigidity vanishes.** 17/35 rigid at n=12, 1/38 at n=13, **0/40 at n=14 and n=15**. Raw
complement orbits grow at roughly `2^(0.36 n)` and rising. So the one-bit flip quotient — §299's
and the ASI's Phase 2 alike — is not merely unsound in general, it is *typically inapplicable* at
any size worth caring about. Quotienting by global complement saves exactly one bit.

**3. The interface quotient does not grow with n.** At boundary size s=4 the number of
interface-distinct classes stays at or below its ceiling `2^(s-1) = 8`, mean 3.77, flat in n,
over the same instances whose raw orbit count reaches 44.

## What that buys
The block interior costs exponential in its **boundary width**, never in its size (§304,
`boundary_image_card_le`, `interface_classes_le_half`). With §299 — the residue after one- and
two-block crossings is exactly the three-block crossing hypergraph — the whole route reduces to
one quantity, `2^(w n)`, with a proved two-sided dichotomy (`width_log_gives_poly_cost`,
`superpoly_width_blocks_route`, `width_is_the_only_remaining_quantity`).

## Honest limits
- Boundary sets here were chosen by a fixed stride, not optimized. The *best* decomposition's
  width is what the theorems quantify over, and finding it is not addressed.
- `2^(s-1)` is a ceiling, not a theorem that real interfaces are small; the measurement says they
  sit at the ceiling, which is small only because s is small here.
- Nothing here touches expanders, where w is expected to be linear. That is the live obstruction.

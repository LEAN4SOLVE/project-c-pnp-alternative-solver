# faldec v19 — the exchange system on the hard family
Lean frame: §298, §303, §311, §319, §320 · **corrects v18**

v18 measured the three-leg **portfolio** — the minimum over legs — and §319 reported it as the
three-leg result. §298 proved cooperation *strictly* beats a portfolio (v6: 5/5 against 0/5), so the
exchange had never been run on the minimally-unsatisfiable family at all.

**The system.** Each leg runs degree-`d` polynomial calculus; derived **binary relations** between
variables are extracted and shared; all legs contract on a shared relation and re-run at the **same**
degree `d`; iterate to fixpoint. Any leg refuting in any round is a degree-`d` cooperative refutation.

| n | m | portfolio d=4 | **cooperative d=4** | rounds | relations shared |
|--:|--:|:--:|:--:|--:|--:|
| 11 | 14 | 3/3 | 3/3 | 1.0 | 0 |
| 12 | 16 | 3/3 | 3/3 | 1.0 | 0 |
| 13 | 17 | 3/3 | 3/3 | 1.0 | 0 |
| 14 | 18 | **0/3** | **1/3** | 5.3 | **157** |

**At n = 14 the exchange refutes an instance no single leg refutes at degree 4**, after 157 shared
relations over five rounds. So §319 cut axis 6 too hard. The correction is **partial, not a
reversal**: 1 of 3, so the degree is still effectively rising on the rest.

## Why this currency crosses characteristics
§311 proved a degree-one GF(3) axiom costs GF(2) a cubic term, so general consequences do not
transfer. Binary relations are the exception — §320 proves `x = y ⟺ x − y = 0` and
`x ≠ y ⟺ x + y − 1 = 0` on Boolean values in **every** nontrivial commutative ring, both degree one.
A relation derived in any leg is a degree-one axiom in every other, at no degree cost.

## A bug found in the instrument, recorded
The first run reported **zero** relations shared at every size, which would have said the exchange is
inert. A basis built by forward elimination alone is **not in reduced echelon form**, so a derived
linear consequence can sit inside a row that also carries high-degree terms, and scanning rows for
low-degree support misses it. Replaced by a direct span-membership test per candidate relation. The
157 relations appeared immediately.

**General lesson: an extraction that scans a basis is only as good as that basis's normal form, and
an inert result from such a scan is not evidence of inertness.**

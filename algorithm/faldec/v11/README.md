# faldec v11 — minimum Macaulay degree, GF(2) vs GF(3), same instances
Lean frame: §309, §311, §312

NAE-3 violation indicator `[a=b=c]`, derived and verified at all 8 assignments (§312):
- over GF(2): `1 + a + b + c + ab + ac + bc`
- over GF(3): `1 + 2a + 2b + 2c + ab + ac + bc` — the cubic term cancels, since `3abc = 0`

**Same monomial support, both degree two.** Neither characteristic gets a head start from a cheaper
encoding, so the comparison is fair and any gap is derivational power.

| instance | n | m | min degree GF(2) | min degree GF(3) | differ |
|---|--:|--:|--:|--:|:--:|
| K5 triple (all triples) | 5 | 10 | 3 | **2** | **YES** |
| Fano plane | 7 | 7 | 5 | **4** | **YES** |
| AG(2,3) / STS(9) | 9 | 12 | 4 | 4 | no |

## Two findings

**1. GF(3) is strictly stronger by one degree on two of three.** Direct evidence that the
characteristics see different structure — the mechanism §298 measured (0/5 alone, 5/5 with
exchange) and §311 explains (a degree-one axiom in one characteristic costs a cubic term in the
other).

**2. An asset recovered from a premature dismissal.** This project recorded — and I recorded it
myself, auditing the ASI's Phase 4A — that GF(3) does not refute Fano or AG(2,3), with a correct
structural reason: in a Steiner system every pair lies in exactly one clause, so each row owns
private pair columns and the rows are independent. That reason is right **only about a
pair-agreement checker.** Full GF(3) Macaulay refutes Fano at degree 4, better than GF(2) needs.
The finding was carried as though it were about the characteristic. GF(3) was never the dead end;
the pair-agreement rule was.

Also consistent with §287: static GF(3) refutes K5⁽³⁾ at degree 2, matching the earlier *dynamic*
GF(2) degree-2 result.

## Limits
Three instances, all small and all highly structured. Nothing here is a statement about random or
expanding families, and a one-degree gap on three instances is not a separation.

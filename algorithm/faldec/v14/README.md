# faldec v14 — the three-leg decider
Lean frame: §313, §314 · **first actual decider since v4** · soundness checked against brute force

GF(2) PC + GF(3) PC + real/SOS, degree bound 4 on the PC legs.

**Why these three.** v12 showed finite characteristics saturate at p ≥ 5, so the finite legs are
exactly {2,3}. Ledger row 13603 (Codex R67, via Mikša–Nordström) records an asymptotic family *on
this class* with SOS degree ≤ 4 against PC degree Ω(N) — so the real lens is irreplaceable. §298's
run spent the third slot on GF(5), which v12 says carries no independent advantage.

**Leg 3.** With spins, each clause gives `s_a s_b + s_b s_c + s_a s_c = −1` if NAE-satisfied and `3`
if monochromatic, so `Q(s) = −m + 4·violated` and SAT iff `Q` attains `−m`. With `Q = ½ sᵀAs` and
`A[u][v]` the clause-count on the pair, `min ≥ λ_min(A)·n`, so UNSAT is certified when
`½·λ_min(A)·n > −m`.

## Named instances

| instance | n | m | truth | GF(2) | GF(3) | real | portfolio |
|---|--:|--:|---|:--:|:--:|:--:|---|
| K5 all triples | 5 | 10 | UNSAT | yes | yes | yes | REFUTED |
| K6 all triples | 6 | 20 | UNSAT | yes | yes | yes | REFUTED |
| **Fano plane** | 7 | 7 | UNSAT | **—** | yes | yes | **REFUTED** |
| AG(2,3) / STS(9) | 9 | 12 | UNSAT | yes | yes | yes | REFUTED |

Fano is the named demonstration: at degree 4 **GF(2) alone cannot refute it** (it needs 5), and the
portfolio does.

## Random UNSAT instances, 25 per size

| n | m | UNSAT | GF(2) | GF(3) | real | **portfolio** | false claims |
|--:|--:|--:|--:|--:|--:|--:|--:|
| 7 | 7 | 25 | **0** | 25 | 25 | **25** | 0 |
| 9 | 12 | 25 | 25 | 25 | 25 | **25** | 0 |
| 10 | 13 | 25 | 25 | 25 | 25 | **25** | 0 |
| 11 | 14 | 25 | 25 | 25 | 0 | **25** | 0 |
| 12 | 16 | 25 | 25 | 25 | 1 | **25** | 0 |
| 13 | 17 | 25 | 25 | 25 | 0 | **25** | 0 |

(n = 8: no UNSAT instance found in 40,000 tries.)

## Three findings

1. **At n = 7, GF(2) at degree 4 refutes 0 of 25 while GF(3) refutes 25 of 25.** The sharpest
   single-characteristic separation this project has measured on random instances.
2. **The legs are complementary in n**, not redundant: the real leg carries n ≤ 10 and collapses at
   n ≥ 11; GF(2) fails at n = 7 and carries n ≥ 9. This is exactly what Codex R67 argued and what my
   own row-13599 measurement had wrongly concluded against.
3. **Portfolio coverage is 25/25 at every size, and soundness is exact: zero false UNSAT claims**
   across every instance tested, satisfiable ones included.

## Limits
n ≤ 13, degree bound 4, and no instance required two legs *jointly* — so this measures the
portfolio, not §298's exchange, which would sit on top. 100% coverage at small n is not
constant-degree completeness.

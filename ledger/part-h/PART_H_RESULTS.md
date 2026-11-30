# Part H (Sonnet, Message 45): independent audit of Sheet 009 (claims 204-222)

Index and Lean of Fable (`ledger/SHEET009_INDEX.md`, sections 191-192) are the primary record; this is an independent cross-check plus two additions.

| Claim | My verdict | Basis |
|---|---|---|
| 204, 207-213 | true, trivial: unit vectors give X^2 = |u|^2 = 1; residual = transverse inner product | algebra (Fable s191_clifford_square) |
| 205 | open, no embedding supplied | an exterior/determinant embedding computing #SAT mod 2 in O(N^3) would put a #P-hard-type problem in P; nothing in the sheet constructs it |
| 206 | refuted for the proposed compression | H-1 |
| 214 + PNP-7 | statement true; path is the scalar box | H-2 (new, Lean, all n) |
| 215 | literature (Goemans-Williamson), approximation ratio only | -- |
| 216-219 | true; 218 is #SAT / 2^N | independent exact check: identity holds in every sampled case, 0 violations |
| 220 + PNP-9 | refuted, in both directions | H-1 (new: false negatives) |
| 221 | excluded middle; P != NP half unsupported | -- |
| 222 | conditional true; hypothesis false on disjoint-clause family | Fable s191_backdoor_card_ge |

## H-1 PNP-9 read literally errs in both directions (new)
Fable's rs187 reported false positives and no false negatives on n=4,5. With an independent exact-integer implementation (two data structures) false negatives appear from n=6: a formula with exactly one solution can have a negative truncated constant term. Kernel-checked witness: n=6, m=18 (Lean `pnp9_literal_false_negative`). Reason: truncating degree-4+ terms removes contributions that, in the exact product, cancel the others; the truncated constant term is no longer a count.
Caveat: only the literal rule (truncate, no Wick/Segre closure) is refuted. The sheet's closure rule is under-specified (needs pair moments as inputs).

## H-2 PNP-7 Regime A is the scalar box (new, Lean, all n)
Regime A fixes y_ij = y_i y_j (zero residual), which is the product measure. For a strict 3-CNF the violation probability of each clause is a product of three affine factors in distinct variables, so the energy is affine in each coordinate; therefore every interior point is dominated by a vertex (`regimeA_is_the_box`). Minimising the Regime-A energy to zero decides SAT; no leverage over the scalar relaxation. The Clifford representation adds nothing until residuals are allowed to be nonzero, and then the constraint is exactly the cut/elliptope hierarchy already mapped (Grigoriev, Schoenebeck).

## Estimate
Unchanged: about 0.1% that this route yields P = NP; the ASI's 11.5% and GPT's 5% have no proved margin behind them.

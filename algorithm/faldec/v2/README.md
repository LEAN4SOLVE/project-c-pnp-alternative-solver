# faldec v2 — dynamic polynomial calculus at degree 3 added
Date: 2026-12-14 · Ancestor: faldec v1

## What's new

Replaces v1's degree-2 static linearization with **dynamic degree-3 polynomial calculus** over GF(2)
on the post-elimination core (`Fable §287`). Dynamic PC refutes K5^(3), Fano, T13 and the first
levels of the cubic tower that static reasoning misses.

## Phases

1. Peeling (same as v1).
2. Degree-restricted elimination (d ∈ {2, 3}; same as v1).
3. **Dynamic PC at degree ≤ 3 over GF(2)** on the residual core. Start from the clause polynomials
   `1 + e_1 + e_2` over GF(2) per arity-3 clause; for other arities, expand `1 + ⨁_j e_j(y)` where
   `y_i = x_v + s`. Multiply derived polynomials by any variable keeping the degree bound, row-reduce,
   and check whether 1 is in the ideal.
4. Report SAT/UNSAT/UNDECIDED.

## Measured against v1 on the same 2000 instances

See `../v2/census.txt`.

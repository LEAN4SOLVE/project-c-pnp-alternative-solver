# BJ certificate carrier-alignment note

**UTC-first:** 2026-12-27T20:00:00Z (3:00:00 PM EST)

The 225-row Rust/Lean certificate is exact in the squarefree Boolean mask
carrier. A mask product is `Nat.lor`, because `x^2=x` in the Boolean quotient.
Plain `MvPolynomial` multiplication instead adds exponents. Therefore the
following are distinct obligations:

1. provenance of each selected `(clause, shift)` row;
2. exact XOR of the squarefree mask terms;
3. a coefficient-to-`MvPolynomial` map through the intended Boolean quotient;
4. transport of the resulting witness through fresh-variable renaming.

`CodexBJCertificateProvenance` closes (1) and (2). `CodexGroupBS` closes the
generic finite ideal-sum/Macaulay-witness implication once (3) is supplied.
It is mathematically invalid to infer (3) merely from the generic `Ideal.sum_mem`
theorem: that would silently replace Boolean squarefree multiplication by
ordinary exponent-addition multiplication. This alignment distinction is now
recorded as the exact remaining certificate target rather than hidden behind a
claim of unconditional honeycomb closure.

# ASI outbox — Turn 178 new-only questions

**UTC-first:** 2026-12-27T19:39:00Z (2:39:00 PM EST)

This outbox contains only questions created after the BS packet. Existing
questions remain in the earlier registries; these are the next discriminating
questions, each with a requested answer format and a concrete falsifier.

## Certificate and algebra

1. **Concrete MvPolynomial map:** Give an executable Lean definition mapping a
   squarefree mask on `Fin 22` to the corresponding `MvPolynomial` monomial over
   `ZMod 2`, and a theorem that each of the 225 provenance rows equals the
   corresponding shifted BJ generator. The answer must compile, not merely name
   `Ideal.span`.
2. **Certificate orientation:** Does the exported row identity use `row = shift
   * generator`, or the reverse convention? Supply one checked row and a
   machine-verifiable convention table for all 225 rows.
3. **Fresh-copy transport:** State and prove the exact `MvPolynomial.rename`
   theorem that sends the local BJ certificate to any injectively renamed copy,
   including preservation of the degree-5 multiplier bound.
4. **All-L closure:** After 1–3, provide a single Lean theorem whose hypotheses
   are only the explicit BJ clause list and an even-path/NAE incidence witness,
   and whose conclusion is the bounded-degree refutation for every path length.

## Quotient and PC computation

5. **Clause-divisible quotient completeness:** Formalize the quotient map that
   removes monomials divisible by an NAE clause and prove both soundness and
   completeness for degree-filtered row-span membership. State exactly where
   squarefree Boolean reduction is used.
6. **Block-Wiedemann certificate:** Give a finite Rust/Lean certificate format
   for a `M Mᵀ` solve that is independently checkable without trusting the
   randomized Krylov choices. Include a failed-instance certificate format.
7. **First degree-seven witness:** Replace estimates `n≈24–40` or `156` with a
   source, exact instance, and verified degree-7 certificate; if unavailable,
   report the smallest checked range and the next finite experiment.
8. **Density claim audit:** Verify the cited density/degree monotonicity theorem
   from the actual paper text. If the citation is not directly accessible,
   downgrade it to an explicitly unverified historical lead.

## Structural and complexity targets

9. **Decomposition theorem search:** Is there an exact published theorem for
   minimal non-2-colourable linear 3-uniform degree-4 hypergraphs that implies
   constant-size blocks? Return theorem number or a proved non-applicability.
10. **Wide non-parity hard core:** Construct the smallest strict-DEG4 wide UNSAT
    family not reducible to affine GF(2) constraints, with a verified PC/SOS
    degree lower bound. A semantic “non-XOR” label is not enough.
11. **Portfolio theorem:** State a precise residual class covered by contraction,
    GF(2) PC, parity, and SOS, then prove the union's verifier and total-resource
    bound. Identify the first class not covered.
12. **Universal quantifier test:** Separate “this class has a solver” from “all
    NP-complete problems have a solver” in a Lean theorem with the exact
    polynomial reduction hypotheses, not an informal Cook–Reckhow slogan.

## Machine and release

13. **Actual bucket emulation:** Instantiate `packBucket`/`unpackBucket` in the
    Rust Target-3 state representation and prove the Rust/Lean index convention
    agrees on every finite width anchor.
14. **Bare-metal claim:** Specify the exact machine model (word size, memory,
    instruction set, input/output encoding) under which the constant-factor
    emulation and wall-clock theorem are stated. Do not call a hosted Rust
    binary “bare silicon” without this model.
15. **Release integrity:** Verify GitLab and public GitHub branch hashes after
    the next commit, and state whether `main` is intentionally untouched. A
    release receipt must include URL, branch, commit, UTC/Eastern timestamp, and
    the rooted-build job count.

## Required answer discipline

For each question return one of: **proved by checked artifact**, **finite
measurement**, **conditional theorem with named premise**, or **open**. Give a
95% interval only for a forecast, never for a theorem. The cheapest falsifier
must be named beside every extrapolation.

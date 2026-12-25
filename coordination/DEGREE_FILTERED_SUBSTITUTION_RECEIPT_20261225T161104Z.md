# Degree-filtered substitution bridge receipt

UTC-first timestamp: 2026-12-25T16:10:52Z (11:10:52 AM EST)

Artifact: `lean/CodexDegreeFilteredSubstitution.lean` and package copy.

The five requested carriers are now kernel-checked for the concrete collapse
substitution `MvPolynomial.rename collapse` over `ℚ`:

1. `collapseSubstitution` defines the algebra homomorphism;
2. `collapse_substitution_variable` maps every variable to one target variable;
3. `collapse_substitution_variable_degree_one` proves mapped variables have
   total degree exactly one;
4. `collapse_substitution_degree_nonincreasing` proves total degree never
   increases;
5. `collapse_substitution_refutation_transfer` combines the substitution with
   the existing ideal-span bridge;
6. `collapse_substitution_degree_d_transfer_hypothesis` states the exact
   missing premises: generator degree bound, generator-image ideal containment,
   and source refutation membership. Under those premises it returns both the
   target refutation and the degree bound.

```text
lake env lean CodexDegreeFilteredSubstitution.lean
exit code: 0; elapsed 26.262 s

lake build ProjectC.CodexDegreeFilteredSubstitution
exit code: 0; overall build completed successfully (18,255 jobs)

lake build ProjectC.CodexBridgeBundle
exit code: 0; overall build completed successfully (18,283 jobs)

lake env lean CodexNewAxiomAudit.lean
exit code: 0; elapsed 26.100 s
```

The bridge is exact for variable-collapse substitutions. The remaining
splitter-specific issue is affine internal images such as `1 + X x`; their
degree-one bound and generator-image proof must still be instantiated rather
than silently inferred from `rename`.

Status: `[PROVED]` all five abstract collapse carriers; `[OPEN]` affine
punctured-Fano instantiation and full PC operational semantics.

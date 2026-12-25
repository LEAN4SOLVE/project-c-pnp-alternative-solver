# Affine monomial degree receipt

UTC-first timestamp: 2026-12-25T16:35:45Z (11:35:45 AM EST)

Artifact: `lean/CodexAffineMonomial.lean` and package copy.

The module proves total-degree nonincrease for an arbitrary multilinear
monomial under an `eval₂` substitution whose variable images have degree at
most one. The proof is decomposed into kernel-checked finite-product,
power-degree, Finsupp-support-product, and monomial-evaluation lemmas.

```text
lake env lean CodexAffineMonomial.lean
exit code: 0; elapsed 27.103 s

lake build ProjectC.CodexAffineMonomial
exit code: 0; overall build completed successfully (18,253 jobs)

lake build ProjectC.CodexBridgeBundle
exit code: 0; overall build completed successfully (18,289 jobs)

lake env lean CodexNewAxiomAudit.lean
exit code: 0; elapsed 25.847 s
affine_eval_monomial_degree_nonincreasing: standard axioms only
```

This closes the monomial degree carrier for the affine splitter substitution.
The remaining algebraic target is the six-generator ideal-containment proof;
the global reducer semantics and complete decider remain separate targets.

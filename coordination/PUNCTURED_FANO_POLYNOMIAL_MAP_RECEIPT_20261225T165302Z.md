# Punctured-Fano polynomial map receipt

UTC-first timestamp: 2026-12-25T16:52:52Z (11:52:52 AM EST)

Artifact: `lean/CodexPuncturedFanoMap.lean` and package copy.

This closes the concrete polynomial-map carrier: `mapF7` is an explicit
`MvPolynomial (Fin 7) (ZMod 2) →+* BooleanTarget` homomorphism, the six
punctured-Fano source generators are explicit, and
`punctured_fano_polynomial_generator_map_zero` proves every generator maps to
zero under the affine substitution.

```text
lake env lean CodexPuncturedFanoMap.lean
exit code: 0; elapsed 27.947 s

lake build ProjectC.CodexPuncturedFanoMap
exit code: 0; overall build completed successfully (18,255 jobs)

lake build ProjectC.CodexBridgeBundle
exit code: 0; overall build completed successfully (18,293 jobs)

lake env lean CodexNewAxiomAudit.lean
exit code: 0; elapsed 26.453 s
punctured_fano_polynomial_generator_map_zero: standard axioms only
```

The remaining bridge is now purely assembly: apply the generic ideal-span
transfer theorem to these explicit generators, then connect the source
refutation and degree filtration to a full formula-level PC refutation.

# Punctured-Fano generator-image receipt

UTC-first timestamp: 2026-12-25T16:44:48Z (11:44:48 AM EST)

Artifact: `lean/CodexPuncturedFanoIdeal.lean` and package copy.

The theorem `punctured_fano_generator_images_vanish_in_boolean_target` uses a
concrete Boolean function ring `(Fin 1 → Bool) → ZMod 2`, proves its
characteristic-two and idempotence laws, and proves all six punctured-Fano
clause polynomials vanish under the affine substitution
`(x,x,x,1+x,x,1+x,1+x)`.

```text
lake env lean CodexPuncturedFanoIdeal.lean
exit code: 0; elapsed 26.855 s

lake build ProjectC.CodexPuncturedFanoIdeal
exit code: 0; overall build completed successfully (18,255 jobs)

lake build ProjectC.CodexBridgeBundle
exit code: 0; overall build completed successfully (18,291 jobs)

lake env lean CodexNewAxiomAudit.lean
exit code: 0; elapsed 26.903 s
```

This is a concrete generator-image/semantic ideal carrier. The remaining
step is packaging the function-ring substitution as an explicit polynomial-ring
quotient homomorphism and then applying the degree-filtered ideal-span theorem
to a full formula-level refutation.

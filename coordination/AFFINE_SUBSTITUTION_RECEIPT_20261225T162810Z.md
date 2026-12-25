# Affine splitter substitution degree receipt

UTC-first timestamp: 2026-12-25T16:28:01Z (11:28:01 AM EST)

Artifact: `lean/CodexAffineImage.lean` and package copy.

The new theorem `affine_image_degree_le_one` proves that every affine image
`C(offset) + X(collapse v)` used by the punctured-Fano substitution has total
degree at most one. The accompanying theorem proves the pure variable image has
degree one and the complemented image has degree at most one.

```text
lake env lean CodexAffineImage.lean
exit code: 0; elapsed 26.799 s

lake build ProjectC.CodexAffineImage
exit code: 0; overall build completed successfully (18,253 jobs)

lake build ProjectC.CodexBridgeBundle
exit code: 0; overall build completed successfully (18,287 jobs)

lake env lean CodexNewAxiomAudit.lean
exit code: 0; elapsed 24.470 s
```

This closes the affine variable-image degree premise. The remaining affine
gap is the full polynomial/monomial degree nonincrease theorem and the concrete
generator-image containment for all six punctured-Fano polynomials.

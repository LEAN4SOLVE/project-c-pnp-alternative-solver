# Punctured-Fano Macaulay witness transfer receipt

**UTC-first:** `2026-12-27T05:40:00Z` (2026-12-27T00:40:00-05:00).  
**Module:** `lean/ProjectC/CodexPuncturedFanoMacaulay.lean`  
**Root command:** `lake build ProjectC.CodexNewAxiomAudit` from `lean/`  
**Result:** `Build completed successfully (18341 jobs).`

New declarations:

* `puncturedFanoGensPFM`: exact six-generator polynomial list;
* `puncturedFanoGensPFM_globalPhi_zero`: all six images vanish after the
  explicit Boolean idempotence hypothesis;
* `puncturedFano_macaulayWitnessRing_transfer`: a finite degree-bounded
  `MacaulayWitnessRing` witness transfers through `globalPhiBA` to the zero
  source-generator family, provided the explicit degree-nonincreasing
  hypothesis is supplied.

This answers P4 precisely: the generic carrier **does survive** the
punctured-Fano gadget under the same hypotheses, and the theorem makes the
failure boundary visible rather than hiding it.  In the unconstrained free
polynomial ring, the gadget image is `X v + X v^2`, not zero; Boolean
idempotence is a real hypothesis.

No claim is made that the global degree hypothesis automatically holds for
every polynomial or that the transfer alone yields a complete solver.


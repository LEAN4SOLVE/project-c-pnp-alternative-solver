# Bounded variable-exponent polynomial resource receipt

UTC-first timestamp: 2026-12-25T17:13:31Z

## [PROVED]

CodexPhysicalPoly.lean now contains
ounded_variable_exponent_gives_poly_bound:
if a cost is bounded by C * (n+m+2)^(exponent n m) and the varying exponent
is uniformly bounded by a finite c, then the cost satisfies the project's
single-exponent PolyResourceBound. The proof uses the monotonicity of natural
powers at the strictly positive base 
+m+2.

lake build ProjectC.CodexNewAxiomAudit completed successfully (18,293 jobs),
with the new theorem depending only on {propext, Quot.sound}.

## Interpretation

This formally captures the user's alternative polynomial criterion: an
exponent may vary with input size, but only a uniform finite ceiling matters.
It does not establish such a ceiling for the actual reducer; that remains an
open algorithmic premise.

Score: 8,071/105 = 76.8667% before this theorem; 8,083/105 = 76.9810%
after (+0.1143 points). Exponent gap 56→58; non-vacuity 84→85.

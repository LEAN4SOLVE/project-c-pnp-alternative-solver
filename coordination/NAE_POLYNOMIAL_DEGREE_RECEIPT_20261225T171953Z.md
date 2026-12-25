# NAE generator-degree receipt

UTC-first timestamp: 2026-12-25T17:19:53Z

## [PROVED]

CodexNAEPolynomialDegree.lean defines the unsigned NAE-3 polynomial over
ZMod 2 as seven explicit terms and proves:

* every constant/linear/quadratic term has total degree at most two;
* the seven-term definition equals the finite term sum;
* every NAE clause generator has total degree at most two.

lake build ProjectC.CodexNewAxiomAudit completed successfully with 18,295
jobs. The three new declarations use only standard axioms
(propext, Classical.choice, Quot.sound).

This closes the previously implicit generator-degree premise for the local
NAE polynomial. It does not prove a uniform global PC bound.

Score movement: 8,083/105 = 76.9810% → 8,114/105 = 77.2762%
(+0.2952 points). Reduction 90→91, target structure 98→99, NVD 85→87.

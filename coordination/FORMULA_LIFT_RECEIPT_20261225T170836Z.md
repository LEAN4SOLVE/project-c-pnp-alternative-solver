# Formula-level lift construction receipt

UTC-first timestamp: 2026-12-25T17:08:36Z

## [PROVED]

CodexFormulaMap.lean now includes:

* liftClause, the explicit clause lift induced by a section lift : α → β;
* liftedFormula, the source-list transformation by that lift;
* lifted_formula_sat_iff, kernel-checked semantic equivalence whenever
  collapse (lift x) = x and assignments satisfy the collapse relation.

The proof instantiates the already-proved generic mapped_formula_sat_iff and
constructs both list-membership directions explicitly. lake build
ProjectC.CodexFormulaMap succeeded (18,253 jobs), and the rooted
CodexNewAxiomAudit succeeded (18,293 jobs); the theorem uses only standard
axioms (propext, Quot.sound).

## Interpretation

This closes the generic full transformed-clause construction under a section.
It does **not** yet prove that the punctured-Fano splitter supplies one global
section for every arbitrary source formula, nor does it prove the degree-d
PC transfer for the entire generated ideal. Those remain separate [OPEN]
hypotheses rather than being silently folded into this theorem.

## Score movement

Prior: 8,034 / 105 = 76.5143%.
Current conservative score: 8,068 / 105 = 76.8381% (+0.3238 points).
Changes: Reduction 88→90, Target-class structure 97→98, NVD 83→84;
all terminal axes unchanged.

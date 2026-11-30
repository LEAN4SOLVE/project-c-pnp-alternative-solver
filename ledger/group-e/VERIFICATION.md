# Group E verification

The input base was GitLab main at `4cac54c`. The preserved source and its fence were compared against the supplied UTF-8 bytes. The final whole-file build used the repository's pinned Lean 4.36.0 and Mathlib. It completed with style/linter warnings. The built-in axiom audit checked **3,958 theorems** using only propext, Classical.choice and Quot.sound. The active registry contains 2,188 theorems and the canonical ledger has 1,076 distinct rows. [Whole-build log](lake-build.log.gz)

This change registers 59 new theorem names. Fourteen are submitted or numerically corrected declarations in §179, 44 are in the GroupE namespace in §180 including the corrected AND theorem, and one proves ledger coverage. Of the source's fifteen *types*, thirteen check as written. The normalized scalar AND claim and the incorrect numeric receipt have explicit counterexamples. The other source files, the repeated tags and every literal Group E type are covered by the cross-source audit.

Reproduction from the repository root, using the pinned Lean environment and a Rust compiler:

```sh
(cd lean && lake build ProjectC)
python3 -I tools/extract_asi.py --check
python3 -I tools/check_asi_matches.py --check
python3 -I tools/check_group_e.py
python3 -I tools/check_offered_types.py lean/.lake/GroupEOfferAudit.lean
(cd lean && lake env lean .lake/GroupEOfferAudit.lean)
rustc --edition=2021 -D warnings -O rust/group_e.rs -o /tmp/projectc-group-e
/tmp/projectc-group-e
python3 -I tools/run_rust_suite.py /tmp/projectc-group-e-suite
python3 -I tools/dependencies.py build
```

The Rust simplex uses floating-point arithmetic. The seed's rational primal and integer dual, the analytic FQ6 identity and TF2 parity bounds supply separate exact evidence. The mixed solver's 16,384 cases are differential checks against enumeration. The universal affine refutation equivalence and branch count are proved in Lean. The bit-cost analysis in the review counts Gaussian solves and bit lengths and is separate from a formal machine simulation.

The cross-source Lean type probe exited zero on all 226 occurrences across 16 preserved code blocks, including explicit negations for the two Group E exceptions. The regenerated dependency graph matches canonical SHA-256 `c7bac7cdc2d48befe12eb871c067563b2b3e262cc11994bf9e22102b704f0f67` and contains 71,096 declarations and 2,590,163 typed edges.

Sonnet's independent audit and harness from `7590117` and `9ddb47b` arrived during publication. Their module of 13 theorems compiled locally against the pinned Mathlib, with linter warnings and zero errors. Their Rust program built with Cargo and minilp 0.2.2. All 16 published structured LP optima matched the independent local replay, including the modified FQ6 padding. Their standalone declarations are outside the 3,958-theorem canonical audit count.

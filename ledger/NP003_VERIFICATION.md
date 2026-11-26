# Sheet 003 verification

The integrated Project C source has SHA-256 `46298dadc91c4731ab18e23380d234ae92861ad11d66b54ce61d2d883a8b2721`. Its registry contains 909 named theorems. The 40 canonical Sheet 002 and 003 propositions compiled together on Lean and Mathlib 4.34.1. The whole-file Lean 4.36.0 build for this exact merge is in progress. [Integrated build](https://github.com/bbarry88/001/actions/runs/45727587940)

The pre-merge Astra canonical source with SHA-256 `e26084f65155db51c9baba922b1661c77669c4ace1c75721c2b97dcd9e1fd45c` passed its full Lean 4.36.0 axiom audit for 1,417 theorem constants. Its rebuilt graph contained 885 registered names and 416 claim rows. [Pre-merge audit](https://github.com/bbarry88/001/actions/runs/45722380507)

The existing tracked dependency archive is the earlier 831-entry snapshot identified in DEPENDENCY_MAP.md. The current claim review and measurements are in the [proof report](NP003_REVIEW.md) and the [benchmark table](np003/BENCHMARK.md).

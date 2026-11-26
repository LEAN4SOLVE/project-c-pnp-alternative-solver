# Sheet 003 verification

The integrated Project C source has SHA-256 `caf05af364dd37a2b2df843ad686799d9499043d314e07be17767ff1e1b81e39`. Its registry contains 919 named theorems. The 40 canonical Sheet 002 and 003 propositions compiled together on Lean and Mathlib 4.34.1. The ten new layer theorems also passed independently on Lean 4.36.0. The whole-file Lean 4.36.0 build for the current source is in progress. [Layer verification](https://github.com/bbarry88/001/actions/runs/45729649496) · [40-offer build](https://github.com/bbarry88/001/actions/runs/45727587940) · [Full build](https://github.com/bbarry88/001/actions/runs/45729784363)

The pre-merge Astra canonical source with SHA-256 `e26084f65155db51c9baba922b1661c77669c4ace1c75721c2b97dcd9e1fd45c` passed its full Lean 4.36.0 axiom audit for 1,417 theorem constants. Its rebuilt graph contained 885 registered names and 416 claim rows. [Pre-merge audit](https://github.com/bbarry88/001/actions/runs/45722380507)

The existing tracked dependency archive is the earlier 831-entry snapshot identified in DEPENDENCY_MAP.md. The current claim review and measurements are in the [proof report](NP003_REVIEW.md) and the [benchmark table](np003/BENCHMARK.md).

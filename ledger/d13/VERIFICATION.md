# D-13 verification

Checked against GitLab 001 at c27eb450eaa750a23a3df102903e336f30821474. From this repository with its pinned Mathlib cache, run `ledger/d13/verify.sh` with Lean 4.36.0, rustc and Python on PATH. The script uses an empty temporary build directory. It regenerates the Lean certificate from its hints, compares the exact text, compiles the eight companion modules, audits all their theorem declarations transitively, runs both Rust harnesses with overflow checking, and compares the peer benchmark with its original receipt. Lean counts include compiler-generated declarations. There are 201 audited theorem declarations, zero nonstandard axioms. The canonical ProjectC.lean file and its registry were untouched and were not rebuilt.

```text
Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)
rustc 1.90.0 (1159e78c4 2025-09-14)
Companion audit D13Bounds: 9 theorems, standard axioms only
Companion audit D13Endpoint: 6 theorems, standard axioms only
Companion audit D13Pin: 8 theorems, standard axioms only
Companion audit D13Reduction: 34 theorems, standard axioms only
Companion audit D13Incidence: 50 theorems, standard axioms only
Companion audit D13EndToEnd: 12 theorems, standard axioms only
Companion audit D13NAE: 22 theorems, standard axioms only
Companion audit D13Score: 60 theorems, standard axioms only
Steiner system n=3, blocks=1, exact minimum 0.
Steiner system n=7, blocks=7, exact minimum 1.
Steiner system n=15, blocks=35, exact minimum 7.
Steiner system n=31, blocks=155, exact minimum 35.
Steiner system n=63, blocks=651, exact minimum 155.
Steiner system n=127, blocks=2667, exact minimum 651.
Unrestricted controls: 539/1050 recognized, all recognized minima agree with brute force.
Dense signed cubic inputs with fields: 72/72 recognized, every minimum agrees.
Complete NAE inputs: 10/10 recognized, every minimum agrees. Malformed input rejected.
Latin(16), seed 42: 0/65536 satisfiable row fibres.
All 17296 triple tables normalized and nonnegative, shared pair marginals agree, 256 forbidden atoms zero.
257 formulas, 1812655 output triples checked for unique pairs. All 2056 canonical extensions preserve input cost.
rs190 matched the original receipt byte for byte.
```

Also recompiled the existing Part I source in `ledger/part-h/Sonnet_PartH.lean`. Its SHA-256 is `98eb92253a1948f59565f06c435a5fddad8ebacde22210039909e52ca1fa14ec`. The separate check of its five relevant theorems returned:

```text
'SonnetPartH.clause_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'SonnetPartH.residual_energy_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'SonnetPartH.family_point' depends on axioms: [propext, Classical.choice, Quot.sound]
'SonnetPartH.deficiency_exceeds_basin' depends on axioms: [propext, Classical.choice, Quot.sound]
'SonnetPartH.G17_unsat' depends on axioms: [propext]
```

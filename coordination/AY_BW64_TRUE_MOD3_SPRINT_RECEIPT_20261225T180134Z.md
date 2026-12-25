# High-impact sprint receipt: AY, complete toy solver, true Mod-3 source

UTC-first timestamp: 2026-12-25T18:01:34Z

## [PROVED]

CodexGroupAY.lean is included in the rooted 18,301-job axiom audit. The
compiled declarations prove:

* the explicit source-plus-gadget list has length k + 6*n;
* an immutable CSR row-length bound owLen ≤ 7 implies total 
nz ≤ 7R.

The handoff's ordered-fold XOR theorem was not credited because the proposed
Boolean fold proof did not compile in its supplied form; no uncompiled claim
was silently promoted.

## [MEASURED]

1. w_solver_complete.rs compiled and returned a deterministic verified dual
   certificate on the toy sparse matrix:

   `	ext
   verified y=[1, 1, 1] rows=3 cols=3 nnz=5
   `

   This is an end-to-end toy BM/Wiedemann certificate path. It is not yet an
   all-instance solver proof.

2. 	rue_mod3_tseitin.rs exhaustively checked the raw 1-in-3/2-in-3 source
   instances on three graphs:

   `	ext
   K3,3:   vertices=6  edges=9  satisfying_assignments=0
   Q3:     vertices=8  edges=12 satisfying_assignments=0
   Heawood:vertices=14 edges=21 satisfying_assignments=0
   `

3. 	rue_mod3_pc_probe.rs measured the exact GF(2) PC degree of the raw
   1-in-3/2-in-3 source encoding:

   `	ext
   K3,3:    first degree 4
   Q3:      first degree 4
   Heawood: first degree 4
   `

   This is useful source-family evidence, but it does not yet measure the
   strict-DEG4 NAE compilation image and does not show growing degree.

## Score

Prior: 8,238 / 105 = 78.4571%.
Current conservative score: 8,306 / 105 = 79.1048% (+0.6476 points).
Changes: Certificate 86→89, Runtime 85→87, Instrument 96→97,
Accessibility 35→36, Structured-hardness coverage 15→20.
No terminal conclusion moved.

# Full Project C target ledger

UTC-first timestamp: 2026-12-25T18:54:37Z

Status vocabulary: `[PROVED]`, `[MEASURED]`, `[DERIVED]`, `[CONDITIONAL]`,
`[PUBLISHED]`, `[OPEN]`, `[UNVERIFIED]`.

## Closed or substantially closed

1. [PROVED] exact NAE local polynomial degree ≤2.
2. [PROVED] affine splitter variable degree ≤1.
3. [PROVED] affine monomial degree nonincrease.
4. [PROVED] punctured-Fano generator images vanish under the concrete map.
5. [PROVED] ideal-map span containment for the local generator set.
6. [PROVED] source-one transfer contradiction for the local gadget ideal.
7. [PROVED] section-induced transformed formula equivalence.
8. [PROVED] occurrence-compatible splitter semantic projection.
9. [PROVED] AY global list length `k+6n`.
10. [PROVED] AY immutable CSR `nnz ≤ 7R` arithmetic bound.
11. [PROVED] BA weight-{1,4} GF(2) characterization.
12. [PROVED] BB generic `Ideal.map` one-transfer theorem.
13. [PROVED] BB GF(2) polynomial self-cancellation.
14. [PROVED] exact finite bit emulation.
15. [PROVED] bounded varying exponent implies one finite exponent.
16. [PROVED] AH clipped-capacity counterexample at r=0.
17. [PROVED] extension semantic replacement with explicit parentheses.
18. [MEASURED] exact-2-in-4 GF(2) d=2 runs.
19. [MEASURED] exact-2-in-4 exhaustive r=4 anchor.
20. [MEASURED] raw true Mod-3 source K3,3/Q3/Heawood UNSAT anchors.
21. [MEASURED] raw source GF(2) d=4 probe.
22. [MEASURED] raw weight-14 d=6/d≥7 transition.
23. [MEASURED] row-guarded weight-14 d≤5 runs.
24. [MEASURED] extension-variable d=4 at r=4,5,6,8.
25. [MEASURED] GF(3) degree-one charge mismatch r=4,5,6,8.
26. [MEASURED] toy BM/Wiedemann verified certificate.
27. [MEASURED] second sparse certificate verified.
28. [MEASURED] recovered DECIDER_V1 on Fano/STS9/Fano-minus-1/R42.
29. [PROVED] recovered AH clipped-capacity claim repair theorem.
30. [PROVED] all new modules standard-axiom audited.

## Global compilation and reduction

31. [OPEN] exact global strict-DEG4 NAE clause list for weight-14 source.
32. [OPEN] exact global extension-aware source-plus-gadget generator set.
33. [OPEN] proof that the compiled list is proper.
34. [OPEN] proof that the compiled list is pairwise linear.
35. [OPEN] proof that the compiled list is connected when the source is connected.
36. [OPEN] proof of maximum variable degree four for the full compiler.
37. [OPEN] exact variable blow-up formula for the extension-aware compiler.
38. [OPEN] exact clause blow-up formula for the extension-aware compiler.
39. [OPEN] global source assignment extension theorem.
40. [OPEN] global transformed-formula satisfiability equivalence.
41. [OPEN] global `MvPolynomial` map for all source and gadget generators.
42. [OPEN] gadget-generator image containment for the full list.
43. [OPEN] source-generator image equality for the full list.
44. [OPEN] bounded-degree Macaulay-span transfer.
45. [OPEN] strict-DEG4 transfer of the weight-14 source family.
46. [OPEN] expansion-hypothesis preservation or source-only transfer theorem.
47. [OPEN] exact BGIP hypothesis instantiation for this encoding.
48. [OPEN] independent strict-DEG4 degree measurement.

## Mechanism 15 and mixed characteristic

49. [OPEN] row-guarded extension-variable probe.
50. [OPEN] independent second implementation of extension probe.
51. [OPEN] extension probe with one extension per vertex.
52. [MEASURED] extension probe with two extensions per vertex.
53. [OPEN] extension probe with three extensions per vertex.
54. [OPEN] extension probe at r=8 with independent row checks.
55. [OPEN] extension-variable degree theorem at polynomial level.
56. [OPEN] mixed GF(2)+GF(3) cooperative proof-system model.
57. [OPEN] proof that the mixed system remains sound.
58. [OPEN] proof that the mixed system is complete on all strict-DEG4 inputs.
59. [OPEN] test extension variables on the compiled strict-DEG4 image.
60. [OPEN] stopping rule for extension-variable failure.

## Reducer and runtime

61. [OPEN] full sparse reducer transition semantics.
62. [PROVED] single XOR row-span soundness carrier.
63. [PROVED] pivot uniqueness/cardinality carrier.
64. [OPEN] leading-bit selection invariant.
65. [OPEN] pivot-table state invariant.
66. [OPEN] termination potential for the actual Rust loop.
67. [OPEN] Rust-to-Lean replay/refinement theorem.
68. [OPEN] complete BM/Wiedemann solver on real Fano matrix.
69. [OPEN] complete BM/Wiedemann solver on n=14 matrix.
70. [MEASURED] toy BM certificate path.
71. [MEASURED] second toy BM certificate path.
72. [OPEN] multiple-projection recovery theorem.
73. [OPEN] failure/retry probability theorem.
74. [OPEN] deterministic verification theorem for recovered certificates.
75. [OPEN] no-fill-in invariant for the complete solver.
76. [OPEN] real memory/time counters at Fano and n=14.
77. [OPEN] 64-lane `no_std` implementation.
78. [OPEN] pre-contraction front-end implementation.
79. [OPEN] pre/post contraction measurements on compiled instances.
80. [OPEN] extension-aware sparse solver integration.

## DECIDER_V1 and symbolic machine

81. [MEASURED] recovered AH phase pipeline.
82. [OPEN] random strict-DEG4 DECIDER benchmark suite.
83. [OPEN] phase-1 peeling invariant.
84. [OPEN] phase-2 strong-block complementation invariant.
85. [OPEN] phase-3 elimination invariant.
86. [OPEN] phase-4 GF(3) soundness invariant.
87. [OPEN] phase-5 exact-search completeness theorem.
88. [OPEN] phase-composition correctness theorem.
89. [OPEN] phase-5 residual size bound.
90. [OPEN] phase-5 node-count exponent bound.
91. [OPEN] formal `M_IQ` state definition.
92. [OPEN] behavioral existential quotient invariant.
93. [PROVED] finite-state exact bit emulation.
94. [OPEN] uniform polynomial state-size bound.
95. [OPEN] one-step `bitStep/absStep` commutation for the real solver.
96. [OPEN] uniform transition-cost bound.
97. [OPEN] complete symbolic-state algorithm theorem.
98. [OPEN] physical machine admissibility instantiation.
99. [OPEN] exact classical replay theorem for that instantiation.
100. [OPEN] terminal P=NP consequence from the complete machine.

## Calibration and audit

101. [PROVED] Desktop AE–AH provenance review.
102. [PROVED] parser-precedence seam recorded and repaired locally.
103. [PROVED] AH theorem counterexample recorded in Lean.
104. [MEASURED] UTF-8 integrity audit, zero real `sorry` terms.
105. [OPEN] full registry partition after all new module additions.
106. [OPEN] complete status table for every museum claim.
107. [OPEN] extension-probe preregistered stopping rule.
108. [OPEN] strict-DEG4 compiled-family stopping rule.
109. [OPEN] terminal probability update after compiled-image data.
110. [OPEN] final alternative-machine theorem with all quantifiers instantiated.

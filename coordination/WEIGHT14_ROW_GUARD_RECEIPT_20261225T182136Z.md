# Weight-14 row-guard receipt

UTC-first timestamp: 2026-12-25T18:21:36Z

	rue_mod3_weight14_probe.rs now performs eight deterministic row-evaluation
checks for every generated shifted polynomial row before sparse elimination.
The guarded run completed for r=4,5,6,8 through d=5 with no mismatches.
The r=4 exhaustive UNSAT anchor remains zero satisfying assignments.

This raises instrument reliability only: 97→98. Score:
8,485/105 = 80.8095% → 8,488/105 = 80.8381% (+0.0286).

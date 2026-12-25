# Ground-truth anchor receipt: exact 2-in-4 Variant 2

UTC-first timestamp: 2026-12-25T17:09:39Z

ust/exact_2in4_groundtruth.rs is an independent exhaustive checker, not a
PC engine. It enumerated all 2^16 = 65,536 assignments of the r=4
(two-odd-vertex) instance and found exactly zero satisfying assignments:

clauses=8 assignments=65536 satisfying=0 ground_truth=UNSAT

This anchors the existing sparse GF(2) result (d=2) to truth for the smallest
instance. It does not establish hardness at larger sizes or a uniform bound.
The executable was moved to .trash/2026-12-25/ after the run; the source and
raw receipt remain in the repository.

Conservative score movement: Instrument reliability 95→96; total
8,071 / 105 = 76.8667% (+0.0286 points). No terminal axis moved.

# Turn progress receipt: punctured-Fano ideal transfer

UTC-first timestamp: 2026-12-25T16:59:52Z

## [PROVED]

CodexPuncturedFanoIdealTransfer.lean adds two kernel-checked carriers:

* punctured_fano_map_span_le_zero_ideal: the explicit six-generator affine
  map sends the whole source generator ideal into the zero ideal of the
  Boolean function target;
* punctured_fano_source_one_mem_span_is_impossible: if those six source
  generators generated 1, their image would put 1 in the target zero ideal,
  contradiction.

Build receipt: lake build ProjectC.CodexPuncturedFanoIdealTransfer completed
successfully as part of the 18,293-job environment. The package bridge bundle
and CodexNewAxiomAudit were rebuilt. The new theorems use only
{propext, Classical.choice, Quot.sound}.

## [MEASURED]

Fresh Rust rerun of ust/exact_2in4_pc_benchmark.rs:

* r=4, n=16: first GF(2) refutation at d=2;
* r=5, n=20: first GF(2) refutation at d=2;
* r=6, n=24: first GF(2) refutation at d=2;
* r=8, n=32: first GF(2) refutation at d=2;
* every d=1 case returned alse.

This is a replication of the earlier receipt, not evidence of a necessary
hard family; the instances are concrete and easy in the tested leg.

## Boundary kept explicit

The theorem is an ideal-image carrier. It does not prove a global
PC-completeness theorem, a necessary-hard family, or either terminal P/NP
answer. Those remain [OPEN].

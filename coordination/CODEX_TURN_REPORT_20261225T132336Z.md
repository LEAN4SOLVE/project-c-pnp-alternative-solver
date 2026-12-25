# Codex turn report — build, bridge, and exact 2-in-4 audit

Recorded: 2026-12-25T13:23:36Z (8:23:36 AM EST)

## Completed and saved

1. `lake exe cache get`: exit 0, 7131 cached files decompressed, 53.868 s.
2. `lake build ProjectC`: exit 0, 18,252 jobs, 559.939 s, no build errors;
   standard axiom audit passed over 6378 theorems with only propext,
   Classical.choice, and Quot.sound; no sorryAx/custom axioms.
3. `lean/CodexGroupAT.lean`: three faithful-emulation arithmetic theorems,
   exit 0 in 16.016 s.
4. `rust/exact_2in4_pc_benchmark.rs`: new independent sparse GF(2) PC
   benchmark. The proposed bipartite 2-in-4/1-in-4 family refutes at degree 2
   for r=4,5,6,8; r=4,5 also have brute-force SAT count zero.
5. ASI packet updated with the benchmark contradiction and build receipts.

## New mathematical finding

The prior prediction that this arithmetic Exact 2-in-4 family would climb past
degree 5 over GF(2) is false for the tested family. The four instances all have
no degree-1 refutation and a degree-2 refutation. This is a direct warning that
local truth-table degree facts do not imply family lower bounds.

## Metric movement

Overall normalized score moved from 69.30% to 69.67%. Instrument reliability,
certificate discovery, runtime assembly, information-state efficiency, and
non-vacuity increased. Structured-hardness coverage was reduced from 20% to 19%
because the proposed exact-2-in-4 family was shown to be easy rather than hard.
This downgrade is intentional: preserving truth outranks cosmetic monotonicity.

## Next work

Recover the unintegrated §§330–333/Group AO–AT artifacts, correct the R42/#46
scope, and construct or locate a genuinely non-local, strict-DEG4 hard family
before claiming any high-degree lower-bound route.

# Compiled NAE-4 image treewidth receipt

**UTC-first:** `2026-12-27T05:10:00Z` (2026-12-27T00:10:00-05:00).  
**Command:** `rustc -D warnings -O rust/nae4_to_nae3_compiled_probe.rs -o target_nae4_compiled.exe; .\target_nae4_compiled.exe`  
**Exit status:** `0`, no warnings.

The probe now also computes a certified degeneracy lower bound and a min-fill
heuristic upper bound for the compiled primal graph:

```text
=== unsigned NAE-4 -> split-Fano NAE-3 compiled-image probe ===
local truth table: 16/16 assignments agree; 14 NAE-4 rows SAT and 2 rows UNSAT
source_n=16 source_m=16 compiled_n=144 compiled_m=144 proper=true linear=true connected=true maxdeg=4 tw_lb=5 tw_ub=12 source_sat=3942 compiled_projection_sat=3942 density=1.000
source_n=20 source_m=20 compiled_n=180 compiled_m=180 proper=true linear=true connected=true maxdeg=4 tw_lb=5 tw_ub=15 source_sat=37336 compiled_projection_sat=37336 density=1.000
```

The lower bound is not a claim of large or unbounded treewidth.  The source is
periodic and satisfiable at both anchors; the upper bound is heuristic.  The
result is useful mainly because it records the structural cost of the exact
unsigned compilation and prevents the invalid inference “large treewidth
alone implies large PC degree.”


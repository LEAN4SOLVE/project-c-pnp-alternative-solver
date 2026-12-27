# Unsigned NAE-4 -> split-Fano NAE-3 compiled-image receipt

**UTC-first:** `2026-12-27T04:38:00Z` (2026-12-26T23:38:00-05:00).  
**Source:** `rust/nae4_to_nae3_compiled_probe.rs`  
**Command:** `rustc -O rust/nae4_to_nae3_compiled_probe.rs -o target_nae4_compiled.exe; .\target_nae4_compiled.exe`  
**Exit status:** `0`, no compiler warnings.

## Exact output

```text
=== unsigned NAE-4 -> split-Fano NAE-3 compiled-image probe ===
local truth table: 16/16 assignments agree; 14 NAE-4 rows SAT and 2 rows UNSAT
source_n=16 source_m=16 compiled_n=144 compiled_m=144 proper=true linear=true connected=true maxdeg=4 source_sat=3942 compiled_projection_sat=3942 density=1.000
source_n=20 source_m=20 compiled_n=180 compiled_m=180 proper=true linear=true connected=true maxdeg=4 source_sat=37336 compiled_projection_sat=37336 density=1.000
```

## What is proved by this executable

* The local unsigned compilation is exact on all `2^4=16` source assignments,
  with all `2^8` local auxiliary choices searched for each row.
* For the cyclic 4-regular source at `n=16` and `n=20`, the generated compiled
  image has the announced counts (`n+8m`, `9m`), every clause is proper, no
  variable pair is repeated, the compiled primal graph is connected, and the
  maximum occurrence is four.
* The source truth-table counts and the compiled projection counts agree
  exactly (`3942` and `37336`).

## What remains open

This is not an NP-hardness proof and not an all-characteristic lower bound.  It
uses a periodic source that is satisfiable at both measured sizes.  A global
reduction still needs a cited bounded-occurrence NAE-4 source (or a new proof),
an incidence proof for arbitrary source instances, and a genuinely hard
unsatisfiable family measured after compilation.


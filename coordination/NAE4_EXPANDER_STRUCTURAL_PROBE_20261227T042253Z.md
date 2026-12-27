# NAE-4 structural probe receipt

**UTC-first timestamp:** `2026-12-27T04:22:53Z` (2026-12-26T23:22:53-05:00).  
**Source:** `rust/nae4_expander_probe.rs`  
**Command:** `rustc -O rust/nae4_expander_probe.rs -o target_nae4_probe.exe; .\target_nae4_probe.exe`  
**Exit status:** `0` (one non-fatal compiler warning was removed from the source before this receipt).

## Purpose and limits

This is a structural probe for a complement-closed NAE-4 source family.  It constructs the cyclic 4-uniform 4-regular design with shifts `{0,1,3,7}`, checks properness, pair-linearity, and the maximum vertex occurrence, then computes a min-degree lower bound and a min-fill upper bound for primal-graph treewidth.  Exact SAT counts are run only for `n <= 20`.

This is **not** an NP-hardness proof, an asymptotic treewidth theorem, or a strict-DEG4 NAE-3 compiled-image result.  The cyclic construction has a local periodic structure; the measured treewidth bounds are therefore deliberately not extrapolated.

## Measured output

```text
=== complement-closed NAE-4 regular-linear structural probe ===
n=16 m=16 maxdeg=4 proper=true linear=true tw_lb=12 tw_ub=12 sat_count=Some(3942) elapsed_ms=1
n=20 m=20 maxdeg=4 proper=true linear=true tw_lb=12 tw_ub=15 sat_count=Some(37336) elapsed_ms=24
n=24 m=24 maxdeg=4 proper=true linear=true tw_lb=12 tw_ub=14 sat_count=None elapsed_ms=0
n=32 m=32 maxdeg=4 proper=true linear=true tw_lb=12 tw_ub=14 sat_count=None elapsed_ms=0
n=40 m=40 maxdeg=4 proper=true linear=true tw_lb=12 tw_ub=14 sat_count=None elapsed_ms=0
n=64 m=64 maxdeg=4 proper=true linear=true tw_lb=12 tw_ub=14 sat_count=None elapsed_ms=1
```

## Interpretation

1. The construction is an exact, independently checked **proper, linear, max-degree-4** NAE-4 family at density `m/n = 1`.
2. The small instances are satisfiable (`3942` and `37336` satisfying assignments), so they are not unsatisfiability witnesses.
3. The primal graph has a certified elimination lower bound of `12` and min-fill upper bounds `12–15` for these sizes.  The observed constant band is evidence of local structure, not evidence that all linear degree-4 instances have bounded treewidth.
4. A future hard-family probe must use a genuinely non-periodic 4-uniform design, add an explicit unsatisfiability mechanism (for example a verified planted contradiction), and then compile it through the unsigned sign gadget while re-checking pair-linearity and degree.  None of those stronger claims is credited by this receipt.


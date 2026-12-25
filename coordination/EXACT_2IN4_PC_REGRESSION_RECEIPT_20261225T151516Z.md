# Exact 2-in-4 GF(2) regression receipt

UTC-first timestamp: 2026-12-25T15:15:07Z (10:15:07 AM EST)

Command: `rustc -O rust/exact_2in4_pc_benchmark.rs` followed by the executable;
compile exit `0`, run exit `0`, one non-semantic unused-`mut` warning.

Results:

```text
r=4  d=1 false, d=2 true  (7 pivots / 98 pivots)
r=5  d=1 false, d=2 true  (9 pivots / 153 pivots)
r=6  d=1 false, d=2 true  (11 pivots / 220 pivots)
r=8  d=1 false, d=2 true  (15 pivots / 390 pivots)
```

This reproduces the earlier finite GF(2) finding after the independent row
guard and GF(3) implementation were added. It is `[MEASURED]`, not an
asymptotic theorem.

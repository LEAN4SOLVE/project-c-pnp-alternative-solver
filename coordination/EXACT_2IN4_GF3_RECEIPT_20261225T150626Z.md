# Exact 2-in-4 GF(3) degree-one audit

UTC-first timestamp: 2026-12-25T15:06:26Z (10:06:26 AM EST)

Source: `rust/exact_2in4_gf3_linear.rs`.

```text
rustc -O ...
compile exit: 0
run exit: 0
r=4 n=16 clauses=8  gf3_degree1_contradiction=true
r=5 n=20 clauses=10 gf3_degree1_contradiction=true
r=6 n=24 clauses=12 gf3_degree1_contradiction=true
r=8 n=32 clauses=16 gf3_degree1_contradiction=true
GF3_LINEAR_AUDIT exact=true
```

The independent augmented-matrix elimination over GF(3) finds a degree-one
linear contradiction for every tested member of the same two-1-in-4 family
whose GF(2) sparse PC degree was measured as 2. This is a finite arithmetic
receipt and does not establish an asymptotic lower or upper bound.

Status: `[MEASURED]`.


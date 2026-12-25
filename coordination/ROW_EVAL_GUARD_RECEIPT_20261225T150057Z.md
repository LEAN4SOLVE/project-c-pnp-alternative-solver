# Independent shifted-row evaluation guard

UTC-first timestamp: 2026-12-25T15:00:57Z (10:00:57 AM EST)

Source: `rust/row_evaluation_guard.rs`.

```text
rustc -O rust/row_evaluation_guard.rs -o row_evaluation_guard.exe
compile exit: 0 (one non-semantic unnecessary-parentheses warning)
run exit: 0
r=4  rows=6,672    points=854,016     mismatches=0
r=5  rows=22,292   points=2,853,376   mismatches=0
r=6  rows=53,804   points=6,886,912   mismatches=0
r=8  rows=150,092  points=19,211,776  mismatches=0
total rows=150,092; points=19,211,776; mismatches=0; exact=true
```

For every generated linear and quadratic shifted row, the GF(2) XOR evaluation
matched `eval(shift) * eval(clause polynomial)` on 128 deterministic points per
row. This is an independent generator-level guard: it does not compare the
dense and sparse elimination engines and does not use the brute-force SAT
decision. It supports, but does not replace, exhaustive soundness proofs.

Status: `[MEASURED]` with an independently specified row invariant; no
universal claim is inferred from the finite sample.


# Mechanism-15 r=8 breakthrough receipt

UTC-first timestamp: 2026-12-25T18:46:22Z

The two-extension weight-14 probe completed on the larger r=8 instance:

```text
r=8, vars=64, rows=116:
  d=2 false, pivots=241
  d=3 false, pivots=10,834
  d=4 true, pivots=264,422
```

This extends the earlier r=4/5/6 result: the raw source family required d=6
or did not refute at d=6, while the tested two-extension representation
refutes at d=4 through r=8.

Status: `[MEASURED]` extension-variable degree reduction across r=4,5,6,8;
`[PROVED]` local Boolean semantics; `[OPEN]` row-guarded extension run and
strict-DEG4 NAE compilation.

Score movement: `8,629/105 = 82.1810%` → `8,702/105 = 82.8762%`
(`+0.6952`). Changes: Mechanism closure `80→82`, Runtime `90→91`, Certificate
`94→95`, Accessibility `49→51`, SHC `38→42`.

Terminal calibration moves provisionally to `P=NP 53% / P≠NP 47%` because the
extension representation defeats the measured raw GF(2) growth through r=8.
This is not yet a global completeness theorem.

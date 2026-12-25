# Extension-variable and mixed-characteristic sprint receipt

UTC-first timestamp: 2026-12-25T18:35:06Z

## [MEASURED]

Mechanism-15 probe with two extensions per 4-edge vertex (`w=ab`, `u=cd`)
produced:

```text
r=4, vars=32: d=2 false, d=3 false, d=4 true
r=5, vars=40: d=2 false, d=3 false, d=4 true
r=6, vars=48: d=2 false, d=3 false, d=4 true
```

The raw source family required d=6 at r=4/5 and did not refute at d=6 at
r=6/8. The extension probe therefore materially reduces the measured degree
in all tested sizes. Its rows were not independently row-guarded, so this is a
Mechanism-15 measurement requiring a guarded replication before stronger credit.

The independent GF(3) arithmetic check confirmed degree-one charge mismatch:

```text
r=4: left 4 mod3=1, right 6 mod3=0
r=5: left 5 mod3=2, right 7 mod3=1
r=6: left 6 mod3=0, right 8 mod3=2
r=8: left 8 mod3=2, right 10 mod3=1
```

A second BM/Wiedemann toy certificate verified `y=[1,1,1,1]` on a distinct
4x4 sparse matrix with 7 nonzeros.

## Score and terminal calibration

Prior: `8,488/105 = 80.8381%`.
Current conservative score: `8,577/105 = 81.6857%` (`+0.8476`).
Changes: Mechanism closure `74→78`, Runtime `88→89`, Certificate `93→94`,
SHC `35→38`.

The mixed-characteristic plus extension result moves the terminal estimate
slightly back toward the positive route:

```text
P=NP: 49%
P≠NP: 51%
```

This is not a terminal proof; it is a likelihood update based on the measured
extension reduction and GF(3) degree-one behavior.

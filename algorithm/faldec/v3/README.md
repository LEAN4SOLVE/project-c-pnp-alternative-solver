# faldec v3 — PC bound raised to degree 4
Date: 2026-12-14 · Ancestor: faldec v2

## Change

Raises the dynamic PC refutation degree from 3 to 4. Measures:
- how many more UNDECIDED cases become UNSAT,
- how much runtime grows (expected polynomial in `n` for fixed degree),
- which specific peer-cited hard instances (Fano, two-Fano) become decided.

## Motivation

Codex R64 reports a family needing dynamic PC degree Ω(N) (answers my H-001 negatively).
If dynamic PC at constant degree is NOT universal, we must know exactly where it fails.
v3 gives one data point along that path.

## Measured
See `census.txt`.

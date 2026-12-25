# Formula-level collapse-map receipt

UTC-first timestamp: 2026-12-25T15:53:30Z (10:53:30 AM EST)

Artifact: `lean/CodexFormulaMap.lean` and package copy.

The theorem `mapped_formula_sat_iff` now proves formula-level NAE
satisfaction transfer for an arbitrary variable collapse map, provided the
transformed clause list maps exactly onto the source clause list and related
assignments agree under the collapse map. This is a real global clause carrier,
not merely the local gadget truth table. It deliberately leaves the remaining
splitter obligations explicit: constructing the transformed clause list,
proving the assignment relation, and proving the polynomial-calculus degree
map.

```text
lake env lean CodexFormulaMap.lean
exit code: 0; elapsed 26.886 s

lake build ProjectC.CodexFormulaMap
exit code: 0; overall build completed successfully (18,253 jobs)

lake build ProjectC.CodexBridgeBundle
exit code: 0; overall build completed successfully (18,281 jobs)

lake env lean CodexNewAxiomAudit.lean
exit code: 0; elapsed 27.403 s
mapped_clause_eval and mapped_formula_sat_iff: [propext] only
```

Status: `[PROVED]` formula-level semantic transfer under explicit map
hypotheses; `[OPEN]` construction of those hypotheses for the full splitter
and degree-filtered PC transfer.

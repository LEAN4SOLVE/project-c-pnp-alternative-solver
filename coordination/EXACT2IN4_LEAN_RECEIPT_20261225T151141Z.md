# Exact 2-in-4 two-odd arithmetic bridge receipt

UTC-first timestamp: 2026-12-25T15:11:41Z (10:11:41 AM EST)

Artifact: `lean/CodexExact2in4.lean` and package copy under `lean/ProjectC/`.

```text
lake env lean CodexExact2in4.lean
exit code: 0; elapsed 25.478 s

lake build ProjectC.CodexExact2in4
exit code: 0; target built in 25 s; overall build completed successfully

lake env lean CodexBridgeBundle.lean
exit code: 0; elapsed 28.665 s
```

The theorem `exact_two_odd_vertices_row_sum_contradiction` proves the generic
arithmetic contradiction from the left-side degree-2 sum, the right-side
two-odd row-sum identity, and incidence double counting. This is the precise
degree-one GF(3) charge obstruction used by the measured Rust family. The
finite incidence derivation of the right-side sum remains a separate model
lemma; the K4,4 finite instance is already covered by the AU theorem.

Status: `[PROVED]` arithmetic bridge; `[MEASURED]` Rust family; no asymptotic
GF(2) hardness claim follows.


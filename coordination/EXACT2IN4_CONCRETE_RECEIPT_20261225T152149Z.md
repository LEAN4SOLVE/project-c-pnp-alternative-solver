# Concrete arbitrary-r exact-2-in-4 incidence receipt

UTC-first timestamp: 2026-12-25T15:21:49Z (10:21:49 AM EST)

Artifact: `lean/CodexExact2in4Concrete.lean`, package copy, and canonical bridge
bundle.

```text
lake env lean CodexExact2in4Concrete.lean
exit code: 0; elapsed 26.374 s

lake build ProjectC.CodexExact2in4Concrete
exit code: 0; target built; overall build completed successfully (18,253 jobs)

lake build ProjectC.CodexBridgeBundle
exit code: 0; overall build completed successfully (18,273 jobs)

lake env lean CodexNewAxiomAudit.lean
exit code: 0; elapsed 27.205 s
exact2in4_variant2_arbitrary_r depends only on
{propext, Classical.choice, Quot.sound}
```

The new theorem starts from an actual finite bipartite incidence function,
forces all left row sums to 2, exactly two right row sums to 1, all remaining
right row sums to 2, and derives contradiction by `Finset.sum_comm` plus exact
finite-cardinality bookkeeping. This is a reusable arbitrary-r charge
obstruction, not merely the K4,4 instance and not an asymptotic PC claim.

Status: `[PROVED]` finite incidence contradiction; `[MEASURED]` Rust degree
results; global GF(2) hardness remains `[OPEN]`.


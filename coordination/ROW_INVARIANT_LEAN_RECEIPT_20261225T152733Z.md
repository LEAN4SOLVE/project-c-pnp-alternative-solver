# Kernel-checked exact-2-in-4 shifted-row invariant receipt

UTC-first timestamp: 2026-12-25T15:27:23Z (10:27:23 AM EST)

Artifact: `lean/CodexRowInvariant.lean` and package copy.

The four theorems prove, for arbitrary Boolean shift value `m` and clause
variables, that each generated row equals `m && clausePolynomial`:

* linear 2-in-4;
* linear 1-in-4;
* quadratic 2-in-4;
* quadratic 1-in-4.

Receipts:

```text
lake env lean CodexRowInvariant.lean: exit 0, 27.391 s
lake build ProjectC.CodexRowInvariant: exit 0, target in 23 s,
  overall 18,253 jobs
lake build ProjectC.CodexBridgeBundle: exit 0, overall 18,275 jobs
lake env lean CodexNewAxiomAudit.lean: exit 0, 25.908 s
```

The four row-invariant theorems have no axiomatic dependencies according to
`#print axioms`; the other imported bridge declarations remain within
`{propext, Classical.choice, Quot.sound}`. This formally connects the Rust
row-generation invariant to the local Boolean clause algebra, while the
bitmask-to-monomial encoding remains an implementation-level carrier.

Status: `[PROVED]` local row identities and axiom audit; `[MEASURED]` finite
Rust guard; `[OPEN]` full reducer semantics and uniform algorithm.

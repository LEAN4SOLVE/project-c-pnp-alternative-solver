# Mechanism-15 r=4 degree-4 certificate receipt

**UTC-first:** `2026-12-27T07:50:00Z` (2026-12-27T02:50:00 EST).  
**Source:** `rust/weight14_extension_certificate.rs`  
**Command:** `rustc -D warnings -O rust/weight14_extension_certificate.rs -o target_ext_cert.exe; .\target_ext_cert.exe`  
**Exit status:** `0`, no warnings.

Output:

```text
=== extension certificate probe ===
r=4 vars=32 rows=52 d=4 refutes=true pivots=24978 generated_rows=37428 certificate_terms=479 certificate_identity=true elapsed_ms=184
```

The certificate reducer found a 479-row GF(2) combination whose exact sparse
XOR is the constant column.  `certificate_identity=true` independently checks
that the selected original rows XOR to the constant row, rather than trusting
the pivot counter.

Separately, the exhaustive local row guard was run over every assignment to
each row's support variables.  Thus the current Codex guarded system has a
kernel-checked-by-exhaustive-row-evaluation degree-4 refutation under its exact
generator list.

This does **not** resolve the cross-author discrepancy; it sharpens it.  If
Fable's 32-variable system is definitionally identical and its rows are
parity-exact, the certificate should transfer.  Therefore the remaining fault
must be in generator semantics, Boolean quotient convention, row eligibility,
or Fable's reducer—not in the existence of a spurious pivot count in this
receipt.



# Symmetric terminal gadget correction receipt

**UTC-first:** `2026-12-27T07:20:00Z` (2026-12-27T02:20:00 EST).  
**Module:** `lean/ProjectC/CodexSymmetricTerminalGadget.lean`  
**Root command:** `lake build ProjectC.CodexNewAxiomAudit`  
**Result:** `Build completed successfully (18345 jobs).`

The proposed construction “two degree-one terminal clauses around one
punctured-Fano core” was formalized exactly.  Its projection is:

```text
∃ core variables, gadget(y,z,core) ↔ y = z
```

The theorem `symmetricTerminalEquality_is_not_sign` proves that the same
construction has no witness at `(y,z)=(false,true)`.  Therefore it is a
symmetric `(1,1)` **equality** gadget, not a symmetric sign gadget.

This directly corrects the ASI claim that the four-line degree-one-terminal
argument by itself constructs a `(1,1)` sign gadget.  It only constructs
negated copies of equal core values; an additional opposite-polarity relation
is still required for inequality.


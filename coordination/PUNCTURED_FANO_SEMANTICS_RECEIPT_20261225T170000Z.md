# Punctured-Fano local semantic bridge receipt

UTC-first timestamp: 2026-12-25T17:00:00Z (12:00:00 PM EST)

Artifact: `lean/CodexPuncturedFano.lean` and package copy under
`lean/ProjectC/`.

```text
lake env lean CodexPuncturedFano.lean
exit code: 0; elapsed 24.892 s

lake build ProjectC.CodexPuncturedFano
exit code: 0; target built in 25 s; overall build completed successfully

lake env lean CodexBridgeBundle.lean
exit code: 0; elapsed 27.018 s
```

The compiled theorems establish:

* every satisfying six-clause gadget assignment forces all three terminals
  equal;
* both Boolean terminal orientations have an explicit satisfying extension;
* existentially eliminating the four internal variables is exactly the
  equality relation on the three terminals.

This closes the local semantics of the splitter gadget. It does not by itself
prove a global formula-level reduction or a polynomial-calculus degree bound.

Status: `[PROVED]` local gadget semantics; `[OPEN]` global assignment-map and
degree-transfer assembly.

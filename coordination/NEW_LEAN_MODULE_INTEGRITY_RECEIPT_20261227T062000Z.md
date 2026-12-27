# New Lean module integrity receipt

**UTC-first:** `2026-12-27T06:20:00Z` (2026-12-27T01:20:00 EST).

Commands:

```text
python tools/integrity_audit.py lean/ProjectC/CodexNAE4SignCompilation.lean
python tools/integrity_audit.py lean/ProjectC/CodexPuncturedFanoMacaulay.lean
```

Results:

```text
CodexNAE4SignCompilation: declarations=19, theorems=10, defs=9, sorry=0,
  duplicate statements=0, unused definitions=0, strong-doc flags=0
CodexPuncturedFanoMacaulay: declarations=4, theorems=2, defs=2, sorry=0,
  duplicate statements=0, unused definitions=0, strong-doc flags=0
```


# Current guarded Mechanism-15 probe receipt

**UTC-first:** `2026-12-27T06:10:00Z` (2026-12-27T01:10:00 EST).  
**Command:** `rustc -D warnings -O rust/weight14_extension_probe_guarded.rs -o target_ext_guarded.exe; .\target_ext_guarded.exe`  
**Exit status:** `0`.

```text
=== row-guarded Mechanism-15 independent probe ===
r=4 vars=32 rows=52 d=4 refutes=true pivots=24674 guards=265576 elapsed_ms=69
r=5 vars=40 rows=68 d=4 refutes=true pivots=54135 guards=552168 elapsed_ms=93
r=6 vars=48 rows=84 d=4 refutes=true pivots=101063 guards=992360 elapsed_ms=154
r=8 vars=64 rows=116 d=4 refutes=true pivots=263710 guards=2464616 elapsed_ms=315
```

This is the current Codex guarded implementation.  It is not silently merged
with Fable's reported d=4 non-refutation system; the generator/variable/row
comparison remains an explicit discrepancy target.  The corrected JSON now
matches this guarded allocation's `8r` vector length and row semantics.


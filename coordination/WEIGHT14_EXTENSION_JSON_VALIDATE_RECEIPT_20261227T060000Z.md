# Mechanism-15 JSON independent validation receipt

**UTC-first:** `2026-12-27T06:00:00Z` (2026-12-27T01:00:00 EST).  
**Command:** `python tools/validate_weight14_extension_json.py coordination/weight14_extension_r4_generators.json coordination/weight14_extension_r5_generators.json coordination/weight14_extension_r6_generators.json`  
**Exit status:** `0`.

```text
{"extensions": 6, "path": "coordination/weight14_extension_r4_generators.json", "r": 4, "rows": 52, "status": "PASS", "variables": 32}
{"extensions": 8, "path": "coordination/weight14_extension_r5_generators.json", "r": 5, "rows": 68, "status": "PASS", "variables": 40}
{"extensions": 10, "path": "coordination/weight14_extension_r6_generators.json", "r": 6, "rows": 84, "status": "PASS", "variables": 48}
```

The validator independently checked the shift set, allocation, unused slots,
row family, edge order, exact GF(2) monomial masks, row counts, and mask bounds.
It caught two defects in the first export: variable IDs had been mixed with
monomial masks, and the compact `8r-4` abstract count had been presented as if
it were the guarded implementation's actual vector length.  Both are fixed in
the current JSON and the correction is recorded in the Fable addendum.


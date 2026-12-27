# Mechanism-15 canonical generator JSON receipt

**UTC-first:** `2026-12-27T05:30:00Z` (2026-12-27T00:30:00-05:00).  
**Exporter:** `tools/export_weight14_extension_json.py`  
**Schema:** `ProjectC.weight14.extension.v1`

The exporter makes the disputed generator system diffable.  It records the
shift set, base edge-variable count, exceptional right vertices, every
extension allocation `(w,u)`, each row family, edge order, and GF(2)
monomial masks.  It follows the guarded probe's allocation exactly:

* left vertices: extension slots `0..r-1`;
* right vertices `0,1`: weight-2 rows only, no extensions;
* remaining right vertices: extension slots `r+v`;
* total vector length: `8r` in the guarded implementation (the compact abstract count is `8r-4`);
* rows: `16r-12`.

Generated files and exact SHA-256 hashes:

```text
coordination/weight14_extension_r4_generators.json
  variables=32 rows=52 extensions=6
  1392A533329E9A5C24F2FCBDDF8978D6FE54B0D92993951ECB838BDF8E3A3887

coordination/weight14_extension_r5_generators.json
  variables=40 rows=68 extensions=8
  0C65BDF22F4F988238D263191CCF7F86FF75C5B7E654E090961275514CC8A1CE

coordination/weight14_extension_r6_generators.json
  variables=48 rows=84 extensions=10
  7A8495563781F1B9D93774C205FDD4D22025DB04E4F77B30899E50B1BD7F96CD
```

This closes the **serialization** target, not the cross-author reconciliation
target.  Fable's implementation must be exported in the same schema and
diffed row-for-row before the d=4/d=5 discrepancy is resolved.


## Correction discovered by the validator — 2026-12-27T06:05:00Z

The first JSON export exposed a real allocation discrepancy. The guarded Codex
implementation allocates right-side extension slots as `r+v`, leaving two
unused slots; therefore its actual vector lengths are `8r`, not the compact
`8r-4` count suggested by the abstract formula. The corrected canonical JSON
now records `variable_count=8r` and an explicit `unused_variable_ids` field.

Corrected validated counts:

```text
r=4: variables=32, rows=52, extensions=6
r=5: variables=40, rows=68, extensions=8
r=6: variables=48, rows=84, extensions=10
```

Corrected hashes:

```text
r4 1392A533329E9A5C24F2FCBDDF8978D6FE54B0D92993951ECB838BDF8E3A3887
r5 0C65BDF22F4F988238D263191CCF7F86FF75C5B7E654E090961275514CC8A1CE
r6 7A8495563781F1B9D93774C205FDD4D22025DB04E4F77B30899E50B1BD7F96CD
```

The independent validator now passes all three files. This correction is the
exact kind of discrepancy the JSON target was meant to expose; the earlier
compact `8r-4` wording is withdrawn for the guarded implementation.



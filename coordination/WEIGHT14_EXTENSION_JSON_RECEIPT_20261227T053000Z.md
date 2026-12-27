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
* total variables: `8r-4`;
* rows: `16r-12`.

Generated files and exact SHA-256 hashes:

```text
coordination/weight14_extension_r4_generators.json
  variables=28 rows=52 extensions=6
  80CFB8C0B20879227AB1D8683220EE1CEBCC4A822440FEFD4BAF657B745F9378

coordination/weight14_extension_r5_generators.json
  variables=36 rows=68 extensions=8
  EC8A00BEACAE33E8146D259D4A4385B001049E548AD6939143998284DEAA0F89

coordination/weight14_extension_r6_generators.json
  variables=44 rows=84 extensions=10
  E8D62C23CF78D2AD708C16C2B45EAD6E4FA2D4E9DF48B939E714EBA510B7348B
```

This closes the **serialization** target, not the cross-author reconciliation
target.  Fable's implementation must be exported in the same schema and
diffed row-for-row before the d=4/d=5 discrepancy is resolved.


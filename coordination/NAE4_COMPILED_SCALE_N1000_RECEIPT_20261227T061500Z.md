# NAE-4 compiled-image scale extension to n=1000

**UTC-first:** `2026-12-27T06:15:00Z` (2026-12-27T01:15:00 EST).  
**Command:** `rustc -D warnings -O rust/nae4_to_nae3_compiled_probe.rs -o target_nae4_scale.exe; .\target_nae4_scale.exe`  
**Exit status:** `0`; measured wall time approximately `6.69 s`.

New largest scale line:

```text
source_n=1000 source_m=1000 compiled_n=9000 compiled_m=9000
proper=true linear=true connected=true maxdeg=4
tw_deg_lb=5 tw_mmw_lb=8 tw_ub=14
source_sat=None compiled_projection_sat=0 density=1.000
```

The same `(5,8,14)` structural instrument triple persists at compiled size
9000.  This remains a periodic SAT negative control, not a theorem about all
target instances and not a PC-degree lower bound.


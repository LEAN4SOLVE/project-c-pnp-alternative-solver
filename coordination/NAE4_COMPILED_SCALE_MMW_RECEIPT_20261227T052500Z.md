# NAE-4 compiled-image scale with minor-min-width bounds

**UTC-first:** `2026-12-27T05:25:00Z` (2026-12-27T00:25:00-05:00).  
**Command:** `rustc -D warnings -O rust/nae4_to_nae3_compiled_probe.rs -o target_nae4_scale.exe; .\target_nae4_scale.exe`  
**Exit status:** `0`.

The probe now reports three separate structural quantities:

* `tw_deg_lb`: degeneracy lower bound;
* `tw_mmw_lb`: minor-min-width contraction lower bound;
* `tw_ub`: width of the produced min-fill elimination order.

```text
source_n=16 compiled_n=144 tw_deg_lb=5 tw_mmw_lb=8 tw_ub=12 source_sat=Some(3942) compiled_projection_sat=3942
source_n=20 compiled_n=180 tw_deg_lb=5 tw_mmw_lb=8 tw_ub=15 source_sat=Some(37336) compiled_projection_sat=37336
source_n=240 compiled_n=2160 tw_deg_lb=5 tw_mmw_lb=8 tw_ub=14 source_sat=None compiled_projection_sat=0
source_n=320 compiled_n=2880 tw_deg_lb=5 tw_mmw_lb=8 tw_ub=14 source_sat=None compiled_projection_sat=0
source_n=400 compiled_n=3600 tw_deg_lb=5 tw_mmw_lb=8 tw_ub=14 source_sat=None compiled_projection_sat=0
```

The minor-min-width lower bound improves the plain degeneracy lower bound from
5 to 8 on this compiled family, but it also stays constant through compiled
size 3600.  The min-fill upper bound stays at 14 for the three larger cases.
This is a stronger answer to P1/P5 for the exact cyclic family, while still
not being a class-wide treewidth theorem or a PC-degree lower bound.


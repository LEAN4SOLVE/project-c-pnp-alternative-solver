# Exact native AG(2,3) treewidth and UNSAT receipt

**UTC-first:** `2026-12-27T06:45:00Z` (2026-12-27T01:45:00 EST).  
**Command:** `python tools/exact_ag23_treewidth.py`  
**Exit status:** `0`.

```text
AG23 exact_treewidth=8 witness=(0, 1, 2, 3, 4, 5, 6, 7, 8) sat_colourings=0 assignments=512
```

This independently confirms the native AG(2,3) core is:

* exact primal treewidth `8`;
* proper, linear, 3-uniform by its canonical 12-line list;
* unsatisfiable as an NAE-3 / 2-colouring instance, with all `512` assignments
  rejected.

It is a native in-class hard core; no NAE-4 compilation or sign gadget is
needed.  The receipt does not by itself prove unbounded hardness as n grows.


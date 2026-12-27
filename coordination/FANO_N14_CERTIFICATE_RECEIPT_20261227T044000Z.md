# Corrected Fano / AG(2,3) Macaulay certificate receipt

**UTC-first:** `2026-12-27T04:40:00Z` (2026-12-26T23:40:00-05:00).  
**Command:** `rustc -D warnings -O rust/bw_solver_fano_n14.rs -o target_fano_n14.exe; .\target_fano_n14.exe`  
**Exit status:** `0`.

```text
=== real Macaulay Wiedemann drivers ===
Fano: n=7 clauses=7 degree=5 rows=448 cols=120 nnz=1078 base_solved=false retry_verified=false retry_count=0 direct_refutes=true direct_pivots=109 certificate_verified=true one_bit_corruption_rejected=true certificate_row=Some(384) elapsed_ms=70
AG2_3_d4: n=9 clauses=12 degree=4 rows=552 cols=256 nnz=2136 base_solved=false retry_verified=false retry_count=0 direct_refutes=true direct_pivots=223 certificate_verified=true one_bit_corruption_rejected=true certificate_row=Some(460) elapsed_ms=141
AG2_3_d5: n=9 clauses=12 degree=5 rows=1560 cols=382 nnz=4584 base_solved=false retry_verified=false retry_count=0 direct_refutes=true direct_pivots=368 certificate_verified=true one_bit_corruption_rejected=true certificate_row=Some(1300) elapsed_ms=931
```

The AG(2,3) list used here is the corrected proper 12-clause list.  This
receipt confirms direct sparse elimination and certificate verification; it
does not credit the scalar Wiedemann path, which remains a known rectangular
counterexample and is deliberately reported as `base_solved=false`.


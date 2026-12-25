# Real Macaulay certificate extraction receipt

UTC-first timestamp: 2026-12-25T19:32:24Z

The direct sparse reducer was extended to carry a row-combination bitset and
verify the resulting dual certificate, rather than merely returning a boolean.
Command: ustc -O rust/bw_solver_fano_n14.rs -o bw_solver_fano_n14.exe && bw_solver_fano_n14.exe

`
=== real Macaulay Wiedemann drivers ===
Fano: n=7 clauses=7 degree=5 rows=448 cols=120 nnz=1078 base_solved=false retry_verified=false retry_count=0 direct_refutes=true direct_pivots=109 certificate_verified=true certificate_row=Some(384) elapsed_ms=47
AG2_3: n=9 clauses=12 degree=5 rows=1560 cols=382 nnz=4336 base_solved=false retry_verified=false retry_count=0 direct_refutes=false direct_pivots=364 certificate_verified=false certificate_row=None elapsed_ms=1347
`

certificate_verified=true means the extracted combination satisfies
Mᵀ y=e₀ by a separate pass. The current Wiedemann reconstruction still
fails to recover it, so the direct certificate path is accepted as the
operational ground truth and the BM repair remains explicit.

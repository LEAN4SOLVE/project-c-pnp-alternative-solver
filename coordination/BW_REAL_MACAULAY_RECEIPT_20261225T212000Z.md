# Real Macaulay Wiedemann/PC receipt

UTC-first timestamp: 2026-12-25T19:28:55Z

Command: ustc -O rust/bw_solver_fano_n14.rs -o bw_solver_fano_n14.exe && bw_solver_fano_n14.exe

`
=== real Macaulay Wiedemann drivers ===
Fano: n=7 clauses=7 degree=5 rows=448 cols=120 nnz=1078 base_solved=false retry_verified=false retry_count=0 direct_refutes=true direct_pivots=109 elapsed_ms=49
AG2_3: n=9 clauses=12 degree=5 rows=1560 cols=382 nnz=4336 base_solved=false retry_verified=false retry_count=0 direct_refutes=false direct_pivots=364 elapsed_ms=1344
`

The exact sparse reducer independently finds a degree-5 Fano refutation
(direct_refutes=true) with 109 inserted pivots. The current minimal
Wiedemann implementation fails to recover a verified certificate even after
32 deterministic projections; that failure is recorded rather than hidden.
AG(2,3) has no degree-5 direct refutation in this generated matrix, so no
claim is made about its minimum degree beyond this test.

This closes the real-matrix execution target as a measured diagnostic and
opens a concrete repair target for the BM reconstruction/projection layer.

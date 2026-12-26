# AG(2,3)/STS(9) clause-list correction

UTC-first timestamp: 2026-12-26T22:42:24Z

The earlier `rust/bw_solver_fano_n14.rs` driver used an incorrect AG(2,3)
clause generator containing duplicates and non-proper triples. That made its
`direct_refutes=false` report invalid as an AG(2,3) result. The error was found
by comparing the generator against the exact STS(9) list in the inherited
Fable source:

```text
[0,1,2] [3,4,5] [6,7,8]
[0,3,6] [1,4,7] [2,5,8]
[0,4,8] [1,5,6] [2,3,7]
[0,5,7] [1,3,8] [2,4,6]
```

The generator was corrected and rerun.

Corrected output:

```text
Fano: n=7 clauses=7 degree=5 rows=448 cols=120 nnz=1078
  direct_refutes=true
  certificate_verified=true
  one_bit_corruption_rejected=true

AG2_3_d4: n=9 clauses=12 degree=4 rows=552 cols=256 nnz=2136
  direct_refutes=true
  certificate_verified=true
  one_bit_corruption_rejected=true

AG2_3_d5: n=9 clauses=12 degree=5 rows=1560 cols=382 nnz=4584
  direct_refutes=true
  certificate_verified=true
  one_bit_corruption_rejected=true
```

This correction validates Fable's statement that the correct AG(2,3)/STS(9)
instance refutes at degree 4. The earlier no-certificate result is withdrawn
as an instrument-construction error, not as a mathematical claim.

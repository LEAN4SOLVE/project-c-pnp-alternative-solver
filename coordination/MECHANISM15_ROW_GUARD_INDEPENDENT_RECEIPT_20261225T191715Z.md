# Mechanism-15 row-guard and independent reducer receipts

UTC-first timestamp: 2026-12-25T19:17:15Z

## Primary row-guarded probe
Command: ustc -O rust/weight14_extension_probe_guarded.rs -o target/weight14_extension_probe_guarded.exe && target/weight14_extension_probe_guarded.exe

`
=== row-guarded Mechanism-15 independent probe ===
r=4 vars=32 rows=52 d=4 refutes=true pivots=24674 guards=265576 elapsed_ms=69
r=5 vars=40 rows=68 d=4 refutes=true pivots=54135 guards=552168 elapsed_ms=99
r=6 vars=48 rows=84 d=4 refutes=true pivots=101063 guards=992360 elapsed_ms=142
r=8 vars=64 rows=116 d=4 refutes=true pivots=263710 guards=2464616 elapsed_ms=321
`

All generated shifted rows passed all eight deterministic Boolean evaluation guards; zero mismatches.

## Independent HashSet reducer
Command: ustc -O rust/weight14_extension_probe_independent.rs -o target/weight14_extension_probe_independent.exe && target/weight14_extension_probe_independent.exe

`
independent r=4 vars=32 d=4 refutes=true pivots=24978 guards=265576 ms=50
independent r=5 vars=40 d=4 refutes=true pivots=54541 guards=552168 ms=88
independent r=6 vars=48 d=4 refutes=true pivots=101572 guards=992360 ms=146
`

The second implementation uses monomial-mask HashSet parity and a separate
pivot map; it agrees on the first three sizes and independently verifies every
row. This closes the row-guard target and the independent-repeat target as
[MEASURED], not as a universal degree theorem.

# Explicit cyclic 4-regular weight-14 source probe

UTC-first timestamp: 2026-12-26T23:02:47Z

Spectrum command: python tools/cyclic_bipartite_spectrum.py

r=8 shifts=(0, 1, 4, 7) gcd=1 lambda2=2.000000000000 ramanujan_bound=3.464101615138
r=12 shifts=(0, 4, 9, 10) gcd=1 lambda2=2.000000000000 ramanujan_bound=3.464101615138
r=16 shifts=(3, 5, 6, 10) gcd=1 lambda2=2.326846269605 ramanujan_bound=3.464101615138
r=20 shifts=(1, 3, 4, 10) gcd=1 lambda2=2.236067977500 ramanujan_bound=3.464101615138

Rust command: rustc -O rust/weight14_ramanujan_probe.rs && rust/weight14_ramanujan_probe.exe


Status: all row guards passed; r=8 and r=12 did not refute at d=5; r=16/r=20 did not refute at d=4. This is GF(2) source-family evidence only; GF(3) and strict-DEG4 NAE compilation remain separate.
r=8 shifts=(0, 1, 4, 7) gcd=1 lambda2=2.000000000000 ramanujan_bound=3.464101615138
r=12 shifts=(0, 4, 9, 10) gcd=1 lambda2=2.000000000000 ramanujan_bound=3.464101615138
r=16 shifts=(3, 5, 6, 10) gcd=1 lambda2=2.326846269605 ramanujan_bound=3.464101615138
r=20 shifts=(1, 3, 4, 10) gcd=1 lambda2=2.236067977500 ramanujan_bound=3.464101615138
=== explicit cyclic 4-regular Ramanujan-candidate weight14 probe ===
r=8 shifts=[0, 1, 4, 7] n=32 rows=16 d=4 refutes=false pivots=16736 guards=155648 ms=14
r=8 shifts=[0, 1, 4, 7] n=32 rows=16 d=5 refutes=false pivots=135186 guards=1369472 ms=261
r=12 shifts=[0, 4, 9, 10] n=48 rows=24 d=4 refutes=false pivots=59116 guards=521728 ms=62
r=12 shifts=[0, 4, 9, 10] n=48 rows=24 d=5 refutes=false pivots=748062 guards=6964288 ms=1273
r=16 shifts=[3, 5, 6, 10] n=64 rows=32 d=4 refutes=false pivots=143288 guards=1232896 ms=162
r=20 shifts=[1, 3, 4, 10] n=80 rows=40 d=4 refutes=false pivots=283588 guards=2403840 ms=405

Status: all row guards passed; r=8 and r=12 did not refute at d=5; r=16/r=20 did not refute at d=4. This is GF(2) source-family evidence only; GF(3) and strict-DEG4 NAE compilation remain separate.

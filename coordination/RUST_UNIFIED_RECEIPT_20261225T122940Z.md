# Codex empirical receipt: unified.rs

Recorded: 2026-12-25T12:29:40.2857115Z (7:29:40 AM -05:00)
Source: algorithm/asi_audit/unified.rs
Compiler: rustc 1.96.0 (ac68faa20 2026-05-25), ustc -O
Exit code: 0

Results:
- R80 regression: driver UNSAT; brute force UNSAT; agree.
- Fano 7v/7c: driver UNSAT; brute force UNSAT; agree; 15 nodes, 100 us.
- Fano-minus-1 7v/6c: driver SAT; brute force SAT; agree.
- Codex R42 27v/35c: driver UNSAT; 147 nodes, 390 us; exhaustive 2^27 brute force skipped by source.
- Random sweep: 3520 instances; disagreements 0; false UNSAT 0; false SAT 0.

Scope: this is a finite empirical receipt for the unified driver. It is not a
class-wide theorem and does not establish a polynomial worst-case bound.

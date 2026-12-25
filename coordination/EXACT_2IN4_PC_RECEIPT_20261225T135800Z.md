# Exact 2-in-4 / 1-in-4 independent benchmark receipt

Recorded: 2026-12-25T13:22:28.6580160Z (8:22:28 AM -05:00)
Source: rust/exact_2in4_pc_benchmark.rs
Compiler: rustc 1.96.0, -O
Exit code: 0

Concrete generated family:
- r=4: n=16, 8 clauses, brute-force SAT count 0, GF(2) PC first refutation d=2.
- r=5: n=20, 10 clauses, brute-force SAT count 0, GF(2) PC first refutation d=2.
- r=6: n=24, 12 clauses, GF(2) PC first refutation d=2.
- r=8: n=32, 16 clauses, GF(2) PC first refutation d=2.

At d=1 the engine did not refute any of the four instances; at d=2 it
refuted all four. This directly contradicts the prior ASI prediction that the
proposed bipartite exact-2-in-4 family would climb past degree 5 over GF(2).
It also shows why the local truth-table degree claims cannot be extrapolated to
family lower bounds. The family is an arithmetic UNSAT witness, not a hard PC
family.

The benchmark uses a sparse symmetric-difference row reducer and independently
checked r=4,5 satisfiability by exhaustive Boolean enumeration.

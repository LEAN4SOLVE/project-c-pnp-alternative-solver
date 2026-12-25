# DECIDER_V1 exhaustive oracle regression receipt

UTC-first timestamp: 2026-12-25T20:41:09Z

Command: ustc -O rust/decider_v1_oracle_regression.rs -o decider_v1_oracle_regression.exe && decider_v1_oracle_regression.exe

`
=== DECIDER_V1 EXHAUSTIVE ORACLE REGRESSION ===
checked=16 mismatches=0
`

The derived harness enumerates all 16 subformulas of a four-variable
four-clause NAE family, compares the Phase-5 residual solver against a direct
2^4 oracle, and verifies every returned witness independently. This is a
finite regression only; it does not establish uniform completeness or a
polynomial bound.

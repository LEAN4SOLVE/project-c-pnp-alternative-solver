# Strict-DEG4 split and probe receipt

UTC-first timestamp: 2026-12-25T19:44:56Z

Commands: ustc -O rust/split_to_deg4_normalized.rs ... and
ustc -O rust/strict_deg4_pc_probe.rs ....

`
punctured_fano_gadget_sat_assignments=10 terminal_patterns={(true, true, true), (false, false, false)}
R42 split high=[1, 3, 8, 10, 15, 17, 20, 24, 25, 26]
R42: n=86 m=95 maxdeg=4 linear=true connected=true used=86 pairs=285
Claude46 split high=[1, 3, 5, 8, 9, 11, 15, 16, 19, 20, 22, 24]
Claude46: n=100 m=114 maxdeg=4 linear=true connected=true used=100 pairs=342
R42 n=86 m=95
  d=2 refuted=true pivots=91 rows=95 ms=0
Claude46 n=100 m=114
  d=2 refuted=true pivots=114 rows=114 ms=1
`

This is an empirical strict-DEG4 compilation receipt for the two museum
benchmarks. It verifies properness, linearity, connectedness, and maximum
variable degree four in Rust, but it is not a Lean proof of the compiler and
it does not establish hardness: both split images refute at degree 2 in this
probe.

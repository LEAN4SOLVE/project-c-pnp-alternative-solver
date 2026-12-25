# Corrected strict-DEG4 PC probe receipt

Recorded: 2026-12-25T14:03:22.9680293Z (9:03:22 AM -05:00)
Source: rust/strict_deg4_pc_probe.rs
Compiler: rustc 1.96.0 -O
Exit code: 0

Measured on the normalized structural lifts:
- R42 lift: n=86, m=95; GF(2) PC refuted at d=2.
- Claude46 lift: n=100, m=114; GF(2) PC refuted at d=2.

Interpretation: these corrected instances are valid strict-DEG4 structural
lifts, but they are not evidenced as hard PC instances. The d=2 result is a
measured property of these concrete lifts, not a universal mathematical
falsity claim about all such instances. It reinforces the distinction between
structural validity and necessary hardness.

The d=5 engine was not attempted in this probe because the monomial universe
at n=86/100 is much larger; d=2 already settles that these particular lifts do
not serve as high-degree candidates.

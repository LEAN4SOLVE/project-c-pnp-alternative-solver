# Normalized strict-DEG4 split receipt

Recorded: 2026-12-25T13:58:56.0649152Z (8:58:56 AM -05:00)
Source: rust/split_to_deg4_normalized.rs
Compiler: rustc 1.96.0 -O
Exit code: 0

The punctured-Fano gadget exhaustive audit found:
  10 satisfying assignments;
  terminal patterns exactly (false,false,false) and (true,true,true).
Thus the gadget forces its three terminals equal and admits both orientations.

Normalized split outputs:
- R42: high variables [1,3,8,10,15,17,20,24,25,26]; n=86, m=95;
  proper=true, linear=true, max degree=4, connected=true.
- Claude46: high variables [1,3,5,8,9,11,15,16,19,20,22,24];
  n=100, m=114; proper=true, linear=true, max degree=4, connected=true.

This is a structural strict-DEG4 construction. A full PC-degree transfer still
requires the ideal/substitution theorem; the local gadget semantics are now
exhaustively verified.

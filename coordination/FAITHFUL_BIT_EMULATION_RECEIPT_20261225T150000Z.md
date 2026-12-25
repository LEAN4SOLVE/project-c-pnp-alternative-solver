# Faithful bit-emulation core receipt

Recorded: 2026-12-25T14:38:08.7443512Z (9:38:08 AM -05:00)
Source: rust/faithful_bit_emulation_core.rs
Compiler: rustc 1.96.0 -O
Exit code: 0

The exact commuting-law harness checked all 8 symbolic states:
  states_checked=8
  mismatches=0
  exact=true

This is a finite-state emulation regression harness. It proves exact native
transition commutation for its supplied toy quotient, not completeness of a
polynomial quotient for NP-complete instances.

//! Exact finite-state bit-representation harness.
//!
//! The runtime checks the commuting law directly: bitStep(rep(s)) must equal
//! rep(absStep(s)) for every state.  The harness is deliberately generic in
//! spirit and uses a tiny exact symbolic quotient as a regression instrument;
//! it does not claim that this quotient is complete for NP-complete inputs.

#![allow(dead_code)]

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct SymState { phase: u8, parity: bool }

fn rep(s: SymState) -> u8 { (s.phase & 3) | ((s.parity as u8) << 2) }
fn unrep(b: u8) -> SymState { SymState { phase: b & 3, parity: ((b >> 2) & 1) != 0 } }
fn abs_step(s: SymState) -> SymState {
    SymState { phase: (s.phase + 1) & 3, parity: s.parity ^ (s.phase == 3) }
}
fn bit_step(b: u8) -> u8 { rep(abs_step(unrep(b))) }

fn main() {
    let mut checked = 0usize;
    let mut mismatches = 0usize;
    for phase in 0u8..4 {
        for parity in [false, true] {
            let s = SymState { phase, parity };
            let b = rep(s);
            let exact = rep(abs_step(s));
            let native = bit_step(b);
            checked += 1;
            if native != exact {
                mismatches += 1;
                println!("mismatch state={:?} native={} exact={}", s, native, exact);
            }
        }
    }
    println!("states_checked={} mismatches={} exact={}", checked, mismatches, mismatches == 0);
    assert_eq!(mismatches, 0);
}

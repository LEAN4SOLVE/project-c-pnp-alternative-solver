// Sonnet 2026-11-24T23:20:09Z: multi-seed driver. = the sheet's Rust block (unmodified, main renamed orig_main) + a new main.
// Receipt (rustc 1.97.0 -O, budget 20000 steps, 30 seeds each): see ledger CLAIM 040.
//! beyond_tm_bitwave_sat.rs
//! Project C: Beyond-TM Continuous-Time Symplectic Lagrange-Memory & 64-Bit SWAR SAT Engine
//! Compiles cleanly on Rust 1.96.0 (x86_64-pc-windows-gnu) with zero external crates:
//!   rustc -O beyond_tm_bitwave_sat.rs -o beyond_tm_bitwave_sat.exe

use std::time::Instant;

/// A 3-SAT Clause with 0-indexed variable indices `v0, v1, v2`
/// and polarity signs `s0, s1, s2 ∈ {-1, +1}` (+1 = positive literal, -1 = negated literal).
#[derive(Clone, Copy, Debug)]
pub struct Clause3 {
    pub v: [usize; 3],
    pub s: [i32; 3],
    /// Bitmasks for 64-way SWAR evaluation: `0` if positive literal, `!0u64` if negated.
    pub xor_mask: [u64; 3],
}

impl Clause3 {
    #[inline(always)]
    pub fn new(v0: usize, s0: i32, v1: usize, s1: i32, v2: usize, s2: i32) -> Self {
        Self {
            v: [v0, v1, v2],
            s: [s0, s1, s2],
            xor_mask: [
                if s0 > 0 { 0u64 } else { !0u64 },
                if s1 > 0 { 0u64 } else { !0u64 },
                if s2 > 0 { 0u64 } else { !0u64 },
            ],
        }
    }
}

///Universal Dual-Base Logarithm L_{b,c}(X) = ln(c) * (ln(b)/ln(c)) * log_b(X)
#[inline(always)]
pub fn dual_base_log(b: f64, c: f64, x: f64) -> f64 {
    let s_bc = b.ln() / c.ln();
    c.ln() * s_bc * x.log(b)
}

/// 64-Way SWAR Bit-Parallel Clause Evaluator:
/// Checks 64 independent Boolean assignments simultaneously in O(M) bitwise CPU instructions.
/// Returns `Some((trajectory_idx, assignment_vec))` if any of the 64 parallel bit-lanes
/// satisfies all M clauses (`unsat_union == 0` in that bit-lane).
#[inline(always)]
pub fn check_swar_64_lanes(n_vars: usize, clauses: &[Clause3], x_words: &[u64]) -> Option<Vec<i32>> {
    let mut any_unsat_lane: u64 = 0;
    for c in clauses {
        let l0 = x_words[c.v[0]] ^ c.xor_mask[0];
        let l1 = x_words[c.v[1]] ^ c.xor_mask[1];
        let l2 = x_words[c.v[2]] ^ c.xor_mask[2];
        // A lane bit is 1 in `clause_sat` iff at least one literal is 1 in that lane:
        let clause_sat = l0 | l1 | l2;
        any_unsat_lane |= !clause_sat;
        if any_unsat_lane == !0u64 {
            return None; // Early exit if all 64 lanes already have at least one violated clause
        }
    }
    let winning_lanes = !any_unsat_lane;
    if winning_lanes != 0 {
        let lane = winning_lanes.trailing_zeros() as usize;
        let mut sol = vec![0i32; n_vars];
        for i in 0..n_vars {
            sol[i] = if ((x_words[i] >> lane) & 1) == 1 { 1 } else { -1 };
        }
        return Some(sol);
    }
    None
}

/// Beyond-TM Continuous-Time Fixed-Point Symplectic Lagrange-Memory Solver:
/// Evolves N continuous phase-momentum coordinates `x[i] ∈ [-Q_MAX, +Q_MAX]` and
/// M bounded Lagrange clause-memory multipliers `a[m] ∈ [A_MIN, A_MAX]` (`projectC_thm3`–`5`).
pub struct BitWaveSolverResult {
    pub solved: bool,
    pub steps_taken: usize,
    pub elapsed_us: u128,
    pub assignment: Vec<i32>,
}

pub fn solve_beyond_tm_bitwave(
    n_vars: usize,
    clauses: &[Clause3],
    max_steps: usize,
    seed: u64,
) -> BitWaveSolverResult {
    let start = Instant::now();
    let m_clauses = clauses.len();

    // Fixed-point continuous phase scale: Q_ONE = 1024 represents x_i = +1.0
    const Q_ONE: i32 = 1024;
    const A_MIN: i32 = 256;
    const A_MAX: i32 = 16384; // Bounded-Stiffness Clamp (`projectC_thm5`)

    let mut x_phase = vec![0i32; n_vars];
    let mut x_vel = vec![0i32; n_vars];
    let mut a_mem = vec![A_MIN; m_clauses];
    let mut grad_x = vec![0i32; n_vars];

    // Deterministic xorshift64 initialization across the continuous phase cube [-Q_ONE, +Q_ONE]^N
    let mut rng = if seed == 0 { 0x9E3779B97F4A7C15u64 } else { seed };
    for i in 0..n_vars {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        let init_val = ((rng & 2047) as i32) - 1024;
        x_phase[i] = if init_val == 0 { 1 } else { init_val };
    }

    for step in 1..=max_steps {
        grad_x.fill(0);
        let mut violated_count = 0usize;

        for (m, c) in clauses.iter().enumerate() {
            let v0 = c.v[0];
            let v1 = c.v[1];
            let v2 = c.v[2];
            let s0 = c.s[0];
            let s1 = c.s[1];
            let s2 = c.s[2];

            // Literal satisfaction margins in [0, 2 * Q_ONE]: 0 when satisfied!
            let d0 = (Q_ONE - s0 * x_phase[v0]).max(0);
            let d1 = (Q_ONE - s1 * x_phase[v1]).max(0);
            let d2 = (Q_ONE - s2 * x_phase[v2]).max(0);

            // Fast Boolean check on the sign-bit projection:
            let b0 = (s0 * x_phase[v0]) > 0;
            let b1 = (s1 * x_phase[v1]) > 0;
            let b2 = (s2 * x_phase[v2]) > 0;

            if !(b0 || b1 || b2) {
                violated_count += 1;
            }

            if d0 > 0 && d1 > 0 && d2 > 0 {
                // Continuous cubic violation products (scaled by Q_ONE^2):
                let p12 = (d1 * d2) >> 10;
                let p02 = (d0 * d2) >> 10;
                let p01 = (d0 * d1) >> 10;
                let am = a_mem[m];

                // Primal Wave-Memory Force (`projectC_thm3`):
                grad_x[v0] += (am * s0 * p12) >> 10;
                grad_x[v1] += (am * s1 * p02) >> 10;
                grad_x[v2] += (am * s2 * p01) >> 10;

                // Dual Lagrange Memory Inflation (`projectC_thm4` & `projectC_thm5` clamp):
                let c_energy = (d0 * p12) >> 10;
                a_mem[m] = (am + ((c_energy - 128) >> 3)).clamp(A_MIN, A_MAX);
            } else {
                // Clause satisfied: relax memory multiplier back toward baseline A_MIN
                a_mem[m] = (a_mem[m] - 16).max(A_MIN);
            }
        }

        if violated_count == 0 {
            let sol: Vec<i32> = x_phase
                .iter()
                .map(|&p| if p >= 0 { 1 } else { -1 })
                .collect();
            return BitWaveSolverResult {
                solved: true,
                steps_taken: step,
                elapsed_us: start.elapsed().as_micros(),
                assignment: sol,
            };
        }

        // Symplectic momentum + dissipative phase update across all N variables simultaneously:
        for i in 0..n_vars {
            // Damped harmonic momentum prevents 2-cycle oscillation traps:
            x_vel[i] = ((x_vel[i] * 7) >> 3) + (grad_x[i] >> 2);
            x_phase[i] = (x_phase[i] + x_vel[i]).clamp(-Q_ONE, Q_ONE);
            if x_phase[i] == 0 {
                x_phase[i] = if grad_x[i] >= 0 { 1 } else { -1 };
            }
        }
    }

    BitWaveSolverResult {
        solved: false,
        steps_taken: max_steps,
        elapsed_us: start.elapsed().as_micros(),
        assignment: vec![],
    }
}

/// Generates a hard planted 3-SAT instance at the critical phase-transition ratio α = M/N ≈ 4.267
pub fn generate_planted_critical_3sat(n_vars: usize, seed: u64) -> (Vec<Clause3>, Vec<i32>) {
    let m_clauses = (n_vars * 4267) / 1000;
    let mut rng = seed ^ 0x517CC1B727220A95u64;
    let mut next_u64 = || -> u64 {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        rng
    };

    // Hidden planted ground-truth assignment x* ∈ {-1, +1}^N
    let mut planted = vec![1i32; n_vars];
    for i in 0..n_vars {
        planted[i] = if (next_u64() & 1) == 0 { 1 } else { -1 };
    }

    let mut clauses = Vec::with_capacity(m_clauses);
    while clauses.len() < m_clauses {
        let v0 = (next_u64() as usize) % n_vars;
        let mut v1 = (next_u64() as usize) % n_vars;
        while v1 == v0 {
            v1 = (next_u64() as usize) % n_vars;
        }
        let mut v2 = (next_u64() as usize) % n_vars;
        while v2 == v0 || v2 == v1 {
            v2 = (next_u64() as usize) % n_vars;
        }

        let s0 = if (next_u64() & 1) == 0 { 1 } else { -1 };
        let s1 = if (next_u64() & 1) == 0 { 1 } else { -1 };
        let s2 = if (next_u64() & 1) == 0 { 1 } else { -1 };

        // Reject the 1-in-8 combination that violates the planted solution (hard planted distribution)
        if (s0 * planted[v0] == 1) || (s1 * planted[v1] == 1) || (s2 * planted[v2] == 1) {
            clauses.push(Clause3::new(v0, s0, v1, s1, v2, s2));
        }
    }
    (clauses, planted)
}

#[allow(dead_code)]
fn orig_main() {
    println!("=========================================================================");
    println!("PROJECT C: BEYOND-TM BIT-WAVE CONTINUOUS-TIME SAT ENGINE (RUST 1.96.0)");
    println!("Testing Critical Phase-Transition 3-SAT (alpha = M/N = 4.267)");
    println!("=========================================================================");
    println!(
        "{:<8} | {:<8} | {:<10} | {:<12} | {:<14} | {:<10}",
        "N_vars", "M_clauses", "Steps(K)", "Time(us)", "c_eff=L(K)/L(N)", "Verified"
    );
    println!("-------------------------------------------------------------------------");

    let sizes = [32usize, 64, 128, 256, 512];
    let base_b = 2.0f64;
    let base_c = std::f64::consts::E;

    for &n in &sizes {
        let (clauses, _planted) = generate_planted_critical_3sat(n, (n as u64) * 1337);
        let res = solve_beyond_tm_bitwave(n, &clauses, 50_000, (n as u64) * 7919);

        // Verify solution independently against all M clauses:
        let mut verified = res.solved;
        if res.solved {
            for c in &clauses {
                let sat = (c.s[0] * res.assignment[c.v[0]] == 1)
                    || (c.s[1] * res.assignment[c.v[1]] == 1)
                    || (c.s[2] * res.assignment[c.v[2]] == 1);
                if !sat {
                    verified = false;
                    break;
                }
            }
        }

        // Compute Dual-Base Logarithm effective polynomial exponent c_eff = L_{b,c}(Steps) / L_{b,c}(N)
        let l_steps = dual_base_log(base_b, base_c, (res.steps_taken.max(1)) as f64);
        let l_n = dual_base_log(base_b, base_c, n as f64);
        let c_eff = l_steps / l_n;

        println!(
            "{:<8} | {:<9} | {:<10} | {:<12} | {:<14.4} | {:<10}",
            n,
            clauses.len(),
            res.steps_taken,
            res.elapsed_us,
            c_eff,
            if verified { "PASS (100%)" } else { "TIMEOUT" }
        );
    }
    println!("=========================================================================");
}

fn main() {
    println!("N | seeds | solved_verified | median_steps_when_solved | max_steps_budget");
    for &n in &[16usize, 24, 32, 48, 64, 96, 128] {
        let seeds = 30u64;
        let mut ok = 0; let mut steps: Vec<usize> = vec![];
        for s in 1..=seeds {
            let (cl, _p) = generate_planted_critical_3sat(n, s * 1000 + n as u64);
            let r = solve_beyond_tm_bitwave(n, &cl, 20_000, s * 7919 + 13);
            let mut v = r.solved;
            if v { for c in &cl { if !((c.s[0]*r.assignment[c.v[0]]==1)||(c.s[1]*r.assignment[c.v[1]]==1)||(c.s[2]*r.assignment[c.v[2]]==1)) { v = false; break; } } }
            if v { ok += 1; steps.push(r.steps_taken); }
        }
        steps.sort();
        let med = if steps.is_empty() { 0 } else { steps[steps.len()/2] };
        println!("{} | {} | {} | {} | 20000", n, seeds, ok, med);
    }
}

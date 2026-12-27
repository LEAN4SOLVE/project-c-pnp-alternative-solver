//! faldec v82 -- WHERE THE QUADRATIC BREAKS, AS A NUMBER.
//! The reported phenomenon: a solver tracks a clean quadratic for thousands of sizes and then
//! diverges hard, with nothing in the algorithm having changed.  S385 says that is not a
//! regime change in the algorithm; it is one inequality reversing.  A cost of 2^(n/k) sits
//! under n^C exactly while n/k <= C * log_2 n, i.e. while n / log_2 n <= C * k.
//! This computes the exact crossing point for a grid of (k, C) and shows the APPARENT exponent
//! log_2 T / log_2 n drifting upward through the "looks quadratic" band and out of it.
//! It also exhibits the quantifier separation concretely: a per-size family that always wins,
//! against every fixed member of that family, which never does.


fn main() {
    println!("=== faldec v82 -- WHERE THE QUADRATIC BREAKS ===\n");
    println!("Cost model T(n) = 2^(n/k).  Envelope n^C.  Crossing where n/log_2 n = C*k.\n");
    println!("{:>5} {:>4} {:>14} {:>16} {:>14}", "k", "C", "last n inside", "T there", "n^C there");
    for k in [50u64, 100, 200, 400, 800] {
        for c in [2u64, 3] {
            let mut last = 0u64;
            let mut tl = 0f64; let mut pl = 0f64;
            let mut n = 4u64;
            while n < 2_000_000 {
                let t = (n / k) as f64 * std::f64::consts::LN_2;          // ln T
                let p = (c as f64) * (n as f64).ln();                      // ln n^C
                if t <= p { last = n; tl = t; pl = p; } else { break; }
                n += 1;
            }
            println!("{:>5} {:>4} {:>14} {:>16.3e} {:>14.3e}",
                k, c, last, tl.exp(), pl.exp());
        }
    }

    println!("\n--- THE APPARENT EXPONENT, drifting (k = 400, true cost 2^(n/400)) ---");
    println!("{:>9} {:>18} {:>14}", "n", "T(n) = 2^(n/400)", "log T / log n");
    for n in [64u64, 256, 1024, 4096, 16384, 65536, 262144, 1048576] {
        let lt = (n as f64 / 400.0) * std::f64::consts::LN_2;
        let app = lt / (n as f64).ln();
        println!("{:>9} {:>18.4e} {:>14.3}", n, lt.exp(), app);
    }
    println!("\n  The apparent exponent is BELOW 2 for n up to about 16,000 -- the solver looks");
    println!("  quadratic and better.  It passes 2 and keeps climbing without bound.  Nothing");
    println!("  in the algorithm changed.  S385 `mild_exponential_under_polynomial` is the");
    println!("  inequality that held; `crossover_threshold_is_explicit` is its reversal.");

    println!("\n--- REFINING THE ALGORITHM MOVES THE WALL BUT DOES NOT REMOVE IT ---");
    println!("{:>8} {:>18} {:>14}", "k", "wall at n ~", "gain vs k=50");
    let mut base = 0f64;
    for k in [50u64, 100, 200, 400, 800, 1600, 3200] {
        // solve n / ln n = 2k / ln 2  by bisection
        let target = 2.0 * k as f64 / std::f64::consts::LN_2;
        let (mut lo, mut hi) = (16.0f64, 1e12f64);
        for _ in 0..200 { let mid = 0.5 * (lo + hi);
            if mid / mid.ln() < target { lo = mid; } else { hi = mid; } }
        if base == 0.0 { base = lo; }
        println!("{:>8} {:>18.4e} {:>13.1}x", k, lo, lo / base);
    }
    println!("\n  Each doubling of the refinement parameter k roughly doubles the reachable n.");
    println!("  So unbounded refinement reaches every FIXED n -- which is S385's sense 4,");
    println!("  one algorithm per size.  It never yields one algorithm for all n, which is");
    println!("  sense 2.  The wall moves; it does not vanish.");

    println!("\n--- THE QUANTIFIER SEPARATION, CONCRETE ---");
    println!("Family: algorithm a_j is exact for every n <= j and gives up beyond it.");
    println!("{:>9} {:>14} {:>22}", "n", "best a_j", "does a_1000 handle n?");
    for n in [10u64, 100, 1000, 10_000, 100_000] {
        println!("{:>9} {:>14} {:>22}", n, format!("a_{}", n), if n <= 1000 {"yes"} else {"NO"});
    }
    println!("\n  For every n there is a member that handles it: FOR-ALL EXISTS holds.");
    println!("  No single member handles every n: EXISTS FOR-ALL fails.");
    println!("  S385 `forAllOne_does_not_imply_oneForAll` is exactly this, proved.");
    println!("  Both reports -- 'they separate' and 'in practice they do not' -- are true");
    println!("  sentences about these two different quantifier orders.");
}

// bridge.rs - Fable 2026-12-08. Deeper bit-leverage + the doubling-ratio criterion of ProjectC §244
// measured on a real NP-complete solver. No external crates. Shared code path with kernel.rs.
//
// E1  MULTI-SEMANTIC WORD: one u64 carries, at the same time and with no reinterpretation cost,
//     (a) an assignment of 64 variables, (b) the difference sequence d = w ^ (w>>1) whose bit i says
//     x_i != x_{i+1}, and (c) the violation set !(d | (d>>1)) whose bit i says the consecutive NAE
//     triple at i is violated. So the violated-triple COUNT is a popcount of a 3-operation
//     expression, not a 3n-step loop. Cross-checked against the naive loop on every n.
// E2  EXPONENT FIT for a linear-time method, with the constant base c = 2 named (log_c = log2).
// E3  DOUBLING RATIO T(2n)/T(n) for a real DPLL on random NAE-3SAT at the threshold.
// E4  CONSTANT-FACTOR INVARIANCE: the measured ratio is recomputed after dividing every time by the
//     word width, to show the ratio - hence the exponent - is untouched by bit-leverage.

#[inline(always)]
fn nae_violations(w: u64, n: u32) -> u32 {
    // bit i of d : x_i != x_{i+1}.  triples i = 0 .. n-3
    let d = w ^ (w >> 1);
    let v = !(d | (d >> 1));
    if n < 3 { return 0; }
    let mask: u64 = if n - 2 >= 64 { u64::MAX } else { (1u64 << (n - 2)) - 1 };
    (v & mask).count_ones()
}

fn nae_violations_naive(w: u64, n: u32) -> u32 {
    let b = |i: u32| (w >> i) & 1;
    let mut c = 0;
    for i in 0..n.saturating_sub(2) {
        if b(i) == b(i + 1) && b(i + 1) == b(i + 2) { c += 1; }
    }
    c
}

// ---- E2: exact linear-time count of NAE-consecutive solutions, 4-state transfer matrix ----
fn count_transfer(n: usize) -> u128 {
    if n < 2 { return 1u128 << n; }
    let mut s = [1u128; 4]; // (prev,cur) in {00,01,10,11}
    for _ in 2..n {
        let mut t = [0u128; 4];
        for prev in 0..2usize { for cur in 0..2usize {
            let c = s[prev * 2 + cur];
            if c == 0 { continue; }
            for new in 0..2usize {
                if new == cur && cur == prev { continue; }
                t[cur * 2 + new] += c;
            }
        }}
        s = t;
    }
    s.iter().sum()
}

// ---- E3: random NAE-3SAT and a DPLL with NAE propagation ----
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13; x ^= x >> 7; x ^= x << 17;
        self.0 = x; x
    }
    fn below(&mut self, k: u64) -> u64 { self.next() % k }
}

#[derive(Clone, Copy)]
struct Cl { v: [u32; 3], s: [bool; 3] } // literal j is  x_{v[j]} XOR s[j]

fn gen_instance(n: u32, m: u32, rng: &mut Rng) -> Vec<Cl> {
    let mut out = Vec::with_capacity(m as usize);
    while out.len() < m as usize {
        let a = rng.below(n as u64) as u32;
        let b = rng.below(n as u64) as u32;
        let c = rng.below(n as u64) as u32;
        if a == b || b == c || a == c { continue; }
        out.push(Cl {
            v: [a, b, c],
            s: [rng.next() & 1 == 1, rng.next() & 1 == 1, rng.next() & 1 == 1],
        });
    }
    out
}

// returns (sat, decisions)
fn dpll(cls: &[Cl], n: u32) -> (bool, u64) {
    let mut asg: Vec<i8> = vec![-1; n as usize];
    let mut decisions: u64 = 0;
    fn lit(cl: &Cl, j: usize, asg: &[i8]) -> i8 {
        let a = asg[cl.v[j] as usize];
        if a < 0 { -1 } else { (a as u8 ^ cl.s[j] as u8) as i8 }
    }
    // propagate: returns false on conflict
    fn prop(cls: &[Cl], asg: &mut Vec<i8>) -> bool {
        loop {
            let mut changed = false;
            for cl in cls {
                let l = [lit(cl, 0, asg), lit(cl, 1, asg), lit(cl, 2, asg)];
                let known: Vec<i8> = l.iter().cloned().filter(|&x| x >= 0).collect();
                if known.len() == 3 {
                    if known[0] == known[1] && known[1] == known[2] { return false; }
                } else if known.len() == 2 {
                    if known[0] == known[1] {
                        // third literal must differ from known[0]
                        let j = (0..3).find(|&j| l[j] < 0).unwrap();
                        let want_lit = 1 - known[0];
                        let want = (want_lit as u8 ^ cl.s[j] as u8) as i8;
                        let slot = cl.v[j] as usize;
                        if asg[slot] < 0 { asg[slot] = want; changed = true; }
                        else if asg[slot] != want { return false; }
                    }
                }
            }
            if !changed { return true; }
        }
    }
    fn go(cls: &[Cl], asg: &mut Vec<i8>, dec: &mut u64) -> bool {
        if !prop(cls, asg) { return false; }
        let free = asg.iter().position(|&a| a < 0);
        match free {
            None => true,
            Some(i) => {
                *dec += 1;
                for val in [0i8, 1i8] {
                    let save = asg.clone();
                    asg[i] = val;
                    if go(cls, asg, dec) { return true; }
                    *asg = save;
                }
                false
            }
        }
    }
    let sat = go(cls, &mut asg, &mut decisions);
    (sat, decisions)
}

fn main() {
    println!("=== E1  multi-semantic word: assignment | difference | violation set ===");
    let mut bad = 0u64;
    let mut rng = Rng(0x243F_6A88_85A3_08D3);
    for n in 3u32..=40 {
        for _ in 0..4000 {
            let w = rng.next();
            if nae_violations(w, n) != nae_violations_naive(w, n) { bad += 1; }
        }
    }
    println!("cross-check over 38 lengths x 4000 random words: mismatches = {}", bad);
    // throughput of the 3-op form
    let t0 = std::time::Instant::now();
    let mut acc = 0u64;
    let iters = 50_000_000u64;
    for i in 0..iters { acc = acc.wrapping_add(nae_violations(i.wrapping_mul(0x9E37_79B9_7F4A_7C15), 64) as u64); }
    let el = t0.elapsed().as_secs_f64();
    println!("3-op violation-count form: {} words in {:.3}s = {:.3e} words/s = {:.3e} var-constraints/s (acc {})",
        iters, el, iters as f64 / el, iters as f64 * 62.0 / el, acc);

    println!();
    println!("=== E2  exponent fit for a linear method, constant base c = 2 (log_c = log2) ===");
    let mut prev: Option<(f64, f64)> = None;
    for &n in &[200_000usize, 400_000, 800_000, 1_600_000, 3_200_000] {
        let t0 = std::time::Instant::now();
        let r = count_transfer(n);
        let el = t0.elapsed().as_secs_f64();
        let lo = (r as f64).log2();
        if let Some((pn, pt)) = prev {
            let k = el / pt;
            // ProjectC §244: c = log_c K + 1 with constant base c = 2
            let c_est = k.log2() + 1.0;
            println!("n={:9}  t={:.4}s  log_c(count)={:9.1}  K=T(2N)/T(N)={:6.3}  c = log_c K + 1 = {:.3}",
                n, el, lo, k, c_est);
            let _ = pn;
        } else {
            println!("n={:9}  t={:.4}s  log_c(count)={:9.1}  (base measurement)", n, el, lo);
        }
        prev = Some((n as f64, el));
    }

    println!();
    println!("=== E3  doubling ratio for a real DPLL on random NAE-3SAT at r = 2.1 ===");
    let mut res: Vec<(u32, f64, u64, bool)> = Vec::new();
    for &n in &[12u32, 16, 20, 24, 28, 32, 36, 40] {
        let m = ((n as f64) * 2.1).round() as u32;
        let mut rng = Rng(0xDEAD_BEEF_0000_0001 ^ (n as u64));
        let mut tot = 0.0f64; let mut dec = 0u64; let mut sats = 0;
        let reps = 20;
        for _ in 0..reps {
            let cls = gen_instance(n, m, &mut rng);
            let t0 = std::time::Instant::now();
            let (s, d) = dpll(&cls, n);
            tot += t0.elapsed().as_secs_f64();
            dec += d; if s { sats += 1; }
        }
        println!("n={:3} m={:3}  mean t={:.6}s  mean decisions={:8.1}  sat {}/{}",
            n, m, tot / reps as f64, dec as f64 / reps as f64, sats, reps);
        res.push((n, tot / reps as f64, dec / reps, sats == reps));
    }
    println!("-- relative spans across doublings --");
    for (a, b) in [(0usize, 2usize), (1, 3), (2, 4), (3, 5), (4, 6), (5, 7)] {
        if b < res.len() {
            let k = res[b].1 / res[a].1;
            let kd = res[b].2 as f64 / res[a].2.max(1) as f64;
            println!("n {:3} -> {:3} (NOT a doubling, +{:2}):  K_time={:9.3}  K_decisions={:9.3}",
                res[a].0, res[b].0, res[b].0 - res[a].0, k, kd);
        }
    }
    // true doublings
    println!("-- true doublings n -> 2n --");
    for &(n1, n2) in &[(12u32, 24u32), (16, 32), (20, 40)] {
        let f = |nn: u32| res.iter().find(|r| r.0 == nn).map(|r| (r.1, r.2));
        if let (Some((t1, d1)), Some((t2, d2))) = (f(n1), f(n2)) {
            println!("T({:2})/T({:2}): K_time={:10.3}  K_decisions={:10.3}   [c = log_c K + 1 = {:.3} on time]",
                n2, n1, t2 / t1, d2 as f64 / d1.max(1) as f64, (t2 / t1).log2() + 1.0);
        }
    }

    println!();
    println!("=== E4  constant-factor invariance of the ratio (what bit-leverage CANNOT change) ===");
    for &w in &[1.0f64, 64.0, 4096.0] {
        let f = |nn: u32| res.iter().find(|r| r.0 == nn).map(|r| r.1).unwrap_or(1.0);
        let k = (f(24) / w) / (f(12) / w);
        println!("word width w = {:6}:  T(24)/T(12) = {:10.3}   c = log_c K + 1 = {:.3}", w, k, k.log2() + 1.0);
    }
    println!("the ratio is identical at every w: a constant-factor speedup cannot move the exponent.");
}

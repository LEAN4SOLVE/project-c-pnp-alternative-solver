// bridge2.rs - Fable 2026-12-13.  Three experiments, no external crates.
// E3: exhaustive replication of the doily dispute (ASI Group W R55.1 vs Codex R56): all 1,401,400
//     partitions of the 15 duads of K6 into 5 triples, solutions remaining, linearity, Berge girth.
// E2: the ASI's critical-reachability repair "lower bound" tested against exact nearest repair.
// E1: cumulative log_c ratios (c = 2 named) along true doubling chains, after Codex's R56 correction.
use std::hint::black_box;
use std::time::Instant;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 { let mut x = self.0; x ^= x << 13; x ^= x >> 7; x ^= x << 17; self.0 = x; x }
    fn below(&mut self, k: u64) -> u64 { self.next() % k }
}

// ------------------------------- E3 ---------------------------------------------------------
fn duads() -> (Vec<(usize, usize)>, [[usize; 6]; 6]) {
    let mut v = Vec::new(); let mut idx = [[99usize; 6]; 6];
    for i in 0..6 { for j in (i + 1)..6 { idx[i][j] = v.len(); idx[j][i] = v.len(); v.push((i, j)); } }
    (v, idx)
}
fn synthemes(idx: &[[usize; 6]; 6]) -> Vec<u16> {
    let mut out = Vec::new();
    for k in 1..6 {
        let rest: Vec<usize> = (1..6).filter(|&x| x != k).collect(); // 4 elements
        let (a, b, c, d) = (rest[0], rest[1], rest[2], rest[3]);
        for &(p, q, r, s) in &[(a, b, c, d), (a, c, b, d), (a, d, b, c)] {
            out.push((1u16 << idx[0][k]) | (1u16 << idx[p][q]) | (1u16 << idx[r][s]));
        }
    }
    out
}
#[inline(always)] fn nae(c: u16, t: u16) -> bool { let x = c & t; x != 0 && x != t }
fn berge_triangle_free(cl: &[u16]) -> bool {
    let n = cl.len();
    for i in 0..n { for j in (i + 1)..n { if (cl[i] & cl[j]).count_ones() >= 2 { return false; } } }
    for i in 0..n { for j in (i + 1)..n { let p = cl[i] & cl[j]; if p == 0 { continue; }
        for k in (j + 1)..n { let q = cl[j] & cl[k]; let r = cl[i] & cl[k];
            if q != 0 && r != 0 && p != q && q != r && p != r { return false; } } } }
    true
}
fn e3() {
    println!("=== E3  doily: 15 duads of K6, 15 synthemes, all partitions into 5 triples ===");
    let (dv, idx) = duads();
    let syn = synthemes(&idx);
    assert_eq!(syn.len(), 15);
    println!("synthemes (as 15-bit masks over duads 12,13,..,56): {:?}", syn);
    println!("doily linear + Berge-triangle-free (girth >= 4): {}", berge_triangle_free(&syn));
    let sols: Vec<u16> = (0u32..32768).map(|c| c as u16).filter(|&c| syn.iter().all(|&t| nae(c, t))).collect();
    println!("doily NAE solutions: {}", sols.len());
    // star colouring at vertex 0: duads containing 0 coloured 1
    let star: u16 = (0..15).filter(|&d| dv[d].0 == 0).fold(0u16, |m, d| m | (1 << d));
    println!("star colouring at vertex 1 = {} satisfies doily: {}", star, syn.iter().all(|&t| nae(star, t)));
    let pair_meets = |a: usize, b: usize| { let (x, y) = dv[a]; let (u, v) = dv[b]; x == u || x == v || y == u || y == v };
    let t0 = Instant::now();
    let (mut count, mut minc, mut maxc, mut zero, mut lin, mut lin_g4) = (0u64, u32::MAX, 0u32, 0u64, 0u64, 0u64);
    let mut best: (Vec<u16>, u16) = (Vec::new(), 0);
    let mut stack: Vec<u16> = Vec::with_capacity(5);
    fn rec(used: u16, stack: &mut Vec<u16>, f: &mut dyn FnMut(&[u16])) {
        if used == 0x7fff { f(stack); return; }
        let a = (!used).trailing_zeros() as usize;
        for b in (a + 1)..15 { if used >> b & 1 == 1 { continue; }
            for c in (b + 1)..15 { if used >> c & 1 == 1 { continue; }
                let t = (1u16 << a) | (1u16 << b) | (1u16 << c);
                stack.push(t); rec(used | t, stack, f); stack.pop(); } }
    }
    let mut visit = |p: &[u16]| {
        count += 1;
        let mut k = 0u32; let mut first = 0u16;
        for &s in &sols { if p.iter().all(|&t| nae(s, t)) { if k == 0 { first = s; } k += 1; } }
        if k < minc { minc = k; best = (p.to_vec(), first); }
        if k > maxc { maxc = k; }
        if k == 0 { zero += 1; }
        let linear = p.iter().all(|&t| { let ds: Vec<usize> = (0..15).filter(|&d| t >> d & 1 == 1).collect();
            pair_meets(ds[0], ds[1]) && pair_meets(ds[0], ds[2]) && pair_meets(ds[1], ds[2]) });
        if linear { lin += 1; let mut all = syn.clone(); all.extend_from_slice(p); if berge_triangle_free(&all) { lin_g4 += 1; } }
    };
    rec(0, &mut stack, &mut visit);
    println!("partitions enumerated: {}   ({:.2}s)", count, t0.elapsed().as_secs_f64());
    println!("solutions remaining: min {}  max {}   partitions with ZERO solutions (UNSAT): {}", minc, maxc, zero);
    println!("linearity-preserving partitions: {}   of those, Berge girth >= 4: {}", lin, lin_g4);
    println!("a minimising partition (triple masks): {:?}   one surviving colouring: {}", best.0, best.1);
}

// ------------------------------- E2 ---------------------------------------------------------
fn e2() {
    println!("\n=== E2  ASI Group W critical-reachability 'lower bound' vs exact nearest repair ===");
    let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
    let (mut samples, mut viol_lb, mut tight, mut maxgap) = (0u64, 0u64, 0u64, 0i64);
    let t0 = Instant::now();
    for n in 16u32..=20 {
        let m = 2 * n as usize;
        let mut inst_done = 0;
        while inst_done < 12 {
            let mut cl: Vec<[u32; 3]> = Vec::new();
            while cl.len() < m { let a = rng.below(n as u64) as u32; let b = rng.below(n as u64) as u32; let c = rng.below(n as u64) as u32;
                if a != b && b != c && a != c { cl.push([a, b, c]); } }
            let masks: Vec<u32> = cl.iter().map(|t| (1 << t[0]) | (1 << t[1]) | (1 << t[2])).collect();
            let ok = |a: u32| masks.iter().all(|&t| { let x = a & t; x != 0 && x != t });
            let sols: Vec<u32> = (0u32..(1u32 << n)).filter(|&a| ok(a)).collect();
            if sols.is_empty() { continue; }
            inst_done += 1;
            let mut got = 0; let mut tries = 0;
            while got < 20 && tries < 200000 {
                tries += 1;
                let a = (rng.next() as u32) & ((1u32 << n) - 1);
                let bad: Vec<usize> = (0..m).filter(|&i| { let x = a & masks[i]; x == 0 || x == masks[i] }).collect();
                if bad.len() != 1 { continue; }
                got += 1; samples += 1;
                let true_d = sols.iter().map(|&s| (a ^ s).count_ones()).min().unwrap() as i64;
                let bit = |v: u32| (a >> v) & 1;
                let mut lb = i64::MAX;
                for &u in &cl[bad[0]] {
                    let mut inr = vec![false; n as usize]; inr[u as usize] = true;
                    let mut q = vec![u];
                    while let Some(w) = q.pop() {
                        for t in &cl { if !t.contains(&w) { continue; }
                            let o: Vec<u32> = t.iter().cloned().filter(|&v| v != w).collect();
                            if bit(o[0]) == bit(o[1]) && bit(o[0]) != bit(w) {   // w is the unique minority
                                for &v in &o { if !inr[v as usize] { inr[v as usize] = true; q.push(v); } } } }
                    }
                    lb = lb.min(inr.iter().filter(|&&b| b).count() as i64);
                }
                if lb > true_d { viol_lb += 1; maxgap = maxgap.max(lb - true_d); }
                if lb == true_d { tight += 1; }
            }
        }
    }
    println!("one-error samples: {}   claimed lower bound EXCEEDS the true distance: {} ({:.1}%)   exact: {}   max excess: {}   ({:.1}s)",
        samples, viol_lb, 100.0 * viol_lb as f64 / samples as f64, tight, maxgap, t0.elapsed().as_secs_f64());
}

// ------------------------------- E1 ---------------------------------------------------------
#[derive(Clone, Copy)] struct Cl { v: [u32; 3], s: [bool; 3] }
fn gen(n: u32, m: u32, r: &mut Rng) -> Vec<Cl> { let mut o = Vec::new();
    while o.len() < m as usize { let a = r.below(n as u64) as u32; let b = r.below(n as u64) as u32; let c = r.below(n as u64) as u32;
        if a == b || b == c || a == c { continue; } o.push(Cl { v: [a, b, c], s: [r.next() & 1 == 1, r.next() & 1 == 1, r.next() & 1 == 1] }); } o }
fn lit(cl: &Cl, j: usize, a: &[i8]) -> i8 { let x = a[cl.v[j] as usize]; if x < 0 { -1 } else { (x as u8 ^ cl.s[j] as u8) as i8 } }
fn prop(cls: &[Cl], a: &mut Vec<i8>) -> bool { loop { let mut ch = false;
    for cl in cls { let l = [lit(cl, 0, a), lit(cl, 1, a), lit(cl, 2, a)];
        let k: Vec<i8> = l.iter().cloned().filter(|&x| x >= 0).collect();
        if k.len() == 3 { if k[0] == k[1] && k[1] == k[2] { return false; } }
        else if k.len() == 2 && k[0] == k[1] { let j = (0..3).find(|&j| l[j] < 0).unwrap();
            let want = ((1 - k[0]) as u8 ^ cl.s[j] as u8) as i8; let s = cl.v[j] as usize;
            if a[s] < 0 { a[s] = want; ch = true; } else if a[s] != want { return false; } } }
    if !ch { return true; } } }
fn go(cls: &[Cl], a: &mut Vec<i8>, d: &mut u64) -> bool { if !prop(cls, a) { return false; }
    match a.iter().position(|&x| x < 0) { None => true, Some(i) => { *d += 1;
        for v in [0i8, 1i8] { let sv = a.clone(); a[i] = v; if go(cls, a, d) { return true; } *a = sv; } false } } }
fn ctr(n: usize) -> u128 { if n < 2 { return 1u128 << n; } let mut s = [1u128; 4];
    for _ in 2..n { let mut t = [0u128; 4];
        for p in 0..2usize { for c in 0..2usize { let v = s[p * 2 + c]; if v == 0 { continue; }
            for q in 0..2usize { if q == c && c == p { continue; } t[c * 2 + q] = t[c * 2 + q].wrapping_add(v); } } }
        s = t; } s.iter().fold(0u128, |a, &b| a.wrapping_add(b)) }
fn chain_report(name: &str, xs: &[f64], ts: &[f64]) {
    println!("-- {} --", name);
    let mut cum = 0.0f64;
    for i in 0..xs.len() {
        if i == 0 { println!("   n={:>10}  T={:.6e}", xs[i], ts[i]); continue; }
        let step = (ts[i] / ts[i - 1]).log2(); cum += step;
        println!("   n={:>10}  T={:.6e}  log_c K = {:6.3}  cumulative = {:7.3}  cumulative/m = {:6.3}", xs[i], ts[i], step, cum, cum / i as f64);
    }
}
fn e1() {
    println!("\n=== E1  cumulative log_c ratios along TRUE doubling chains (constant base c = 2) ===");
    let ns = [6u32, 12, 24, 48, 96]; let reps = [400usize, 400, 200, 60, 12];
    let (mut xs, mut ts, mut ds) = (Vec::new(), Vec::new(), Vec::new());
    for (k, &n) in ns.iter().enumerate() {
        let m = ((n as f64) * 2.1).round() as u32; let mut r = Rng(0xABCD_0123_4567_89EF ^ n as u64);
        let (mut tot, mut dec) = (0.0f64, 0u64);
        for _ in 0..reps[k] { let cls = gen(n, m, &mut r); let mut a = vec![-1i8; n as usize]; let mut d = 0u64;
            let t0 = Instant::now(); let _ = black_box(go(&cls, &mut a, &mut d)); tot += t0.elapsed().as_secs_f64(); dec += d; }
        xs.push(n as f64); ts.push(tot / reps[k] as f64); ds.push((dec as f64 / reps[k] as f64).max(1.0));
    }
    chain_report("DPLL, random NAE-3SAT r = 2.1, time", &xs, &ts);
    chain_report("DPLL, decisions", &xs, &ds);
    let bn: Vec<usize> = (18..=25).map(|e| 1usize << e).collect(); let mut bt = Vec::new();
    for &n in &bn { let mut best = f64::MAX; for _ in 0..3 { let t0 = Instant::now(); black_box(ctr(black_box(n))); best = best.min(t0.elapsed().as_secs_f64()); } bt.push(best); }
    chain_report("linear control (black_box, best of 3)", &bn.iter().map(|&x| x as f64).collect::<Vec<_>>(), &bt);
    println!("-- staircase T(N) = 2^(2^(log_c log_c N)) on N = 2^m: log_c T(2^m) = 2^(floor log_c m) --");
    let mut cum = 0i64; let mut maxstep = 0i64;
    for m in 1u32..=40 { let lt = |m: u32| 1i64 << (31 - m.leading_zeros()); if m > 1 { let st = lt(m) - lt(m - 1); cum += st; maxstep = maxstep.max(st);
        if st > 0 { println!("   m={:2}: single-step log_c K = {:3}   cumulative = {:3}   (m = {})", m, st, cum, m); } } }
    println!("   max single step {}  vs cumulative at m=40: {} <= 40: linear, despite unbounded steps", maxstep, cum);
}

fn main() { e3(); e2(); e1(); }

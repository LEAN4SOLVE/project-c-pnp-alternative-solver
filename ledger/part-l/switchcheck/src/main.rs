// Independent re-check of GPT's K4 "switch" gadget (ledger/group-f/REVIEW.md) and of the
// radius-R ball-search tree.  Written by Sonnet from the prose only, not from GPT's code.
// NOTE: the first inner loop computing `e8` (marked placeholder) is dead code kept as tested;
// the second loop is the real energy computation.  In the last section the R=t entry for t=0 is skipped (prints 0).
type Lit = (usize, bool); // (var, positive?)
type Clause = Vec<Lit>;

fn gadget(t: usize) -> (usize, Vec<Clause>) {
    // vars: a0 b1 c2 d3 e4 f5 h6 z7 guards 8..
    let (a, b, c, d, e, f, h, z) = (0, 1, 2, 3, 4, 5, 6, 7);
    let n = 8 + t;
    let mut cl: Vec<Clause> = vec![];
    // parity block x^y^w = p : forbid every assignment of wrong parity
    let mut block = |vs: [usize; 3], p: u8, skip_000: bool, cl: &mut Vec<Clause>| {
        for m in 0..8u8 {
            let par = (m.count_ones() as u8) & 1;
            if par == p { continue; }
            if skip_000 && m == 0 { continue; }
            // forbid assignment m: clause says at least one var differs
            let c: Clause = (0..3).map(|i| (vs[i], (m >> i) & 1 == 0)).collect();
            cl.push(c);
        }
    };
    block([a, b, c], 1, true, &mut cl); // odd at vertex 0, clause a|b|c removed
    block([a, d, e], 0, false, &mut cl);
    block([b, d, f], 0, false, &mut cl);
    block([c, e, f], 0, false, &mut cl);
    cl.push(vec![(z, true), (a, true), (h, true)]);
    cl.push(vec![(h, false), (b, true), (c, true)]);
    for i in 0..t {
        let w = 8 + i;
        cl.push(vec![(z, false), (w, true), (d, true)]);
        cl.push(vec![(z, false), (w, true), (d, false)]);
    }
    (n, cl)
}
fn sat(c: &Clause, x: u32) -> bool { c.iter().any(|&(v, p)| ((x >> v) & 1 == 1) == p) }

// witness moment of a variable set (bitmask over n vars)
fn moment(s: u32) -> i32 {
    let mut sign = 1;
    let mut mask: u32 = 0;
    for v in 0..32 {
        if (s >> v) & 1 == 0 { continue; }
        match v {
            0..=5 => mask ^= 1 << v,
            6 => { sign = -sign; mask ^= 1; }
            _ => sign = -sign, // z and guards: constant false = spin -1
        }
    }
    let y = match mask { 0 | 7 => 1, 25 | 42 | 52 => -1, _ => 0 };
    sign * y
}
fn subsets_le3(n: usize) -> Vec<u32> {
    let mut v = vec![];
    for i in 0..n { v.push(1u32 << i); }
    for i in 0..n { for j in i+1..n { v.push((1 << i) | (1 << j)); } }
    for i in 0..n { for j in i+1..n { for k in j+1..n { v.push((1 << i) | (1 << j) | (1 << k)); } } }
    v
}
fn main() {
    let args: Vec<String> = std::env::args().collect();
    let tmax: usize = args.get(1).and_then(|s| s.parse().ok()).unwrap_or(8);
    println!("== K4 switch gadget, independent check ==");
    for t in 0..=tmax {
        let (n, cl) = gadget(t);
        assert_eq!(cl.len(), 17 + 2 * t);
        // brute force models
        let mut nmod = 0u64; let mut best = usize::MAX; let mut viol0 = 0;
        for x in 0..(1u32 << n) {
            if cl.iter().all(|c| sat(c, x)) { nmod += 1; best = best.min(x.count_ones() as usize); }
        }
        for c in &cl { if !sat(c, 0) { viol0 += 1; } }
        // witness: clause energies (8E exact integer)
        let mut e8_total = 0i64;
        for c in &cl {
            let mut e8 = 0i64;
            for sub in 0..(1u32 << c.len()) {
                let mut s = 0u32; let mut sg = 1i64;
                for i in 0..c.len() { if (sub >> i) & 1 == 1 {
                    s |= 1 << c[i].0; sg *= if c[i].1 { -1 } else { 1 } * -1 * -1; // placeholder fixed below
                } }
                let _ = (s, sg);
            }
            // direct: Pr[all literals false] = 1/8 sum_T (-1)^{|T|} prod_{i in T} sigma_i Y(T), sigma=+1 pos literal
            for sub in 0..(1u32 << c.len()) {
                let mut s = 0u32; let mut sg = 1i64;
                for i in 0..c.len() { if (sub >> i) & 1 == 1 {
                    s |= 1 << c[i].0; sg *= -1; if !c[i].1 { sg *= -1; }
                } }
                e8 += sg * moment(s) as i64;
            }
            assert!(e8 >= 0);
            e8_total += e8;
        }
        // product triangles over all signed pairs of sets of size<=3 on n vars
        let sets = subsets_le3(n);
        let mut checked = 0u64;
        for &p in &sets { for &q in &sets {
            let r = p ^ q; if r.count_ones() > 3 { continue; }
            let (yp, yq, yr) = (moment(p), moment(q), moment(r)); // moment(0)=1
            for e1 in [-1, 1] { for e2 in [-1, 1] {
                assert!(e1 * yp + e2 * yq - e1 * e2 * yr <= 1, "triangle fails t={t}");
                checked += 1;
            } }
        } }
        // pair law: explicit distribution on 64 base edge assignments, h=!a, z=false, guards false
        let mut pair_ok = true;
        for &s in sets.iter().filter(|s| s.count_ones() <= 2) {
            let mut tot = 0i64;
            for st in 0..64u32 {
                let mut val = [false; 32];
                for i in 0..6 { val[i] = (st >> i) & 1 == 1; }
                val[6] = !val[0];
                let mut sp = 1i64;
                for v in 0..n { if (s >> v) & 1 == 1 { sp *= if val[v] { 1 } else { -1 }; } }
                tot += sp;
            }
            if tot != 64 * moment(s) as i64 { pair_ok = false; }
        }
        // independent product energy and LP cost
        let mut prod = 0f64;
        for c in &cl {
            let mut pr = 1f64;
            for &(v, pos) in c {
                let pt = (1.0 + moment(1 << v) as f64) / 2.0; // P[var true]
                pr *= if pos { 1.0 - pt } else { pt };
            }
            prod += pr;
        }
        let cost: f64 = (0..n).map(|v| (1.0 + moment(1 << v) as f64) / 2.0).sum();
        println!("t={t:2} n={n:2} clauses={:3} models={nmod:5} nearest-model-weight={best:2} (t+1={}) violated@allfalse={viol0} 8*sumE={e8_total} triangles={checked} pairlaw={pair_ok} productE={prod:.4} witnessCost={cost:.3}",
            cl.len(), t + 1);
        assert_eq!(best, t + 1); assert_eq!(e8_total, 0); assert!(pair_ok); assert_eq!(viol0, 1);
    }
    // ---- radius tree ----
    println!("== radius-R ball search tree (independent implementation) ==");
    // state: flipped set `on`, frozen set `off` (relative to centre 0 => assignment = on)
    fn leaves(cl: &[Clause], d: usize, on: u32, off: u32, out: &mut Vec<(u32, bool)>) {
        let bad = cl.iter().find(|c| !sat(c, on));
        if d == 0 { out.push((on, bad.is_none())); return; }
        match bad {
            None => out.push((on, true)),
            Some(c) => {
                let mut off = off;
                for &(v, pos) in c.iter() {
                    // literal currently false; it can become true only by flipping a free variable
                    let bit = 1u32 << v;
                    if (on | off) & bit != 0 { continue; }
                    let _ = pos;
                    leaves(cl, d - 1, on | bit, off, out);
                    off |= bit;
                }
            }
        }
    }
    let mut cases = 0u64; let mut maxratio = 0f64;
    let mut seed = 0x9E3779B97F4A7C15u64;
    let mut rnd = || { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; seed };
    for _ in 0..30000 {
        let n = 5 + (rnd() % 8) as usize;
        let m = 3 + (rnd() % (5 * n as u64 / 1 + 1)) as usize;
        let cl: Vec<Clause> = (0..m).map(|_| {
            let mut vs = vec![];
            while vs.len() < 3 { let v = (rnd() % n as u64) as usize; if !vs.contains(&v) { vs.push(v); } }
            vs.into_iter().map(|v| (v, rnd() & 1 == 1)).collect()
        }).collect();
        let centre = (rnd() as u32) & ((1 << n) - 1);
        // transform clauses to flip coordinates: literal on v positive iff (centre bit v == 0 ? pos : !pos)
        let cl2: Vec<Clause> = cl.iter().map(|c| c.iter().map(|&(v, p)| (v, if (centre >> v) & 1 == 1 { !p } else { p })).collect()).collect();
        // brute-force dist from centre to nearest model
        let mut dist = usize::MAX;
        for x in 0..(1u32 << n) { if cl.iter().all(|c| sat(c, x)) { dist = dist.min((x ^ centre).count_ones() as usize); } }
        for r in 0..=4usize {
            let mut out = vec![]; leaves(&cl2, r + 1, 0, 0, &mut out);
            assert!(out.len() <= 3usize.pow(r as u32 + 1));
            maxratio = maxratio.max(out.len() as f64 / 3f64.powi(r as i32 + 1));
            for b in 0..=r {
                let tree = out.iter().any(|&(x, ok)| ok && x.count_ones() as usize <= b);
                let tree_any = out.iter().any(|&(x, _)| x.count_ones() as usize <= b && cl2.iter().all(|c| sat(c, x)));
                assert_eq!(tree, tree_any);
                assert_eq!(tree, dist <= b, "mismatch n={n} r={r} b={b} dist={dist}");
                cases += 1;
            }
        }
    }
    println!("{cases} (formula,centre,R,b) comparisons: tree decision == brute-force distance; max leaves/3^(R+1) = {maxratio:.3}");
    println!("== tree size on the gadget at centre all-false, R=t+1 ==");
    for t in 0..=10usize {
        let (n, cl) = gadget(t); let _ = n;
        let mut out = vec![]; leaves(&cl, t + 2, 0, 0, &mut out);
        let found = out.iter().any(|&(x, ok)| ok && x.count_ones() as usize <= t + 1);
        let mut out2 = vec![]; if t > 0 { leaves(&cl, t + 1, 0, 0, &mut out2); }
        let found2 = t > 0 && out2.iter().any(|&(x, ok)| ok && x.count_ones() as usize <= t);
        println!("t={t:2} R=t+1 leaves={:6} found={found}   R=t leaves={:6} found={found2}", out.len(), out2.len());
    }
}

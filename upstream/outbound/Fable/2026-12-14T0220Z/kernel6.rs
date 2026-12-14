// Fable kernel6 : REFINEMENT-LATTICE CLIMB (companion measurement to Lean section 276).
// Statistics are functions of the INSTANCE ONLY (never of the solution set), ordered by refinement:
//   L1 sorted pair co-occurrence profile        (coarsest)
//   L2 L1 + sorted variable-degree profile
//   L3 1-WL stable colour histogram on the variable/clause incidence bipartite graph
//   L4 L3 + sorted pair-of-colours histogram    (a 2-WL shadow, finest tested)
// For each level we count how many distinct signatures carry BOTH a satisfiable and an
// unsatisfiable instance.  By section 245 every collision kills every rule downstream of that level.
use std::collections::HashMap;

const N: usize = 9;
const M: usize = 12;
const SAMPLES: u32 = 400_000;

#[inline(always)]
fn mix(mut x: u64) -> u64 {
    x ^= x >> 33; x = x.wrapping_mul(0xff51afd7ed558ccd);
    x ^= x >> 33; x = x.wrapping_mul(0xc4ceb9fe1a85ec53);
    x ^ (x >> 33)
}

struct Rng(u64);
impl Rng {
    #[inline(always)]
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0
    }
    #[inline(always)]
    fn below(&mut self, k: usize) -> usize { (self.next() % (k as u64)) as usize }
}

// 1-WL on the incidence graph; returns the sorted final colour histogram.
fn wl(cl: &[[usize; 3]; M], rounds: usize) -> (Vec<u64>, Vec<u64>) {
    let mut vcol = [1u64; N];
    let mut ccol = [2u64; M];
    for _ in 0..rounds {
        let mut nv = [0u64; N];
        for v in 0..N {
            let mut acc: Vec<u64> = Vec::with_capacity(8);
            for (ci, c) in cl.iter().enumerate() {
                if c.contains(&v) { acc.push(ccol[ci]); }
            }
            acc.sort_unstable();
            let mut h = mix(vcol[v] ^ 0x9e3779b97f4a7c15);
            for a in acc { h = mix(h ^ a); }
            nv[v] = h;
        }
        let mut nc = [0u64; M];
        for (ci, c) in cl.iter().enumerate() {
            let mut acc = [vcol[c[0]], vcol[c[1]], vcol[c[2]]];
            acc.sort_unstable();
            let mut h = mix(ccol[ci] ^ 0x7f4a7c159e3779b9);
            for a in acc { h = mix(h ^ a); }
            nc[ci] = h;
        }
        vcol = nv; ccol = nc;
    }
    let mut vs = vcol.to_vec(); vs.sort_unstable();
    let mut cs = ccol.to_vec(); cs.sort_unstable();
    (vs, cs)
}

fn main() {
    let full: u32 = (1u32 << N) - 1;
    let mut rng = Rng(0x243F6A8885A308D3);
    let mut maps: Vec<(HashMap<Vec<u64>, u32>, HashMap<Vec<u64>, u32>)> =
        (0..4).map(|_| (HashMap::new(), HashMap::new())).collect();
    let mut n_sat = 0u32;
    let mut n_unsat = 0u32;

    for _ in 0..SAMPLES {
        // a proper NAE-3 instance: three distinct variables per clause
        let mut cl = [[0usize; 3]; M];
        let mut rows = [0u32; M];
        for k in 0..M {
            let a = rng.below(N);
            let mut b = rng.below(N); while b == a { b = rng.below(N); }
            let mut c = rng.below(N); while c == a || c == b { c = rng.below(N); }
            cl[k] = [a, b, c];
            rows[k] = (1 << a) | (1 << b) | (1 << c);
        }
        // satisfiability: some assignment makes every clause bichromatic
        let sat = (0..=full).any(|g| rows.iter().all(|&t| { let y = g & t; y != 0 && y != t }));
        if sat { n_sat += 1; } else { n_unsat += 1; }

        // L1 : sorted pair co-occurrence profile
        let mut l1: Vec<u64> = Vec::with_capacity(36);
        for i in 0..N { for j in (i + 1)..N {
            let m2 = (1u32 << i) | (1u32 << j);
            l1.push(rows.iter().filter(|&&t| (t & m2) == m2).count() as u64);
        }}
        l1.sort_unstable();

        // L2 : L1 + sorted variable-degree profile
        let mut deg: Vec<u64> = (0..N)
            .map(|v| rows.iter().filter(|&&t| (t >> v) & 1 == 1).count() as u64).collect();
        deg.sort_unstable();
        let mut l2 = l1.clone(); l2.push(u64::MAX); l2.extend(deg.iter());

        // L3 : 1-WL stable colour histogram
        let (vs, cs) = wl(&cl, 4);
        let mut l3 = vs.clone(); l3.push(u64::MAX); l3.extend(cs.iter());

        // L4 : L3 + sorted histogram of colour pairs over co-occurring variable pairs
        let mut pc: Vec<u64> = Vec::with_capacity(36);
        for i in 0..N { for j in (i + 1)..N {
            let m2 = (1u32 << i) | (1u32 << j);
            let w = rows.iter().filter(|&&t| (t & m2) == m2).count() as u64;
            pc.push(mix(vs[i] ^ mix(vs[j])) ^ w);
        }}
        pc.sort_unstable();
        let mut l4 = l3.clone(); l4.push(u64::MAX - 1); l4.extend(pc.iter());

        for (idx, sig) in [l1, l2, l3, l4].into_iter().enumerate() {
            let e = &mut maps[idx];
            if sat { *e.0.entry(sig).or_insert(0) += 1; } else { *e.1.entry(sig).or_insert(0) += 1; }
        }
    }

    println!("kernel6  n={} m={} samples={}  SAT={} UNSAT={}", N, M, SAMPLES, n_sat, n_unsat);
    let names = ["L1 pair co-occurrence profile",
                 "L2 L1 + degree profile      ",
                 "L3 1-WL colour histogram    ",
                 "L4 L3 + colour-pair histogram"];
    for (idx, nm) in names.iter().enumerate() {
        let (s, u) = &maps[idx];
        let mut coll = 0u32;
        let mut coll_unsat_mass = 0u32;
        for (k, c) in u.iter() { if s.contains_key(k) { coll += 1; coll_unsat_mass += c; } }
        println!("  {}  distinct SAT {:>7}  UNSAT {:>5}  COLLIDING UNSAT sigs {:>5}  (unsat instances in a collision: {})",
            nm, s.len(), u.len(), coll, coll_unsat_mass);
    }
}

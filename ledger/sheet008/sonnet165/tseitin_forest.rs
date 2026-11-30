// Sonnet §165 Rust companion: GF(2) charge systems on ARBITRARY finite multigraphs (loops, parallel edges,
// disconnected).  Decision: every component has even total charge.  Count: 2^(|E|-|V|+c).  Witness: spanning forest.
// Cross-checked against exhaustive enumeration.  No external crates.  Build: rustc -O tseitin_forest.rs
use std::time::Instant;

struct Uf { p: Vec<usize> }
impl Uf {
    fn new(n: usize) -> Self { Uf { p: (0..n).collect() } }
    fn find(&mut self, mut x: usize) -> usize { while self.p[x] != x { self.p[x] = self.p[self.p[x]]; x = self.p[x]; } x }
    fn union(&mut self, a: usize, b: usize) -> bool { let (a, b) = (self.find(a), self.find(b)); if a == b { false } else { self.p[a] = b; true } }
}

struct Res { comps: usize, solvable: bool, witness: Option<Vec<u8>> }

/// charge: bit per vertex (u8 0/1). edges: (a,b).
fn solve(n: usize, edges: &[(usize, usize)], charge: &[u8]) -> Res {
    let mut uf = Uf::new(n);
    let mut tree = vec![false; edges.len()];
    for (i, &(a, b)) in edges.iter().enumerate() { if uf.union(a, b) { tree[i] = true; } }
    let mut sum = vec![0u8; n];
    let mut comps = 0;
    for v in 0..n { let r = uf.find(v); if r == v { comps += 1; } sum[r] ^= charge[v]; }
    let solvable = (0..n).all(|v| uf.find(v) != v || sum[v] == 0);
    if !solvable { return Res { comps, solvable, witness: None }; }
    // forest adjacency, iterative DFS order, leaf-up residual propagation
    let mut adj: Vec<Vec<(usize, usize)>> = vec![vec![]; n];
    for (i, &(a, b)) in edges.iter().enumerate() { if tree[i] { adj[a].push((b, i)); adj[b].push((a, i)); } }
    let mut x = vec![0u8; edges.len()];
    let mut resid = charge.to_vec();
    let mut seen = vec![false; n];
    for root in 0..n {
        if seen[root] { continue; }
        seen[root] = true;
        let mut order: Vec<(usize, usize, usize)> = vec![]; // (vertex, parent, parent edge)
        let mut stack = vec![root];
        while let Some(u) = stack.pop() {
            for &(w, ei) in &adj[u] { if !seen[w] { seen[w] = true; order.push((w, u, ei)); stack.push(w); } }
        }
        for &(w, p, ei) in order.iter().rev() { x[ei] = resid[w]; resid[p] ^= resid[w]; resid[w] = 0; }
        assert_eq!(resid[root], 0);
    }
    Res { comps, solvable, witness: Some(x) }
}

fn apply(n: usize, edges: &[(usize, usize)], x: &[u8]) -> Vec<u8> {
    let mut c = vec![0u8; n];
    for (i, &(a, b)) in edges.iter().enumerate() { if x[i] == 1 { c[a] ^= 1; c[b] ^= 1; } }
    c
}

/// brute-force histogram: count[q-mask] = #x with incidence image q (Gray code, one XOR per step)
fn brute_hist(n: usize, edges: &[(usize, usize)]) -> Vec<u64> {
    let e = edges.len();
    let em: Vec<u32> = edges.iter().map(|&(a, b)| (1u32 << a) ^ (1u32 << b)).collect();
    let mut h = vec![0u64; 1 << n];
    let mut q = 0u32;
    h[0] += 1;
    for i in 1u64..(1u64 << e) { let bit = i.trailing_zeros() as usize; q ^= em[bit]; h[q as usize] += 1; }
    h
}

fn main() {
    let t0 = Instant::now();
    // PART 1: exhaustive over all labelled multigraphs (ordered end pairs, so loops and parallel edges occur)
    let mut graphs = 0u64; let mut qs = 0u64; let mut sat = 0u64; let mut unsat = 0u64; let mut wit_ok = 0u64;
    for n in 1usize..=5 {
        let maxe = match n { 1 => 5, 2 => 6, 3 => 6, 4 => 5, _ => 4 };
        let pairs: Vec<(usize, usize)> = (0..n).flat_map(|a| (0..n).map(move |b| (a, b))).collect();
        for e in 0..=maxe {
            let total = (pairs.len() as u64).pow(e as u32);
            for code in 0..total {
                let mut c = code; let mut edges = Vec::with_capacity(e);
                for _ in 0..e { edges.push(pairs[(c % pairs.len() as u64) as usize]); c /= pairs.len() as u64; }
                graphs += 1;
                let h = brute_hist(n, &edges);
                for qm in 0u32..(1 << n) {
                    let charge: Vec<u8> = (0..n).map(|v| ((qm >> v) & 1) as u8).collect();
                    let r = solve(n, &edges, &charge);
                    qs += 1;
                    let expect = if r.solvable { 1u64 << (e + r.comps - n) } else { 0 };
                    assert_eq!(h[qm as usize], expect, "count mismatch n={} edges={:?} q={}", n, edges, qm);
                    if r.solvable { sat += 1; let w = r.witness.unwrap(); assert_eq!(apply(n, &edges, &w), charge); wit_ok += 1; } else { unsat += 1; }
                }
            }
        }
    }
    println!("EXHAUSTIVE: {} multigraphs, {} charge vectors: {} solvable (witness verified {}), {} unsolvable; every count = 2^(E-V+c) or 0  [{:.1}s]",
             graphs, qs, sat, wit_ok, unsat, t0.elapsed().as_secs_f64());

    // PART 2: pseudo-random larger multigraphs, brute histogram up to E=23
    let mut s = 0x9E3779B97F4A7C15u64;
    let mut rnd = move || { s ^= s << 13; s ^= s >> 7; s ^= s << 17; s };
    let mut cases = 0u64; let mut checked = 0u64;
    for _ in 0..400 {
        let n = 2 + (rnd() % 14) as usize; let e = (rnd() % 23) as usize + 1;
        let edges: Vec<(usize, usize)> = (0..e).map(|_| ((rnd() % n as u64) as usize, (rnd() % n as u64) as usize)).collect();
        let h = brute_hist(n, &edges);
        for _ in 0..24 {
            let qm = (rnd() % (1u64 << n)) as u32;
            let charge: Vec<u8> = (0..n).map(|v| ((qm >> v) & 1) as u8).collect();
            let r = solve(n, &edges, &charge);
            let expect = if r.solvable { 1u64 << (e + r.comps - n) } else { 0 };
            assert_eq!(h[qm as usize], expect);
            if let Some(w) = r.witness { assert_eq!(apply(n, &edges, &w), charge); }
            checked += 1;
        }
        cases += 1;
    }
    println!("RANDOM: {} multigraphs (n<=15, E<=23), {} charge vectors vs brute histogram: all agree  [{:.1}s]", cases, checked, t0.elapsed().as_secs_f64());

    // PART 3: scale. disjoint union of K 1000-vertex cycles-with-chords; one odd component flips the answer
    for &n in &[1_000usize, 100_000, 1_000_000, 4_000_000] {
        let comp = 1000usize; let k = n / comp;
        let mut edges = vec![];
        for c in 0..k { let base = c * comp; for i in 0..comp { edges.push((base + i, base + (i + 1) % comp)); edges.push((base + i, base + (i + comp / 2) % comp)); } }
        let mut charge = vec![0u8; n];
        for c in 0..k { charge[c * comp] ^= 1; charge[c * comp + 1] ^= 1; }
        let t = Instant::now();
        let r = solve(n, &edges, &charge);
        let w = r.witness.as_ref().unwrap();
        assert_eq!(apply(n, &edges, w), charge);
        let dt = t.elapsed().as_secs_f64();
        charge[5] ^= 1; // make one component odd
        let r2 = solve(n, &edges, &charge);
        assert!(!r2.solvable);
        println!("SCALE: V={} E={} components={} solvable, witness verified, log2(count)={}  one flip -> 0 solutions  [{:.3}s]",
                 n, edges.len(), r.comps, edges.len() + r.comps - n, dt);
    }
}

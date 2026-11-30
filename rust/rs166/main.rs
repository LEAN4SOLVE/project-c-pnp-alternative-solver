// Fable (Claude Opus 5) 2026-11-30.  Does the clause-local degree-3 relaxation refute a given
// unsatisfiable 3-CNF?  The relaxation asks for a lift point Y on monomials of size <= 3 with
// Y[empty] = 1 and EVERY clause's lifted energy equal to 0.  That is a linear system with
// integer coefficients (after clearing the 1/8), so consistency is exact Gaussian elimination
// over the rationals.  Inconsistent  => the relaxation refutes the formula.
// Consistent    => the relaxation has a zero-energy point on an unsatisfiable formula, i.e.
//                  margin exactly 0 in the sense of ledger row 2047.
use std::collections::HashMap;

type Clause = ([usize; 3], [bool; 3]); // vars (distinct, ascending not required), spins

fn sat(n: usize, cs: &[Clause]) -> bool {
    for mask in 0u64..(1u64 << n) {
        let a: Vec<bool> = (0..n).map(|i| (mask >> i) & 1 == 1).collect();
        if cs.iter().all(|c| (0..3).any(|k| a[c.0[k]] != c.1[k])) { return true; }
    }
    false
}

// ---- exact rational Gaussian elimination -------------------------------------------------
fn gcd(a: i128, b: i128) -> i128 { if b == 0 { a.abs() } else { gcd(b, a % b) } }
#[derive(Clone, Copy, PartialEq, Debug)]
struct Q { n: i128, d: i128 }
impl Q {
    fn new(n: i128, d: i128) -> Q {
        if n == 0 { return Q { n: 0, d: 1 }; }
        let s = if d < 0 { -1 } else { 1 };
        let g = gcd(n, d);
        Q { n: s * n / g, d: s * d / g }
    }
    fn zero() -> Q { Q { n: 0, d: 1 } }
    fn is_zero(&self) -> bool { self.n == 0 }
    fn add(self, o: Q) -> Q { Q::new(self.n * o.d + o.n * self.d, self.d * o.d) }
    fn mul(self, o: Q) -> Q { Q::new(self.n * o.n, self.d * o.d) }
    fn neg(self) -> Q { Q { n: -self.n, d: self.d } }
    fn inv(self) -> Q { Q::new(self.d, self.n) }
}

/// monomial index: sorted subsets of {0..n-1} of size <= 3
fn monomials(n: usize) -> (Vec<Vec<usize>>, HashMap<Vec<usize>, usize>) {
    let mut v: Vec<Vec<usize>> = vec![vec![]];
    for i in 0..n { v.push(vec![i]); }
    for i in 0..n { for j in i+1..n { v.push(vec![i, j]); } }
    for i in 0..n { for j in i+1..n { for k in j+1..n { v.push(vec![i, j, k]); } } }
    let mut m = HashMap::new();
    for (idx, s) in v.iter().enumerate() { m.insert(s.clone(), idx); }
    (v, m)
}

/// Returns true if the system { Y[empty]=1, every clause lift = 0 } is CONSISTENT.
fn local_relaxation_consistent(n: usize, cs: &[Clause]) -> bool { local_relax(n,cs).0 }
fn local_relax(n: usize, cs: &[Clause]) -> (bool, bool) {
    let (mons, idx) = monomials(n);
    let dim = mons.len();
    let mut rows: Vec<Vec<Q>> = Vec::new(); // dim coefficients + rhs at position dim
    // Y[empty] = 1
    let mut r0 = vec![Q::zero(); dim + 1];
    r0[idx[&vec![]]] = Q::new(1, 1);
    r0[dim] = Q::new(1, 1);
    rows.push(r0);
    // each clause: sum over u subset of {0,1,2} of prod_{k in u} (-q_k) * Y[slot(u)] = 0
    for c in cs {
        let mut r = vec![Q::zero(); dim + 1];
        for u in 0u8..8 {
            let mut coef: i128 = 1;
            let mut slot: Vec<usize> = Vec::new();
            for k in 0..3 {
                if (u >> k) & 1 == 1 {
                    coef *= if c.1[k] { -1 } else { 1 } * -1; // -(q_k), q_k = +1 if spin false
                    slot.push(c.0[k]);
                }
            }
            slot.sort_unstable();
            slot.dedup();
            let key = idx[&slot];
            r[key] = r[key].add(Q::new(coef, 1));
        }
        rows.push(r);
    }
    // forward elimination
    let mut pivot_row = 0usize;
    for col in 0..dim {
        let mut sel = None;
        for r in pivot_row..rows.len() { if !rows[r][col].is_zero() { sel = Some(r); break; } }
        if let Some(s) = sel {
            rows.swap(pivot_row, s);
            let inv = rows[pivot_row][col].inv();
            for j in 0..=dim { rows[pivot_row][j] = rows[pivot_row][j].mul(inv); }
            for r in 0..rows.len() {
                if r != pivot_row && !rows[r][col].is_zero() {
                    let f = rows[r][col].neg();
                    for j in 0..=dim {
                        let add = rows[pivot_row][j].mul(f);
                        rows[r][j] = rows[r][j].add(add);
                    }
                }
            }
            pivot_row += 1;
            if pivot_row == rows.len() { break; }
        }
    }
    // inconsistent iff some row is all-zero on the left with nonzero rhs
    for r in &rows {
        if (0..dim).all(|j| r[j].is_zero()) && !r[dim].is_zero() { return (false, false); }
    }
    // canonical solution: free variables set to 0, pivots read off
    let mut sol = vec![Q::zero(); dim];
    for r in &rows {
        if let Some(p) = (0..dim).find(|&j| !r[j].is_zero()) {
            if r[p] == Q::new(1,1) { sol[p] = r[dim]; }
        }
    }
    let inbox = sol.iter().all(|q| q.n.abs() <= q.d.abs());
    (true, inbox)
}

/// XOR constraint on three distinct vars with target parity `par` (true = odd number of trues),
/// encoded as the 4 clauses forbidding the wrong-parity patterns.
fn xor_clauses(v: [usize; 3], par: bool) -> Vec<Clause> {
    let mut out = Vec::new();
    for p in 0u8..8 {
        let bits = [(p & 1) == 1, ((p >> 1) & 1) == 1, ((p >> 2) & 1) == 1];
        let odd = bits.iter().filter(|b| **b).count() % 2 == 1;
        if odd != par {
            // forbid this pattern: clause is satisfied unless a == bits, so spins = bits
            out.push((v, bits));
        }
    }
    out
}

/// Tseitin on a graph given as an edge list; charge per vertex.
fn tseitin(nv: usize, edges: &[(usize, usize)], charge: &[bool]) -> (usize, Vec<Clause>) {
    let n = edges.len();
    let mut cs = Vec::new();
    for v in 0..nv {
        let inc: Vec<usize> = (0..n).filter(|&e| edges[e].0 == v || edges[e].1 == v).collect();
        if inc.len() == 3 {
            cs.extend(xor_clauses([inc[0], inc[1], inc[2]], charge[v]));
        }
    }
    (n, cs)
}

// ---- deterministic PRNG ------------------------------------------------------------------
struct Rng(u64);
impl Rng { fn next(&mut self) -> u64 { let mut x = self.0; x ^= x << 13; x ^= x >> 7; x ^= x << 17; self.0 = x; x } }

/// Verify the explicit XOR lift directly: Y[empty]=1, Y[|s|=1]=Y[|s|=2]=0, Y[triple of a vertex]
/// = product of that vertex's clause spins.  Returns (all clause energies zero, all |Y| <= 1).
fn verify_explicit_lift(n: usize, cs: &[Clause]) -> (bool, bool) {
    let (_mons, idx) = monomials(n);
    let mut triple: HashMap<Vec<usize>, i128> = HashMap::new();
    for c in cs {
        let mut t = c.0.to_vec(); t.sort_unstable();
        if t.len() != 3 || t[0]==t[1] || t[1]==t[2] { return (false, false); }
        // q_k = +1 if spin false else -1 ; the witness needs Y[t] = prod q_k
        let p: i128 = (0..3).map(|k| if c.1[k] { -1i128 } else { 1 }).product();
        match triple.get(&t) { Some(v) if *v != p => return (false, false), _ => { triple.insert(t, p); } }
    }
    let mut y = vec![Q::zero(); idx.len()];
    y[idx[&vec![]]] = Q::new(1,1);
    for (t, p) in &triple { y[idx[t]] = Q::new(*p, 1); }
    let mut allzero = true;
    for c in cs {
        let mut acc = Q::zero();
        for u in 0u8..8 {
            let mut coef: i128 = 1; let mut slot: Vec<usize> = Vec::new();
            for k in 0..3 { if (u>>k)&1==1 {
                coef *= if c.1[k] { -1 } else { 1 } * -1; slot.push(c.0[k]); } }
            slot.sort_unstable();
            acc = acc.add(Q::new(coef,1).mul(y[idx[&slot]]));
        }
        if !acc.is_zero() { allzero = false; }
    }
    let inbox = y.iter().all(|q| q.n.abs() <= q.d.abs());
    (allzero, inbox)
}

fn main() {
    println!("=== EXPERIMENT 1: the eight clauses on one triple (unsatisfiable) ===");
    let all8: Vec<Clause> = (0u8..8).map(|p| ([0, 1, 2],
        [(p & 1) == 1, ((p >> 1) & 1) == 1, ((p >> 2) & 1) == 1])).collect();
    println!("  satisfiable: {}", sat(3, &all8));
    println!("  clause-local relaxation consistent: {}  (false = REFUTED)",
        local_relaxation_consistent(3, &all8));

    println!("\n=== EXPERIMENT 2: Tseitin on K4, every odd charge vector (unsatisfiable) ===");
    let k4: Vec<(usize, usize)> = vec![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)];
    let mut tse_consistent = 0; let mut tse_total = 0;
    for mask in 0u8..16 {
        let ch: Vec<bool> = (0..4).map(|i| (mask >> i) & 1 == 1).collect();
        let odd = ch.iter().filter(|b| **b).count() % 2 == 1;
        if !odd { continue; }
        let (n, cs) = tseitin(4, &k4, &ch);
        let s = sat(n, &cs);
        let c = local_relaxation_consistent(n, &cs);
        tse_total += 1; if c { tse_consistent += 1; }
        let (z, ib) = verify_explicit_lift(n, &cs);
        println!("  charge {:?}  vars {} clauses {}  sat {}  consistent {}  explicit lift: all energies 0 = {}, in box = {}",
            ch, n, cs.len(), s, c, z, ib);
    }
    println!("  -> {}/{} odd-charge Tseitin-K4 instances are NOT refuted by the relaxation",
        tse_consistent, tse_total);

    println!("\n=== EXPERIMENT 3: Tseitin on the 3-prism (6 vertices, 9 edges), odd charge ===");
    let prism: Vec<(usize, usize)> = vec![(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(0,3),(1,4),(2,5)];
    let ch = vec![true, false, false, false, false, false];
    let (n, cs) = tseitin(6, &prism, &ch);
    let (z, ib) = verify_explicit_lift(n, &cs);
    println!("  vars {} clauses {}  sat {}  consistent {}  explicit lift: all energies 0 = {}, in box = {}",
        n, cs.len(), sat(n, &cs), local_relaxation_consistent(n, &cs), z, ib);
    println!("\n=== EXPERIMENT 3b: larger 3-regular Tseitin, explicit lift at scale ===");
    for &k in &[4usize, 6, 8, 10, 12, 20, 40] {
        // Mobius-Kantor style cubic circulant: cycle plus the antipodal chords
        let mut edges: Vec<(usize,usize)> = (0..k).map(|i| (i, (i+1)%k)).collect();
        for i in 0..k/2 { edges.push((i, i + k/2)); }
        let mut ch = vec![false; k]; ch[0] = true;
        let (nn, ccs) = tseitin(k, &edges, &ch);
        if ccs.is_empty() { println!("  k={} skipped (not cubic)", k); continue; }
        let (z, ib) = verify_explicit_lift(nn, &ccs);
        println!("  k={:3} vertices, {} edge-vars, {} clauses: explicit lift all energies 0 = {}, in box = {}",
            k, nn, ccs.len(), z, ib);
    }

    println!("\n=== EXPERIMENT 4: random UNSATISFIABLE 3-CNFs, n = 4 and 5 ===");
    let mut rng = Rng(0x9E3779B97F4A7C15);
    for n in 4..=5usize {
        let mut triples: Vec<[usize; 3]> = Vec::new();
        for i in 0..n { for j in i+1..n { for k in j+1..n { triples.push([i, j, k]); } } }
        let mut found = 0; let mut refuted = 0; let mut notref = 0; let mut tries = 0; let mut boxed = 0;
        while found < 60 && tries < 400000 {
            tries += 1;
            let m = 6 + (rng.next() as usize % 18);
            let mut cs = Vec::new();
            for _ in 0..m {
                let t = triples[rng.next() as usize % triples.len()];
                let p = rng.next() as u8 % 8;
                cs.push((t, [(p & 1) == 1, ((p >> 1) & 1) == 1, ((p >> 2) & 1) == 1]));
            }
            if sat(n, &cs) { continue; }
            found += 1;
            let (cons, ib) = local_relax(n, &cs);
            if cons { notref += 1; if ib { boxed += 1; } } else { refuted += 1; }
        }
        println!("  n={}  unsat samples {}  REFUTED {}  not refuted {}  (of those, {} have an IN-BOX zero-energy point)",
            n, found, refuted, notref, boxed);
    }

    println!("\n=== EXPERIMENT 5: does the relaxation ever refute a SATISFIABLE formula? ===");
    let mut rng2 = Rng(0xDEADBEEFCAFE1234);
    let mut bad = 0; let mut tested = 0;
    for n in 3..=5usize {
        let mut triples: Vec<[usize; 3]> = Vec::new();
        for i in 0..n { for j in i+1..n { for k in j+1..n { triples.push([i, j, k]); } } }
        for _ in 0..3000 {
            let m = 1 + (rng2.next() as usize % 14);
            let mut cs = Vec::new();
            for _ in 0..m {
                let t = triples[rng2.next() as usize % triples.len()];
                let p = rng2.next() as u8 % 8;
                cs.push((t, [(p & 1) == 1, ((p >> 1) & 1) == 1, ((p >> 2) & 1) == 1]));
            }
            if !sat(n, &cs) { continue; }
            tested += 1;
            if !local_relaxation_consistent(n, &cs) { bad += 1; }
        }
    }
    println!("  satisfiable formulas tested {}  wrongly refuted {}  (0 = relaxation is SOUND)", tested, bad);
}

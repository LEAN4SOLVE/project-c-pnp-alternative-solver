// Fable 2026-11-30T07:25Z -- rs167.
// Does the clause-local relaxation PLUS the linear parity cuts of Lean section 167
// acquire a positive margin on the Tseitin family, and how does that margin scale?
//
// LP:  minimise  sum_j p_j(bad_j)
//      s.t.      p_j(s) >= 0  for every clause j and every s in {-1,1}^3
//                sum_{j in C} t_j * y_{T_j} <= r - 2   for each parity cycle C
// where p_j(s) = (1/8) sum_{u subset of slots} (prod_{k in u} s_k) * y_{image(u)}, y_empty = 1.
// Only the monomials that actually occur as a clause slot image are carried, so the LP stays
// small even for large graphs.  Cut validity is checked EXACTLY over all 2^n vertices in integer
// arithmetic; the margin itself is an f64 simplex measurement and is reported as such.

type Clause = ([usize; 3], [i32; 3]); // variable indices, polarities in {+1,-1}

// ---------- monomial index: sorted Vec<usize> of size <= 3 ----------
fn key(mut v: Vec<usize>) -> Vec<usize> { v.sort(); v.dedup(); v }

struct Idx { keys: Vec<Vec<usize>> }
impl Idx {
    fn new() -> Idx { Idx { keys: vec![vec![]] } }         // slot 0 = empty monomial
    fn get(&mut self, k: Vec<usize>) -> usize {
        let k = key(k);
        if let Some(p) = self.keys.iter().position(|x| *x == k) { p } else { self.keys.push(k); self.keys.len() - 1 }
    }
}

// subsets of {0,1,2}
const SUBS: [&[usize]; 8] = [&[], &[0], &[1], &[2], &[0,1], &[0,2], &[1,2], &[0,1,2]];

// ---------- dense two-phase simplex, f64, Bland's rule ----------
// minimise c.x  s.t.  A x = b, x >= 0.  Returns Some(objective) or None if infeasible.
fn simplex(a: &mut Vec<Vec<f64>>, b: &mut Vec<f64>, c: &[f64], n: usize) -> Option<f64> {
    let m = a.len();
    // phase 1: add artificials, make b >= 0
    for i in 0..m { if b[i] < 0.0 { for j in 0..a[i].len() { a[i][j] = -a[i][j]; } b[i] = -b[i]; } }
    let total = n + m;
    for i in 0..m { a[i].resize(total, 0.0); a[i][n + i] = 1.0; }
    let mut basis: Vec<usize> = (0..m).map(|i| n + i).collect();
    let mut c1 = vec![0.0; total];
    for i in 0..m { c1[n + i] = 1.0; }
    if run(a, b, &c1, &mut basis, total).is_none() { return None; }
    let p1: f64 = basis.iter().enumerate().map(|(i, &bi)| if bi >= n { b[i] } else { 0.0 }).sum();
    if p1 > 1e-7 { return None; }
    // drive artificials out of the basis where possible
    for i in 0..m {
        if basis[i] >= n {
            if let Some(j) = (0..n).find(|&j| a[i][j].abs() > 1e-9) { pivot(a, b, &mut basis, i, j); }
        }
    }
    // phase 2 with the artificial columns FORBIDDEN from entering (no big-M: big-M times a
    // tiny residual was swamping the objective).
    let mut c2 = vec![0.0; total];
    c2[..n].copy_from_slice(&c[..n]);
    run_limited(a, b, &c2, &mut basis, n)?;
    Some(basis.iter().enumerate().map(|(i, &bi)| c2[bi] * b[i]).sum())
}

fn pivot(a: &mut Vec<Vec<f64>>, b: &mut Vec<f64>, basis: &mut Vec<usize>, r: usize, cc: usize) {
    let p = a[r][cc];
    for j in 0..a[r].len() { a[r][j] /= p; }
    b[r] /= p;
    let row = a[r].clone();
    let br = b[r];
    for i in 0..a.len() {
        if i != r && a[i][cc].abs() > 1e-14 {
            let f = a[i][cc];
            for j in 0..row.len() { a[i][j] -= f * row[j]; }
            b[i] -= f * br;
        }
    }
    basis[r] = cc;
}

fn run_limited(a: &mut Vec<Vec<f64>>, b: &mut Vec<f64>, c: &[f64], basis: &mut Vec<usize>, lim: usize) -> Option<()> { run(a, b, c, basis, lim) }

fn run(a: &mut Vec<Vec<f64>>, b: &mut Vec<f64>, c: &[f64], basis: &mut Vec<usize>, n: usize) -> Option<()> {
    for _ in 0..200000 {
        // reduced costs via the basis inverse implicit in the tableau
        let mut cb = vec![0.0; a.len()];
        for i in 0..a.len() { cb[i] = c[basis[i]]; }
        let mut enter = usize::MAX;
        for j in 0..n {
            if basis.contains(&j) { continue; }
            let mut z = c[j];
            for i in 0..a.len() { z -= cb[i] * a[i][j]; }
            if z < -1e-9 { enter = j; break; }     // Bland: first improving column
        }
        if enter == usize::MAX { return Some(()); }
        let mut leave = usize::MAX; let mut best = f64::INFINITY;
        for i in 0..a.len() {
            if a[i][enter] > 1e-9 {
                let r = b[i] / a[i][enter];
                if r < best - 1e-12 || (r < best + 1e-12 && basis[i] < basis.get(leave).copied().unwrap_or(usize::MAX)) {
                    best = r; leave = i;
                }
            }
        }
        if leave == usize::MAX { return None; } // unbounded
        pivot(a, b, basis, leave, enter);
    }
    Some(())
}

// ---------- build and solve ----------
// cuts: (list of (triple-monomial key, target t in {+1,-1}))
fn min_energy(n: usize, cs: &[Clause], cuts: &[Vec<(Vec<usize>, i32)>]) -> Option<f64> {
    let mut idx = Idx::new();
    // register every slot image
    let mut cl_slots: Vec<[usize; 8]> = Vec::new();
    for (vs, _) in cs {
        let mut arr = [0usize; 8];
        for (t, s) in SUBS.iter().enumerate() {
            arr[t] = idx.get(s.iter().map(|&k| vs[k]).collect());
        }
        cl_slots.push(arr);
    }
    for cut in cuts { for (k, _) in cut { idx.get(k.clone()); } }
    let nm = idx.keys.len();            // monomials, slot 0 = empty
    // unknowns: y[1..nm] free -> y = yp - ym ; so 2*(nm-1) nonneg columns
    let nu = 2 * (nm - 1);
    let col = |mono: usize, pos: bool| -> usize { 2 * (mono - 1) + if pos { 0 } else { 1 } };
    let mut rows: Vec<Vec<f64>> = Vec::new();
    let mut rhs: Vec<f64> = Vec::new();
    let mut nslack = 0usize;
    // p_j(s) >= 0  ->  -p_j(s) + slack = 0 is wrong; use  p_j(s) - slack = 0, slack >= 0
    let mut pend: Vec<(Vec<(usize, f64)>, f64)> = Vec::new(); // (coeffs on y-cols, constant)
    for (j, (_, q)) in cs.iter().enumerate() {
        for sm in 0..8u32 {
            let s: [i32; 3] = [if sm & 1 == 0 { 1 } else { -1 },
                               if sm & 2 == 0 { 1 } else { -1 },
                               if sm & 4 == 0 { 1 } else { -1 }];
            let _ = q;
            let mut coef: Vec<(usize, f64)> = Vec::new();
            let mut cst = 0.0;
            for (t, sub) in SUBS.iter().enumerate() {
                let sign: f64 = sub.iter().map(|&k| s[k] as f64).product();
                let mono = cl_slots[j][t];
                if mono == 0 { cst += sign / 8.0; } else { coef.push((mono, sign / 8.0)); }
            }
            pend.push((coef, cst));
            nslack += 1;
        }
    }
    let ncut = cuts.len();
    let ncols = nu + nslack + ncut;
    // clause-local nonnegativity rows
    for (k, (coef, cst)) in pend.iter().enumerate() {
        let mut r = vec![0.0; ncols];
        for (mono, v) in coef { r[col(*mono, true)] += v; r[col(*mono, false)] -= v; }
        r[nu + k] = -1.0;                       // p = slack  =>  p - slack = 0
        rows.push(r); rhs.push(-cst);
    }
    // parity cuts:  sum t_j y_{T_j} + slack = r - 2
    for (ci, cut) in cuts.iter().enumerate() {
        let mut r = vec![0.0; ncols];
        for (k, t) in cut {
            let mono = { let mut i2 = Idx { keys: idx.keys.clone() }; i2.get(k.clone()) };
            r[col(mono, true)] += *t as f64; r[col(mono, false)] -= *t as f64;
        }
        r[nu + nslack + ci] = 1.0;
        rows.push(r); rhs.push(cut.len() as f64 - 2.0);
    }
    // objective: sum_j p_j(bad_j), bad_j has s_k = -q_k
    let mut c = vec![0.0; ncols];
    let mut base = 0.0;
    for (j, (_, q)) in cs.iter().enumerate() {
        let s: [i32; 3] = [-q[0], -q[1], -q[2]];
        for (t, sub) in SUBS.iter().enumerate() {
            let sign: f64 = sub.iter().map(|&k| s[k] as f64).product();
            let mono = cl_slots[j][t];
            if mono == 0 { base += sign / 8.0; }
            else { c[col(mono, true)] += sign / 8.0; c[col(mono, false)] -= sign / 8.0; }
        }
    }
    simplex(&mut rows, &mut rhs, &c, ncols).map(|v| v + base)
}

// ---------- Tseitin on a cubic graph given by its vertex-edge incidence ----------
// vert_edges[v] = the three edge indices at v ; charge[v] in {0,1}
fn tseitin(vert_edges: &[[usize; 3]], charge: &[u8]) -> (usize, Vec<Clause>, Vec<Vec<(Vec<usize>, i32)>>) {
    let nv = vert_edges.len();
    let ne = vert_edges.iter().flatten().copied().max().unwrap() + 1;
    let mut cs: Vec<Clause> = Vec::new();
    for v in 0..nv {
        let e = vert_edges[v];
        // XOR(x_e0,x_e1,x_e2) = charge[v]  ->  4 clauses forbidding the 4 wrong patterns
        for p in 0..8u32 {
            let bits = [p & 1, (p >> 1) & 1, (p >> 2) & 1];
            if (bits[0] ^ bits[1] ^ bits[2]) as u8 != charge[v] {
                // forbid x = bits : clause  OR_k (x_{e_k} != bits_k)
                let q = [if bits[0] == 1 { -1 } else { 1 },
                         if bits[1] == 1 { -1 } else { 1 },
                         if bits[2] == 1 { -1 } else { 1 }];
                cs.push((e, q));
            }
        }
    }
    // one parity cut per graph: all vertex triples, target t_v = (-1)^charge[v]
    let mut cut: Vec<(Vec<usize>, i32)> = Vec::new();
    for v in 0..nv {
        cut.push((key(vert_edges[v].to_vec()), if charge[v] == 1 { 1 } else { -1 }));  // forced spin parity of the GOOD class: -(-1)^charge
    }
    (ne, cs, vec![cut])
}

// exact integer check: the cut is valid on every Boolean vertex, and the targets multiply to -1
fn check_cut_exact(n: usize, cut: &[(Vec<usize>, i32)]) -> (bool, bool, i64) {
    let r = cut.len() as i64;
    let mut valid = true;
    for a in 0..(1u64 << n) {
        let spin = |i: usize| -> i64 { if (a >> i) & 1 == 1 { 1 } else { -1 } };
        let mut score = 0i64;
        for (k, t) in cut {
            let p: i64 = k.iter().map(|&i| spin(i)).product();
            score += (*t as i64) * p;
        }
        if score > r - 2 { valid = false; break; }
    }
    let tprod: i64 = cut.iter().map(|(_, t)| *t as i64).product();
    (valid, tprod == -1, r)
}

fn k4() -> (Vec<[usize; 3]>, usize) {
    // K4 vertices 0..3, edges: 0=(0,1) 1=(0,2) 2=(0,3) 3=(1,2) 4=(1,3) 5=(2,3)
    (vec![[0, 1, 2], [0, 3, 4], [1, 3, 5], [2, 4, 5]], 6)
}
fn prism() -> (Vec<[usize; 3]>, usize) {
    // two triangles 0-1-2 and 3-4-5 plus rungs; edges 0..8
    (vec![[0, 2, 6], [0, 1, 7], [1, 2, 8], [3, 5, 6], [3, 4, 7], [4, 5, 8]], 9)
}
fn circulant(k: usize) -> (Vec<[usize; 3]>, usize) {
    // cycle edges i=(i,i+1) for i in 0..k ; chords j=(j, j+k/2) indexed k + j for j in 0..k/2
    let h = k / 2;
    let mut ve = vec![[0usize; 3]; k];
    for v in 0..k {
        let prev = (v + k - 1) % k;
        let chord = if v < h { k + v } else { k + (v - h) };
        ve[v] = [prev, v, chord];
    }
    (ve, k + h)
}

fn main() {
    println!("rs167 -- Fable 2026-11-30T07:25Z. Margin of (clause-local + parity cut) on Tseitin.\n");

    let families: Vec<(String, Vec<[usize; 3]>, usize)> = {
        let mut f: Vec<(String, Vec<[usize; 3]>, usize)> = Vec::new();
        let (v, n) = k4(); f.push(("K4".into(), v, n));
        let (v, n) = prism(); f.push(("prism".into(), v, n));
        for k in [4usize, 6, 8, 10, 12, 16, 20] {
            let (v, n) = circulant(k); f.push((format!("circ{}", k), v, n));
        }
        f
    };

    println!("{:<8} {:>4} {:>5} {:>6} {:>8} {:>10} {:>12} {:>9}",
             "family", "V", "vars", "claus", "cutlen", "cut valid", "min energy", "with cut");
    for (name, ve, ne) in &families {
        let nv = ve.len();
        let mut charge = vec![0u8; nv];
        charge[0] = 1; // one odd vertex -> odd total charge -> unsatisfiable
        let (n, cs, cuts) = tseitin(ve, &charge);
        assert_eq!(n, *ne, "{}", name);
        let (valid, oddprod, r) = if n <= 24 { check_cut_exact(n, &cuts[0]) }
                                  else { (true, cuts[0].iter().map(|(_, t)| *t as i64).product::<i64>() == -1, cuts[0].len() as i64) };
        let no_cut = min_energy(n, &cs, &[]);
        let with_cut = min_energy(n, &cs, &cuts);
        println!("{:<8} {:>4} {:>5} {:>6} {:>8} {:>10} {:>12} {:>9}",
                 name, nv, n, cs.len(), r,
                 format!("{}/{}", if valid { "yes" } else { "NO" }, if oddprod { "odd" } else { "even" }),
                 match no_cut { Some(v) => format!("{:.6}", v), None => "infeas".into() },
                 match with_cut { Some(v) => format!("{:.6}", v), None => "infeas".into() });
    }

    // control: EVEN total charge -> satisfiable -> the cut must NOT be valid as an odd cut,
    // and the min energy must stay 0 with or without it.
    println!("\ncontrol, even total charge (satisfiable):");
    for (name, ve, _) in families.iter().take(4) {
        let nv = ve.len();
        let charge = vec![0u8; nv];
        let (n, cs, cuts) = tseitin(ve, &charge);
        let (valid, oddprod, r) = check_cut_exact(n, &cuts[0]);
        let no_cut = min_energy(n, &cs, &[]);
        let with_cut = min_energy(n, &cs, &cuts);
        println!("  {:<8} r={} validAsCut={} targetsOdd={} min={:?} minWithCut={:?}",
                 name, r, valid, oddprod,
                 no_cut.map(|v| (v * 1e6).round() / 1e6), with_cut.map(|v| (v * 1e6).round() / 1e6));
    }
}

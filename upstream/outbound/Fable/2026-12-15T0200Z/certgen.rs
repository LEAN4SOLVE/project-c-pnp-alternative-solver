// faldec v5 / certgen - emits Lean-kernel-checkable UNSAT certificates for NAE-3.
// Certificate format (Fable §294/§295):
//   M * pairMat(T) + D*I - mu*J = sum_i lam_i * ell_i ell_i^T,  lam_i >= 0, M > 0, mu >= 0
//   with  D*n < 2*M*k + mu   (mu term valid only when n is odd: (sum s)^2 >= 1)
// Checking costs n^2 integer equalities: POLYNOMIAL, unlike enumerating 2^n assignments.
// Exact rational LDL^T, then denominators cleared so every emitted number is an integer.
use std::io::{self, Read};

fn gcd(a: i128, b: i128) -> i128 { let (mut a, mut b) = (a.abs(), b.abs()); while b != 0 { let t = a % b; a = b; b = t; } if a == 0 { 1 } else { a } }
fn lcm(a: i128, b: i128) -> i128 { (a / gcd(a, b)).saturating_mul(b).abs().max(1) }

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Q { n: i128, d: i128 }
impl Q {
    fn new(n: i128, d: i128) -> Q { let s = if d < 0 { -1 } else { 1 }; let g = gcd(n, d); Q { n: s * n / g, d: s * d / g } }
    fn zero() -> Q { Q { n: 0, d: 1 } }
    fn int(n: i128) -> Q { Q { n, d: 1 } }
    fn add(self, o: Q) -> Q { Q::new(self.n * o.d + o.n * self.d, self.d * o.d) }
    fn sub(self, o: Q) -> Q { Q::new(self.n * o.d - o.n * self.d, self.d * o.d) }
    fn mul(self, o: Q) -> Q { Q::new(self.n * o.n, self.d * o.d) }
    fn div(self, o: Q) -> Q { Q::new(self.n * o.d, self.d * o.n) }
    fn is_zero(self) -> bool { self.n == 0 }
    fn is_neg(self) -> bool { self.n < 0 }
}

type Mat = Vec<Vec<Q>>;

/// Exact LDL^T of a symmetric rational matrix. Returns (d_i, w_i) with B = sum d_i w_i w_i^T,
/// or None if B is not PSD.
fn ldl(b0: &Mat, n: usize) -> Option<Vec<(Q, Vec<Q>)>> {
    let mut b = b0.clone();
    let mut out = Vec::new();
    for i in 0..n {
        let p = b[i][i];
        if p.is_neg() { return None; }
        if p.is_zero() {
            // PSD requires the whole row to vanish
            for j in 0..n { if !b[i][j].is_zero() { return None; } }
            continue;
        }
        let mut w = vec![Q::zero(); n];
        w[i] = Q::int(1);
        for j in (i + 1)..n { w[j] = b[j][i].div(p); }
        for j in (i + 1)..n {
            for k in (i + 1)..n {
                let delta = w[j].mul(w[k]).mul(p);
                b[j][k] = b[j][k].sub(delta);
            }
        }
        for j in 0..n { b[i][j] = Q::zero(); b[j][i] = Q::zero(); }
        out.push((p, w));
    }
    Some(out)
}

struct Cert { m: i128, d: i128, mu: i128, lam: Vec<i128>, ell: Vec<Vec<i128>> }

/// Clear denominators so every coefficient and vector entry is an integer.
fn integerize(sq: Vec<(Q, Vec<Q>)>, n: usize, m: i128, d: i128, mu: i128) -> Cert {
    let mut lam_q: Vec<Q> = Vec::new();
    let mut ell_i: Vec<Vec<i128>> = Vec::new();
    for (dd, w) in sq {
        let mut q = 1i128;
        for x in &w { q = lcm(q, x.d); }
        let wi: Vec<i128> = w.iter().map(|x| x.n * (q / x.d)).collect();
        lam_q.push(dd.div(Q::int(q).mul(Q::int(q))));
        ell_i.push(wi);
    }
    let mut scale = 1i128;
    for l in &lam_q { scale = lcm(scale, l.d); }
    let lam: Vec<i128> = lam_q.iter().map(|l| l.n * (scale / l.d)).collect();
    let _ = n;
    Cert { m: m * scale, d: d * scale, mu: mu * scale, lam, ell: ell_i }
}

/// Independent re-check of the identity, entry by entry (the same check the Lean kernel performs).
fn verify(a: &Vec<Vec<i128>>, n: usize, k: usize, c: &Cert, odd_ok: bool) -> bool {
    if c.m <= 0 || c.mu < 0 || c.lam.iter().any(|&l| l < 0) { return false; }
    if c.mu > 0 && !odd_ok { return false; }
    for u in 0..n { for v in 0..n {
        let lhs = c.m * a[u][v] + (if u == v { c.d } else { 0 }) - c.mu;
        let mut rhs = 0i128;
        for i in 0..c.lam.len() { rhs += c.lam[i] * c.ell[i][u] * c.ell[i][v]; }
        if lhs != rhs { return false; }
    }}
    c.d * (n as i128) < 2 * c.m * (k as i128) + c.mu
}

fn find_cert(a: &Vec<Vec<i128>>, n: usize, k: usize) -> Option<Cert> {
    let odd = n % 2 == 1;
    let mu_max: i128 = if odd { 6 } else { 0 };
    for mu in 0..=mu_max {
        for d in 0..=(4 * n as i128 + 8) {
            if d * (n as i128) >= 2 * (k as i128) + mu { break; }   // M = 1 at search time
            let b: Mat = (0..n).map(|u| (0..n).map(|v|
                Q::int(a[u][v] + (if u == v { d } else { 0 }) - mu)).collect()).collect();
            if let Some(sq) = ldl(&b, n) {
                let cert = integerize(sq, n, 1, d, mu);
                if verify(a, n, k, &cert, odd) { return Some(cert); }
            }
        }
    }
    None
}

fn emit_lean(c: &Cert, n: usize, name: &str) -> String {
    let mut s = String::new();
    s.push_str(&format!("-- certificate for `{}`: M={} D={} mu={} squares={}\n", name, c.m, c.d, c.mu, c.lam.len()));
    s.push_str(&format!("-- check cost: {} integer equalities\n", n * n));
    s.push_str(&format!("  (M := {}) (D := {}) (mu := {})\n", c.m, c.d, c.mu));
    s.push_str(&format!("  (lam := ![{}])\n", c.lam.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", ")));
    s.push_str("  (ell := ![");
    s.push_str(&c.ell.iter().map(|w| format!("![{}]", w.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", "))).collect::<Vec<_>>().join(", "));
    s.push_str("])\n");
    s
}

fn main() {
    let mut inp = String::new(); io::stdin().read_to_string(&mut inp).unwrap();
    let mut it = inp.lines();
    let first = it.next().unwrap(); let mut p = first.split_whitespace();
    let n: usize = p.next().unwrap().parse().unwrap();
    let _m: usize = p.next().unwrap().parse().unwrap();
    let cls: Vec<Vec<usize>> = it.map(|l| l.split_whitespace()
        .map(|t| t.parse::<i64>().unwrap().unsigned_abs() as usize - 1).collect())
        .filter(|c: &Vec<usize>| c.len() == 3).collect();
    let k = cls.len();
    let mut a = vec![vec![0i128; n]; n];
    for c in &cls { for i in 0..3 { for j in 0..3 { if i != j { a[c[i]][c[j]] += 1; } } } }
    match find_cert(&a, n, k) {
        Some(c) => {
            print!("CERT n={} k={} M={} D={} mu={} squares={}\n", n, k, c.m, c.d, c.mu, c.lam.len());
            print!("{}", emit_lean(&c, n, "instance"));
        }
        None => println!("NOCERT n={} k={}", n, k),
    }
}

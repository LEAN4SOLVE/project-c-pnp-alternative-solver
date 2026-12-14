// Fable kernel8: elimination (exact NAE Davis-Putnam, §289) followed by STATIC GF(2) linearization.
// For e = 0..4 eliminations of the current max-degree variable: refutation rate on UNSAT NAE-3, and blow-up.
const N: usize = 10;
type Lit = (usize, u8);
struct Rng(u64);
impl Rng { fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 }
           fn below(&mut self, k: usize) -> usize { (self.next() % k as u64) as usize } }
fn sat(cl: &[Vec<Lit>]) -> bool {
    (0u32..(1 << N)).any(|a| cl.iter().all(|c| { let mut z = false; let mut o = false;
        for &(v, s) in c { if ((a >> v) & 1) as u8 ^ s == 1 { o = true } else { z = true } } z && o }))
}
fn elim(cl: &[Vec<Lit>], v: usize) -> Vec<Vec<Lit>> {
    let mut rest = Vec::new(); let mut a: Vec<Vec<Lit>> = Vec::new();
    for c in cl { if let Some(&(_, s)) = c.iter().find(|l| l.0 == v) {
        a.push(c.iter().filter(|l| l.0 != v).map(|&(u, w)| (u, w ^ s)).collect()); } else { rest.push(c.clone()); } }
    for i in 0..a.len() { for j in (i + 1)..a.len() {
        let mut nc: Vec<Lit> = a[i].clone(); for &(u, w) in &a[j] { nc.push((u, w ^ 1)); }
        nc.sort(); nc.dedup();
        let mut taut = false; for k in 1..nc.len() { if nc[k].0 == nc[k - 1].0 { taut = true; } }
        if !taut { rest.push(nc); }
    }}
    rest
}
const W: usize = (1 << N) / 64 + 1; // monomial columns + rhs bit at index 1<<N
fn row_of(c: &[Lit]) -> [u64; W] {
    let k = c.len(); let mut r = [0u64; W];
    // NAE_k(y) = sum_{j=1}^{k-1} e_j(y);  NAE = 1 is the equation; expand y_i = x_v + s
    for sub in 1u32..(1 << k) {
        let j = sub.count_ones() as usize; if j >= k { continue; }
        // product over chosen literals of (x_v + s): monomial W subset gets coefficient prod_{not in W} s
        let lits: Vec<Lit> = (0..k).filter(|&i| (sub >> i) & 1 == 1).map(|i| c[i]).collect();
        let m = lits.len();
        for w in 0u32..(1 << m) {
            let mut mono = 0usize; let mut coef = 1u8;
            for i in 0..m { if (w >> i) & 1 == 1 { mono |= 1 << lits[i].0 } else { coef &= lits[i].1 } }
            if coef == 1 { r[mono / 64] ^= 1 << (mono % 64); }
        }
    }
    // constant monomial (index 0) moves to rhs: equation sum = 1  ->  nonconst = 1 + const
    let c0 = r[0] & 1; r[0] &= !1;
    let rhs = 1 ^ c0; if rhs == 1 { let b = 1 << N; r[b / 64] ^= 1 << (b % 64); }
    r
}
fn refutes(cl: &[Vec<Lit>]) -> bool {
    let mut basis: Vec<([u64; W], usize)> = Vec::new();
    for c in cl {
        let mut r = row_of(c);
        loop {
            // leading column below rhs
            let mut lead = None;
            for col in (0..(1 << N)).rev() { if (r[col / 64] >> (col % 64)) & 1 == 1 { lead = Some(col); break; } }
            match lead {
                None => { let b = 1 << N; if (r[b / 64] >> (b % 64)) & 1 == 1 { return true; } break; }
                Some(col) => { if let Some(&(br, _)) = basis.iter().find(|x| x.1 == col) { for w in 0..W { r[w] ^= br[w]; } }
                               else { basis.push((r, col)); break; } }
            }
        }
    }
    false
}
fn main() {
    let mut rng = Rng(0xC0FFEE1234567);
    for &m in &[16usize, 18, 20] {
        let mut tot = 0; let mut refu = [0usize; 5]; let mut sizes = [0usize; 5]; let mut ar = [0usize; 5];
        let mut tries = 0;
        while tot < 60 && tries < 200000 {
            tries += 1;
            let cl: Vec<Vec<Lit>> = (0..m).map(|_| { let a = rng.below(N); let mut b = rng.below(N); while b == a { b = rng.below(N) }
                let mut c = rng.below(N); while c == a || c == b { c = rng.below(N) } vec![(a, 0), (b, 0), (c, 0)] }).collect();
            if sat(&cl) { continue; }
            tot += 1;
            let mut cur = cl.clone();
            for e in 0..5 {
                if refutes(&cur) { refu[e] += 1; }
                sizes[e] += cur.len(); ar[e] = ar[e].max(cur.iter().map(|c| c.len()).max().unwrap_or(0));
                if e < 4 { let mut deg = [0usize; N]; for c in &cur { for &(v, _) in c { deg[v] += 1 } }
                    let v = (0..N).max_by_key(|&v| deg[v]).unwrap(); cur = elim(&cur, v);
                    if !sat(&cur) == false { eprintln!("UNSOUND elimination"); } }
            }
        }
        print!("n={} m={} UNSAT={} |", N, m, tot);
        for e in 0..5 { print!("  e={}: refuted {:>2}/{} avg clauses {:>6.1} max arity {}", e, refu[e], tot, sizes[e] as f64 / tot as f64, ar[e]); }
        println!();
    }
}

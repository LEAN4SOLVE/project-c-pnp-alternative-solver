// Weight-capped symmetric-difference closure ("product closure" for pure 3-XOR) vs GF(2) consistency, u128 bitmasks.
// usage: xorclosure n m cap trials seed     (n <= 126)
// Closure(cap): F starts as the signed blocks; add A^B (sign sA*sB) whenever |A^B| <= cap, A != B in F.
// conflict = some set receives both signs.  Sound certificate of unsat (Lean: SonnetPartJ.conflict_energy_bound).
use std::collections::HashMap;
struct Rng(u64);
impl Rng { fn next(&mut self) -> u64 { let mut x = self.0; x ^= x << 13; x ^= x >> 7; x ^= x << 17; self.0 = x; x }
           fn below(&mut self, k: usize) -> usize { (self.next() % k as u64) as usize } }
fn closure(blocks: &[(u128, i8)], cap: u32, limit: usize) -> (bool, usize, bool) {
    let mut f: HashMap<u128, i8> = HashMap::new();
    let mut order: Vec<u128> = vec![]; let mut q: Vec<u128> = vec![];
    for &(m, s) in blocks { match f.get(&m) { Some(&o) => { if o != s { return (true, order.len(), false); } } None => { f.insert(m, s); order.push(m); q.push(m); } } }
    while let Some(x) = q.pop() {
        let sx = f[&x]; let mut i = 0;
        while i < order.len() {
            let y = order[i]; i += 1; if y == x { continue; }
            let z = x ^ y; if z.count_ones() > cap { continue; }
            let sz = sx * f[&y];
            match f.get(&z) { Some(&o) => { if o != sz { return (true, order.len(), false); } } None => { f.insert(z, sz); order.push(z); q.push(z); if order.len() > limit { return (false, order.len(), true); } } }
        }
    }
    (false, order.len(), false)
}
fn gf2_inconsistent(blocks: &[(u128, i8)], n: usize) -> bool {
    let mut rows: Vec<(u128, u8)> = blocks.iter().map(|&(m, s)| (m, if s == -1 { 1 } else { 0 })).collect();
    let mut r = 0;
    for c in 0..n {
        if let Some(p) = (r..rows.len()).find(|&i| rows[i].0 >> c & 1 == 1) {
            rows.swap(r, p);
            let pr = rows[r];
            for i in 0..rows.len() { if i != r && rows[i].0 >> c & 1 == 1 { rows[i].0 ^= pr.0; rows[i].1 ^= pr.1; } }
            r += 1;
        }
    }
    rows[r..].iter().any(|&(_, b)| b == 1)
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let (n, m, cap, trials, seed): (usize, usize, u32, usize, u64) = (a[1].parse().unwrap(), a[2].parse().unwrap(), a[3].parse().unwrap(), a[4].parse().unwrap(), a[5].parse().unwrap());
    let limit: usize = 3_000_000;
    let mut rng = Rng(seed | 1);
    let (mut inc, mut det, mut aborted, mut fsum) = (0, 0, 0, 0usize);
    for _ in 0..trials {
        let mut bl = vec![];
        for _ in 0..m { let mut mk = 0u128; let mut c = 0; while c < 3 { let v = rng.below(n); if mk >> v & 1 == 0 { mk |= 1u128 << v; c += 1; } } bl.push((mk, if rng.below(2) == 0 { 1i8 } else { -1 })); }
        let g = gf2_inconsistent(&bl, n);
        let (c, sz, ab) = closure(&bl, cap, limit);
        if g { inc += 1; } if c { det += 1; } if ab { aborted += 1; } fsum += sz;
        assert!(!c || g, "soundness violated");
    }
    println!("n={} m={} cap={} trials={}: GF2-inconsistent={} closure-conflict={} (rate among inconsistent {:.2}) aborted={} mean|F|={}", n, m, cap, trials, inc, det, if inc > 0 { det as f64 / inc as f64 } else { 0.0 }, aborted, fsum / trials);
}

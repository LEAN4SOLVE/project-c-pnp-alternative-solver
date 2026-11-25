// [Fable] 2026-11-25 UTC — sandbox for §29–§31 of lean/ProjectC.lean.  rustc -O sandbox_fable.rs && ./sandbox_fable
// Experiments: E1 energy = expected violations; E2 rounding success probability vs 1-E; E3 flip gain = 2 x_i F_i;
// E4 descent inequality; E5 stationarity time + Hamming-local-min census of naive stalls; E6 origin-saddle escape rate.
struct Rng(u64);
impl Rng { fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 }
  fn unit(&mut self) -> f64 { (self.next() >> 11) as f64 / (1u64 << 53) as f64 } }
#[derive(Clone)] struct Cl { v: [usize; 3], q: [f64; 3] }
fn gen(n: usize, m: usize, rng: &mut Rng, planted: Option<&[f64]>) -> Vec<Cl> {
  let mut cls = Vec::new();
  while cls.len() < m {
    let v0 = (rng.next() as usize) % n; let mut v1 = (rng.next() as usize) % n; while v1 == v0 { v1 = (rng.next() as usize) % n; }
    let mut v2 = (rng.next() as usize) % n; while v2 == v0 || v2 == v1 { v2 = (rng.next() as usize) % n; }
    let q = [0, 1, 2].map(|_| if rng.next() & 1 == 0 { 1.0 } else { -1.0 });
    let c = Cl { v: [v0, v1, v2], q };
    if let Some(p) = planted { if (0..3).all(|k| c.q[k] * p[c.v[k]] < 0.0) { continue; } }
    cls.push(c);
  }
  cls
}
fn d(q: f64, x: f64) -> f64 { (1.0 - q * x) / 2.0 }
fn ce(c: &Cl, x: &[f64]) -> f64 { (0..3).map(|k| d(c.q[k], x[c.v[k]])).product() }
fn energy(cls: &[Cl], x: &[f64]) -> f64 { cls.iter().map(|c| ce(c, x)).sum() }
fn force(cls: &[Cl], x: &[f64]) -> Vec<f64> {
  let mut f = vec![0.0; x.len()];
  for c in cls { for k in 0..3 { f[c.v[k]] += c.q[k] / 2.0 * d(c.q[(k + 1) % 3], x[c.v[(k + 1) % 3]]) * d(c.q[(k + 2) % 3], x[c.v[(k + 2) % 3]]); } }
  f
}
fn step(cls: &[Cl], x: &[f64], h: f64) -> Vec<f64> { let f = force(cls, x); (0..x.len()).map(|i| (x[i] + h * f[i]).clamp(-1.0, 1.0)).collect() }
fn maxdeg(cls: &[Cl], n: usize) -> f64 { let mut g = vec![0.0f64; n]; for c in cls { for k in 0..3 { g[c.v[k]] += 1.0; } } g.iter().cloned().fold(0.0, f64::max) }
fn vert(bits: usize, n: usize) -> Vec<f64> { (0..n).map(|i| if (bits >> i) & 1 == 1 { 1.0 } else { -1.0 }).collect() }
fn prob(x: &[f64], s: &[f64]) -> f64 { (0..x.len()).map(|i| (1.0 + s[i] * x[i]) / 2.0).product() }
fn main() {
  let mut rng = Rng(0x9E3779B97F4A7C15);
  // E1 + E2
  let (n, m) = (14usize, 56usize);
  let mut maxdiff = 0.0f64; let mut minslack = f64::MAX; let mut tight = f64::MAX;
  for _ in 0..20 {
    let p: Vec<f64> = (0..n).map(|_| if rng.next() & 1 == 0 { 1.0 } else { -1.0 }).collect();
    let cls = gen(n, m, &mut rng, Some(&p));
    let mut x: Vec<f64> = (0..n).map(|_| 2.0 * rng.unit() - 1.0).collect();
    for rep in 0..3 {
      let e = energy(&cls, &x); let (mut ex, mut ps) = (0.0, 0.0);
      for b in 0..(1usize << n) { let s = vert(b, n); let w = prob(&x, &s); let viol = energy(&cls, &s); ex += w * viol; if viol < 0.5 { ps += w; } }
      maxdiff = maxdiff.max((e - ex).abs()); minslack = minslack.min(ps - (1.0 - e)); if e < 1.0 { tight = tight.min(ps - (1.0 - e)); }
      let h = 2.0 / maxdeg(&cls, n); for _ in 0..(40 * (rep + 1)) { x = step(&cls, &x, h); }
    }
  }
  println!("E1 max |E(x) - sum_sigma P(sigma)*viol(sigma)| over 60 points (N=14,M=56): {:.3e}", maxdiff);
  println!("E2 min over points of [P(success) - (1 - E(x))]: {:.4}  (>= 0 predicted); min when E<1: {:.4}", minslack, tight);
  // E3
  let (n, m) = (200usize, 853usize); let cls = gen(n, m, &mut rng, None); let mut bad = 0;
  for _ in 0..200 { let x: Vec<f64> = (0..n).map(|_| if rng.next() & 1 == 0 { 1.0 } else { -1.0 }).collect();
    let f = force(&cls, &x); let e0 = energy(&cls, &x); let i = (rng.next() as usize) % n; let mut y = x.clone(); y[i] = -y[i];
    if ((energy(&cls, &y) - e0) - 2.0 * x[i] * f[i]).abs() > 1e-9 { bad += 1; } }
  println!("E3 flip gain == 2*x_i*F_i at 200 random vertices (N=200): mismatches = {}", bad);
  // E4 + E5
  println!("E4/E5 naive flow, alpha=4.267 planted, h=2/D: N | descent violations | steps to |dx|^2<1e-6 | bound 2hM/eps | E_stall | viol(rounded)/M | frac stalls Hamming-1 local min");
  for &n in &[50usize, 100, 200, 400, 800] {
    let m = n * 4267 / 1000; let (mut viol_cnt, mut steps_sum, mut est, mut vr, mut lm, trials) = (0usize, 0usize, 0.0, 0.0, 0usize, 20usize);
    let mut hh = 0.0;
    for _ in 0..trials {
      let p: Vec<f64> = (0..n).map(|_| if rng.next() & 1 == 0 { 1.0 } else { -1.0 }).collect();
      let cls = gen(n, m, &mut rng, Some(&p)); let h = 2.0 / maxdeg(&cls, n); hh = h;
      let mut x: Vec<f64> = (0..n).map(|_| 2.0 * rng.unit() - 1.0).collect(); let mut t = 0usize;
      loop { let y = step(&cls, &x, h); let dx2: f64 = (0..n).map(|i| (y[i] - x[i]).powi(2)).sum();
        if dx2 > 2.0 * h * (energy(&cls, &x) - energy(&cls, &y)) + 1e-9 { viol_cnt += 1; }
        x = y; t += 1; if dx2 < 1e-6 || t > 200000 { break; } }
      steps_sum += t; est += energy(&cls, &x);
      let r: Vec<f64> = x.iter().map(|&v| if v > 0.0 { 1.0 } else { -1.0 }).collect(); let e0 = energy(&cls, &r); vr += e0 / m as f64;
      let f = force(&cls, &r); if (0..n).all(|i| r[i] * f[i] >= -1e-12) { lm += 1; }
    }
    println!("  {:4} | {} | {:7.0} | {:9.0} | {:6.2} | {:.4} | {:.2}", n, viol_cnt, steps_sum as f64 / trials as f64, 2.0 * hh * m as f64 / 1e-6, est / trials as f64, vr / trials as f64, lm as f64 / trials as f64);
  }
  // E4b: sharpness — larger steps break monotonicity
  let n = 200; let m = 853; let cls = gen(n, m, &mut rng, None); let dmax = maxdeg(&cls, n);
  for &mult in &[2.0f64, 8.0, 32.0, 128.0] { let h = mult / dmax; let mut x: Vec<f64> = (0..n).map(|_| 2.0 * rng.unit() - 1.0).collect(); let mut up = 0;
    for _ in 0..2000 { let y = step(&cls, &x, h); if energy(&cls, &y) > energy(&cls, &x) + 1e-12 { up += 1; } x = y; }
    println!("E4b h = {}/D: energy increased in {} of 2000 steps", mult, up); }
  // E6 origin saddle: top eigenvalue of J_ij = -(1/8) sum_{m, k!=l, v_k=i, v_l=j} q_k q_l  vs  sqrt(6 alpha)/8, and escape time
  println!("E6 origin saddle: N | lambda_max(J) | sqrt(6*alpha)/4 | steps to leave |x|_inf>0.5 from eps=1e-3,1e-6,1e-9 (h=0.05) | predicted ln(0.5/eps)/(h*lambda)");
  for &n in &[100usize, 400, 1600, 6400] {
    let m = n * 4267 / 1000; let cls = gen(n, m, &mut rng, None);
    let mul = |v: &[f64]| -> Vec<f64> { let mut o = vec![0.0; n]; for c in &cls { for k in 0..3 { for l in 0..3 { if k != l { o[c.v[k]] -= c.q[k] * c.q[l] / 8.0 * v[c.v[l]]; } } } } o };
    let mut v: Vec<f64> = (0..n).map(|_| rng.unit() - 0.5).collect(); let mut lam = 0.0;
    for _ in 0..400 { let w = mul(&v); let w: Vec<f64> = (0..n).map(|i| w[i] + 2.0 * v[i]).collect(); let nr = w.iter().map(|a| a * a).sum::<f64>().sqrt(); lam = nr / v.iter().map(|a| a * a).sum::<f64>().sqrt() - 2.0; v = w.iter().map(|a| a / nr).collect(); }
    let mut out = String::new(); let h = 0.05;
    for &eps in &[1e-3f64, 1e-6, 1e-9] { let mut x: Vec<f64> = (0..n).map(|_| eps * (2.0 * rng.unit() - 1.0)).collect(); let mut t = 0;
      while x.iter().fold(0.0f64, |a, b| a.max(b.abs())) < 0.5 && t < 100000 { x = step(&cls, &x, h); t += 1; }
      out += &format!("{} ({:.0})  ", t, (0.5 / eps).ln() / (h * lam)); }
    println!("  {:5} | {:.4} | {:.4} | {}", n, lam, (6.0 * 4.267f64).sqrt() / 4.0, out);
  }
  // E6b balanced (NAE-twin) instances: every clause comes with its all-signs-flipped twin, so the origin IS a rest point (Lean: origin_force_free_iff_balanced)
  println!("E6b balanced twin instances (pairs = 1.5 N): N | lambda_max(J) | steps to |x|_inf>0.5 from eps=1e-3,1e-6,1e-9,1e-12 (h=0.05) | predicted ln(0.5/eps)/(h*lambda)");
  for &n in &[100usize, 400, 1600, 6400] {
    let base = gen(n, n * 3 / 2, &mut rng, None); let mut cls = base.clone();
    for c in &base { cls.push(Cl { v: c.v, q: [-c.q[0], -c.q[1], -c.q[2]] }); }
    let f0 = force(&cls, &vec![0.0; n]); let f0max = f0.iter().fold(0.0f64, |a, b| a.max(b.abs()));
    let mul = |v: &[f64]| -> Vec<f64> { let mut o = vec![0.0; n]; for c in &cls { for k in 0..3 { for l in 0..3 { if k != l { o[c.v[k]] -= c.q[k] * c.q[l] / 8.0 * v[c.v[l]]; } } } } o };
    let mut v: Vec<f64> = (0..n).map(|_| rng.unit() - 0.5).collect(); let mut lam = 0.0;
    for _ in 0..600 { let w = mul(&v); let w: Vec<f64> = (0..n).map(|i| w[i] + 3.0 * v[i]).collect(); let nr = w.iter().map(|a| a * a).sum::<f64>().sqrt(); lam = nr / v.iter().map(|a| a * a).sum::<f64>().sqrt() - 3.0; v = w.iter().map(|a| a / nr).collect(); }
    let mut out = String::new(); let h = 0.05;
    for &eps in &[1e-3f64, 1e-6, 1e-9, 1e-12] { let mut x: Vec<f64> = (0..n).map(|_| eps * (2.0 * rng.unit() - 1.0)).collect(); let mut t = 0;
      while x.iter().fold(0.0f64, |a, b| a.max(b.abs())) < 0.5 && t < 200000 { x = step(&cls, &x, h); t += 1; }
      out += &format!("{} ({:.0})  ", t, (0.5 / eps).ln() / (h * lam)); }
    println!("  {:5} | |F(0)|max={:.1e} | {:.4} | {}", n, f0max, lam, out);
  }
}

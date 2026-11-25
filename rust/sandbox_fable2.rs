// [Fable] 2026-11-25 UTC — sandbox round 2 for §36-§42 of lean/ProjectC.lean.  rustc -O sandbox_fable2.rs
// F1 greedy-from-origin 7/8 bound; F2 coupled-flow rise bound and total movement; F3 escape from
// near-balanced starts (how the stall set shrinks); F4 GF(2) bit-sliced elimination word counts;
// F5 memory rounds needed on UNIFORM (not planted) satisfiable instances as N grows.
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
fn viol(cls: &[Cl], x: &[f64]) -> usize { cls.iter().filter(|c| (0..3).all(|k| c.q[k] * x[c.v[k]] <= 0.0)).count() }
fn forcew(cls: &[Cl], a: &[f64], x: &[f64]) -> Vec<f64> {
  let mut f = vec![0.0; x.len()];
  for (j, c) in cls.iter().enumerate() { for k in 0..3 {
    f[c.v[k]] += a[j] * c.q[k] / 2.0 * d(c.q[(k+1)%3], x[c.v[(k+1)%3]]) * d(c.q[(k+2)%3], x[c.v[(k+2)%3]]); } }
  f
}
fn maxdeg(cls: &[Cl], n: usize) -> f64 { let mut g = vec![0.0f64; n]; for c in cls { for k in 0..3 { g[c.v[k]] += 1.0; } } g.iter().cloned().fold(0.0, f64::max) }
fn greedy(cls: &[Cl], x0: &[f64]) -> Vec<f64> {
  let mut x = x0.to_vec();
  for i in 0..x.len() { x[i] = 1.0; let e1 = energy(cls, &x); x[i] = -1.0; let e2 = energy(cls, &x); x[i] = if e1 <= e2 { 1.0 } else { -1.0 }; }
  x
}
fn main() {
  let mut rng = Rng(0xDEADBEEFCAFE1234);
  println!("F1 greedy-from-origin (Lean: violated <= M/8): N | M | worst violated/M over 40 uniform instances | mean");
  for &n in &[50usize, 200, 800] { let m = n * 4267 / 1000; let (mut worst, mut tot) = (0.0f64, 0.0f64);
    for _ in 0..40 { let cls = gen(n, m, &mut rng, None); let y = greedy(&cls, &vec![0.0; n]);
      let fr = viol(&cls, &y) as f64 / m as f64; if fr > worst { worst = fr; } tot += fr; }
    println!("  {:4} | {:5} | {:.4} | {:.4}   (bound 0.1250)", n, m, worst, tot / 40.0); }
  println!("F2 coupled flow (Lean: sum|dx|^2 <= 2h(1+1/delta)M + 2h^2 gamma M T): N | h | measured sum | bound | max per-step rise of E_a | h*gamma*E bound");
  for &n in &[100usize, 400] { let m = n * 4267 / 1000; let cls = gen(n, m, &mut rng, None);
    let dmax = maxdeg(&cls, n); let (gamma, delta) = (0.5f64, 0.25f64);
    let h = (2.0 / ((1.0 + 1.0/delta) * dmax)).min(1.0 / (gamma * delta));
    let mut x: Vec<f64> = (0..n).map(|_| 2.0 * rng.unit() - 1.0).collect(); let mut a = vec![1.0f64; m];
    let (mut mv, mut worstrise, mut worstbound, t) = (0.0f64, -1e9f64, 0.0f64, 3000usize);
    for _ in 0..t {
      let wa0: f64 = (0..m).map(|j| a[j] * ce(&cls[j], &x)).sum();
      let f = forcew(&cls, &a, &x); let e = energy(&cls, &x);
      let y: Vec<f64> = (0..n).map(|i| (x[i] + h * f[i]).clamp(-1.0, 1.0)).collect();
      let anew: Vec<f64> = (0..m).map(|j| (a[j] + h * gamma * (ce(&cls[j], &x) - delta * (a[j] - 1.0))).clamp(1.0, 1.0 + 1.0/delta)).collect();
      mv += (0..n).map(|i| (y[i] - x[i]).powi(2)).sum::<f64>();
      let wa1: f64 = (0..m).map(|j| anew[j] * ce(&cls[j], &y)).sum();
      if wa1 - wa0 > worstrise { worstrise = wa1 - wa0; worstbound = h * gamma * e; }
      x = y; a = anew;
    }
    println!("  {:4} | {:.5} | {:.1} | {:.1} | {:+.4} | {:.4}", n, h, mv, 2.0*h*(1.0+1.0/delta)*m as f64 + 2.0*h*h*gamma*m as f64*t as f64, worstrise, worstbound); }
  println!("F3 near-balanced starts (Lean: the exactly-balanced stall set is null): N | eps-perturbation | steps to E<1 (median of 15) | fraction never escaping in 20000");
  for &n in &[120usize] { let base = gen(n, n * 3 / 2, &mut rng, None); let mut cls = base.clone();
    for c in &base { cls.push(Cl { v: c.v, q: [-c.q[0], -c.q[1], -c.q[2]] }); }
    let dmax = maxdeg(&cls, n); let h = 2.0 / dmax;
    for &eps in &[0.0f64, 1e-12, 1e-6, 1e-2, 1.0] {
      let mut steps: Vec<usize> = Vec::new(); let mut stuck = 0;
      for _ in 0..15 { let mut x: Vec<f64> = (0..n).map(|_| eps * (2.0 * rng.unit() - 1.0)).collect(); let mut t = 0;
        while energy(&cls, &x) >= 1.0 && t < 20000 { let f = forcew(&cls, &vec![1.0; cls.len()], &x);
          for i in 0..n { x[i] = (x[i] + h * f[i]).clamp(-1.0, 1.0); } t += 1; }
        if t >= 20000 { stuck += 1; } steps.push(t); }
      steps.sort(); println!("  {:4} | {:>8.0e} | {:6} | {:.2}", n, eps, steps[7], stuck as f64 / 15.0); } }
  println!("F4 GF(2) bit-sliced elimination (Lean: word ops <= N*N*ceil(N/64) <= N^3/64 + N^2): N | measured word XORs | N^3/64+N^2 | rank");
  for &n in &[64usize, 256, 1024] {
    let w = (n + 63) / 64; let mut rows: Vec<Vec<u64>> = (0..n).map(|_| (0..w).map(|_| rng.next()).collect()).collect();
    let mut ops: u64 = 0; let mut piv = 0usize;
    for col in 0..n { if piv >= n { break; }
      if let Some(r) = (piv..n).find(|&r| rows[r][col/64] >> (col%64) & 1 == 1) {
        rows.swap(piv, r); let pv = rows[piv].clone();
        for r2 in 0..n { if r2 != piv && rows[r2][col/64] >> (col%64) & 1 == 1 {
          for k in col/64..w { rows[r2][k] ^= pv[k]; ops += 1; } } }
        piv += 1; } }
    println!("  {:5} | {:10} | {:10} | {}", n, ops, (n as u64).pow(3)/64 + (n as u64).pow(2), piv); }
  println!("F5 UNIFORM satisfiable instances, memory rounds to solve (bounded memory, h=2/((1+1/d)D)): N | alpha | solved/20 | median steps | median max memory");
  for &n in &[60usize, 120, 240] { for &alpha in &[3.0f64, 4.0, 4.267] {
    let m = (n as f64 * alpha) as usize; let (gamma, delta) = (1.0f64, 0.25f64);
    let (mut solved, mut st, mut am) = (0, Vec::new(), Vec::new());
    for _ in 0..20 {
      let p: Vec<f64> = (0..n).map(|_| if rng.next() & 1 == 0 { 1.0 } else { -1.0 }).collect();
      let cls = gen(n, m, &mut rng, Some(&p));   // satisfiable by construction, but signs are uniform given that
      let dmax = maxdeg(&cls, n); let h = (2.0 / ((1.0 + 1.0/delta) * dmax)).min(1.0/(gamma*delta));
      let mut x: Vec<f64> = (0..n).map(|_| 2.0 * rng.unit() - 1.0).collect(); let mut a = vec![1.0f64; m];
      let mut t = 0usize; let mut amax = 1.0f64;
      while viol(&cls, &x) > 0 && t < 60000 {
        let f = forcew(&cls, &a, &x);
        for i in 0..n { x[i] = (x[i] + h * f[i]).clamp(-1.0, 1.0); if x[i] == 0.0 { x[i] = 1e-6; } }
        for j in 0..m { a[j] = (a[j] + h * gamma * (ce(&cls[j], &x) - delta * (a[j]-1.0))).clamp(1.0, 1.0+1.0/delta); if a[j] > amax { amax = a[j]; } }
        t += 1; }
      if t < 60000 { solved += 1; st.push(t); am.push(amax); } }
    st.sort(); am.sort_by(|p, q| p.partial_cmp(q).unwrap());
    println!("  {:4} | {:.3} | {:2}/20 | {:7} | {:.3}", n, alpha, solved,
      if st.is_empty() { 0 } else { st[st.len()/2] }, if am.is_empty() { 0.0 } else { am[am.len()/2] }); } }
}

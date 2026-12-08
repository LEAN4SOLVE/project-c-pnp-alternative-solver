// ctrl.rs - Fable 2026-12-08.  THE CONTROL for fit.rs: a genuinely linear method, measured with
// black_box so the optimizer cannot delete the work (the first attempt WAS deleted - every time
// read 0.000000s - and that run is discarded as a measurement failure, not reported as a result).
use std::hint::black_box;
fn ctr(n:usize)->u128{ if n<2 {return 1u128<<n;} let mut s=[1u128;4];
  for _ in 2..n { let mut t=[0u128;4];
    for p in 0..2usize { for c in 0..2usize { let v=s[p*2+c]; if v==0 {continue;}
      for q in 0..2usize { if q==c&&c==p {continue;} t[c*2+q]=t[c*2+q].wrapping_add(v); } } }
    s=t; } s.iter().fold(0u128,|a,&b|a.wrapping_add(b)) }
fn fit(xs:&[f64],ys:&[f64])->f64{ let n=xs.len() as f64;
  let (mut sx,mut sy,mut sxy,mut sxx)=(0.0,0.0,0.0,0.0);
  for i in 0..xs.len(){ let x=xs[i].log2(); let y=ys[i].log2(); sx+=x; sy+=y; sxy+=x*y; sxx+=x*x; }
  (n*sxy-sx*sy)/(n*sxx-sx*sx) }
fn main(){
  let bn:Vec<usize>=vec![250_000,500_000,1_000_000,2_000_000,4_000_000,8_000_000,16_000_000,32_000_000];
  let mut bx=Vec::new(); let mut bt=Vec::new();
  for &n in &bn {
    let mut best=f64::MAX;
    for _ in 0..3 { let t0=std::time::Instant::now(); let r=ctr(black_box(n)); black_box(r);
      let e=t0.elapsed().as_secs_f64(); if e<best {best=e;} }
    bx.push(n as f64); bt.push(best);
    println!("n={:10}  t={:.6}s  (best of 3)", n, best);
  }
  println!("GLOBAL power-law fit, constant base c = 2 : c_time = {:.4}", fit(&bx,&bt));
  println!("-- SLIDING 4-point windows: FLAT means polynomial --");
  for w in 0..=(bn.len()-4){ println!("   window n={:10}..{:10}:  c_time = {:7.4}", bn[w], bn[w+3], fit(&bx[w..w+4],&bt[w..w+4])); }
  println!("-- doubling ratios K = T(2n)/T(n), and the §244 exponent --");
  for i in 1..bn.len(){ let k=bt[i]/bt[i-1];
    println!("   T({:10})/T({:10}): K={:7.4}  log_c K = {:7.4}   (§244 bound c = log_c K + 1 = {:.4})",
      bn[i],bn[i-1],k,k.log2(),k.log2()+1.0); }
}

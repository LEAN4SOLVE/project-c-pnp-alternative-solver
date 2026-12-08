// fit.rs - Fable 2026-12-08.  THE DECISIVE DIAGNOSTIC for ProjectC §244.
// A least-squares power-law fit T ~ a * n^c over a BOUNDED window of n always returns a finite c,
// even when the data are exponential.  The ratio's TREND is the global quantity; the fit is local.
// So we compute, for the same data: (1) the global fitted c, (2) the fitted c on each sliding
// window, and (3) the doubling ratio.  A polynomial method has a flat windowed c and a flat ratio.
// An exponential method has a RISING windowed c and a RISING ratio while still admitting a
// perfectly respectable near-quadratic global fit over any short window.
// Constant base c = 2 throughout: log_c = log2.
struct Rng(u64);
impl Rng { fn next(&mut self) -> u64 { let mut x=self.0; x^=x<<13; x^=x>>7; x^=x<<17; self.0=x; x }
           fn below(&mut self,k:u64)->u64{ self.next()%k } }
#[derive(Clone,Copy)] struct Cl{v:[u32;3],s:[bool;3]}
fn gen(n:u32,m:u32,r:&mut Rng)->Vec<Cl>{ let mut o=Vec::new();
  while o.len()<m as usize { let a=r.below(n as u64) as u32; let b=r.below(n as u64) as u32; let c=r.below(n as u64) as u32;
    if a==b||b==c||a==c {continue;} o.push(Cl{v:[a,b,c],s:[r.next()&1==1,r.next()&1==1,r.next()&1==1]}); } o }
fn lit(cl:&Cl,j:usize,a:&[i8])->i8{ let x=a[cl.v[j] as usize]; if x<0 {-1} else {(x as u8 ^ cl.s[j] as u8) as i8} }
fn prop(cls:&[Cl],a:&mut Vec<i8>)->bool{ loop{ let mut ch=false;
  for cl in cls { let l=[lit(cl,0,a),lit(cl,1,a),lit(cl,2,a)];
    let k:Vec<i8>=l.iter().cloned().filter(|&x|x>=0).collect();
    if k.len()==3 { if k[0]==k[1]&&k[1]==k[2] {return false;} }
    else if k.len()==2 && k[0]==k[1] { let j=(0..3).find(|&j|l[j]<0).unwrap();
      let want=((1-k[0]) as u8 ^ cl.s[j] as u8) as i8; let s=cl.v[j] as usize;
      if a[s]<0 {a[s]=want; ch=true;} else if a[s]!=want {return false;} } }
  if !ch {return true;} } }
fn go(cls:&[Cl],a:&mut Vec<i8>,d:&mut u64)->bool{ if !prop(cls,a){return false;}
  match a.iter().position(|&x|x<0){ None=>true, Some(i)=>{ *d+=1;
    for v in [0i8,1i8]{ let sv=a.clone(); a[i]=v; if go(cls,a,d){return true;} *a=sv; } false } } }
// least-squares fit of log_c T = log_c a + c * log_c n, constant base c = 2
fn fit(xs:&[f64],ys:&[f64])->f64{ let n=xs.len() as f64;
  let (mut sx,mut sy,mut sxy,mut sxx)=(0.0,0.0,0.0,0.0);
  for i in 0..xs.len(){ let x=xs[i].log2(); let y=ys[i].log2(); sx+=x; sy+=y; sxy+=x*y; sxx+=x*x; }
  (n*sxy-sx*sy)/(n*sxx-sx*sx) }
fn main(){
  // ---- method A: DPLL on random NAE-3SAT at r = 2.1 (expected exponential) ----
  let ns:Vec<u32>=(0..13).map(|i|12+i*3).collect(); // 12..48
  let mut xs=Vec::new(); let mut ts=Vec::new(); let mut ds=Vec::new();
  for &n in &ns { let m=((n as f64)*2.1).round() as u32;
    let mut r=Rng(0x1234_5678_9ABC_DEF1 ^ n as u64); let mut tot=0.0; let mut dec=0u64; let reps=24;
    for _ in 0..reps { let cls=gen(n,m,&mut r); let mut a:Vec<i8>=vec![-1;n as usize]; let mut d=0u64;
      let t0=std::time::Instant::now(); let _=go(&cls,&mut a,&mut d); tot+=t0.elapsed().as_secs_f64(); dec+=d; }
    xs.push(n as f64); ts.push(tot/reps as f64); ds.push((dec as f64/reps as f64).max(1.0)); }
  println!("=== METHOD A: DPLL on random NAE-3SAT, r = 2.1 ===");
  for i in 0..ns.len(){ println!("n={:3}  t={:.8}s  decisions={:9.1}", ns[i], ts[i], ds[i]); }
  println!("GLOBAL power-law fit over n=12..48 : c_time = {:.3}   c_decisions = {:.3}", fit(&xs,&ts), fit(&xs,&ds));
  println!("-- SLIDING 5-point windows: is the fitted exponent FLAT or RISING? --");
  for w in 0..=(ns.len()-5){ let cx=&xs[w..w+5]; let ct=&ts[w..w+5]; let cd=&ds[w..w+5];
    println!("   window n={:3}..{:3}:  c_time = {:6.3}   c_decisions = {:6.3}", ns[w], ns[w+4], fit(cx,ct), fit(cx,cd)); }
  println!("-- doubling ratios K = T(2n)/T(n) --");
  for &(a,b) in &[(12u32,24u32),(15,30),(18,36),(21,42),(24,48)] {
    let g=|q:u32| ns.iter().position(|&z|z==q).map(|i|(ts[i],ds[i]));
    if let (Some((t1,d1)),Some((t2,d2)))=(g(a),g(b)) {
      println!("   T({:2})/T({:2}): K_time={:9.3}  K_dec={:9.3}   log_c K = {:.3}", b,a,t2/t1,d2/d1,(t2/t1).log2()); } }
  // ---- method B: linear transfer-matrix count (expected polynomial) ----
  fn ctr(n:usize)->u128{ if n<2 {return 1u128<<n;} let mut s=[1u128;4];
    for _ in 2..n { let mut t=[0u128;4];
      for p in 0..2usize { for c in 0..2usize { let v=s[p*2+c]; if v==0 {continue;}
        for q in 0..2usize { if q==c&&c==p {continue;} t[c*2+q]=t[c*2+q].wrapping_add(v); } } }
      s=t; } s.iter().fold(0u128,|a,&b|a.wrapping_add(b)) }
  let bn:Vec<usize>=vec![100_000,200_000,400_000,800_000,1_600_000,3_200_000,6_400_000];
  let mut bx=Vec::new(); let mut bt=Vec::new();
  for &n in &bn { let t0=std::time::Instant::now(); let _=ctr(n); let e=t0.elapsed().as_secs_f64();
    bx.push(n as f64); bt.push(e.max(1e-9)); }
  println!();
  println!("=== METHOD B: linear transfer-matrix exact count ===");
  for i in 0..bn.len(){ println!("n={:9}  t={:.6}s", bn[i], bt[i]); }
  println!("GLOBAL power-law fit : c_time = {:.3}", fit(&bx,&bt));
  println!("-- SLIDING 4-point windows --");
  for w in 0..=(bn.len()-4){ println!("   window n={:9}..{:9}:  c_time = {:6.3}", bn[w], bn[w+3], fit(&bx[w..w+4],&bt[w..w+4])); }
  println!("-- doubling ratios --");
  for i in 1..bn.len(){ println!("   T({:9})/T({:9}): K={:7.3}  log_c K = {:.3}", bn[i],bn[i-1],bt[i]/bt[i-1],(bt[i]/bt[i-1]).log2()); }
}

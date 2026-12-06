// Fable 2026-12-06: EXACT RATIONAL certificate that the Goemans-Williamson SDP value of sdpW
// is at least 30 = 2k, so the PSD relaxation does NOT refute an instance that IS unsatisfiable.
// Strategy: find integer vectors b_u in Z^R with |b_u|^2 = M^2 for ALL u (so b_u/M is a RATIONAL
// unit vector), minimising sum over the 45 pair-graph edges of b_u . b_v.
// Objective = sum_E (1 - b_u.b_v/M^2)/2 >= 30  <=>  sum_E b_u.b_v <= -15*M^2.
const R: usize = 12;
fn dot(a:&[i64;R], b:&[i64;R])->i64{ (0..R).map(|i|a[i]*b[i]).sum() }
struct Rng(u64);
impl Rng{ fn u(&mut self)->u64{let mut x=self.0;x^=x<<13;x^=x>>7;x^=x<<17;self.0=x;x}
  fn f(&mut self)->f64{(self.u()>>11) as f64/((1u64<<53) as f64)}
  fn g(&mut self)->f64{let a=self.f().max(1e-12);let b=self.f();
    (-2.0*a.ln()).sqrt()*(2.0*std::f64::consts::PI*b).cos()} }
// make an integer vector with |v|^2 == m2 exactly, as close as possible to direction d
fn snap(d:&[f64;R], m2:i64, rng:&mut Rng)->Option<[i64;R]>{
    let nn=(d.iter().map(|x|x*x).sum::<f64>()).sqrt().max(1e-12);
    let m=(m2 as f64).sqrt();
    let mut v=[0i64;R];
    for i in 0..R { v[i]=(d[i]/nn*m).round() as i64; }
    for _pass in 0..4000 {
        let cur:i64=(0..R).map(|i|v[i]*v[i]).sum();
        let def=m2-cur;
        if def==0 { return Some(v) }
        // adjust one coordinate: delta norm = 2*t*v_i + t^2 = def
        let mut best:Option<(usize,i64,f64)>=None;
        for i in 0..R { for t in -400i64..=400 {
            if t==0 {continue}
            if 2*t*v[i]+t*t==def {
                let cost=((v[i]+t) as f64 - d[i]/nn*m).abs();
                if best.is_none()||cost<best.unwrap().2 { best=Some((i,t,cost)) } } } }
        if let Some((i,t,_))=best { v[i]+=t; continue }
        // nudge a random coordinate and retry
        let i=(rng.u()%R as u64) as usize;
        v[i]+= if def>0 {1} else {-1};
    }
    None
}
fn main(){
  let cl:[[usize;3];15]=[[0,5,10],[6,5,8],[2,1,4],[9,2,7],[4,7,11],[1,0,6],[3,2,0],[3,6,9],
     [7,0,8],[8,11,1],[9,8,4],[3,4,5],[10,7,1],[9,10,11],[5,9,1]];
  let n=12usize;
  let mut edges:Vec<(usize,usize)>=Vec::new();
  for c in cl.iter(){ for &(i,j) in [(0,1),(0,2),(1,2)].iter(){
      let (u,v)=(c[i].min(c[j]),c[i].max(c[j]));
      if !edges.contains(&(u,v)) { edges.push((u,v)) } } }
  println!("sdpW: n={n} k=15 distinct pair-graph edges={}  ceiling 2k=30", edges.len());
  let mut adj=vec![Vec::new();n];
  for &(u,v) in &edges { adj[u].push(v); adj[v].push(u); }
  let mut rng=Rng(0xBEEF5DCE27);
  let mut best_val=f64::NEG_INFINITY; let mut best:Option<(i64,Vec<[i64;R]>)>=None;
  for &m in [60i64, 210, 840, 2520, 27720].iter() {
    let m2=m*m;
    for _restart in 0..40 {
      // float warm start by mean-field
      let mut f=vec![[0.0f64;R];n];
      for u in 0..n { let mut s=0.0; for d in 0..R { f[u][d]=rng.g(); s+=f[u][d]*f[u][d]; }
                      let s=s.sqrt(); for d in 0..R { f[u][d]/=s; } }
      for _it in 0..400 { for u in 0..n {
        let mut g=[0.0f64;R];
        for &v in &adj[u] { for d in 0..R { g[d]-=f[v][d] } }
        let nn=(g.iter().map(|x|x*x).sum::<f64>()).sqrt();
        if nn>1e-14 { for d in 0..R { f[u][d]=g[d]/nn } } } }
      // snap to the integer sphere of radius m
      let mut b:Vec<[i64;R]>=Vec::new(); let mut ok=true;
      for u in 0..n { match snap(&f[u],m2,&mut rng){ Some(v)=>b.push(v), None=>{ok=false;break} } }
      if !ok {continue}
      // integer local search: replace b_u by the snap of -sum_{v~u} b_v
      for _it in 0..600 { let mut ch=false;
        for u in 0..n {
          let mut g=[0.0f64;R];
          for &v in &adj[u] { for d in 0..R { g[d]-= b[v][d] as f64 } }
          if let Some(nv)=snap(&g,m2,&mut rng) {
            let oldc:i64=adj[u].iter().map(|&v|dot(&b[u],&b[v])).sum();
            let newc:i64=adj[u].iter().map(|&v|dot(&nv,&b[v])).sum();
            if newc<oldc { b[u]=nv; ch=true } } }
        if !ch {break} }
      // exact integer evaluation
      let s:i64=edges.iter().map(|&(u,v)|dot(&b[u],&b[v])).sum();
      // objective = (|E| - s/m2)/2
      let val=(edges.len() as f64 - s as f64/m2 as f64)/2.0;
      if val>best_val { best_val=val; best=Some((m,b.clone()));
        if s <= -15*m2 {
          println!("\n*** EXACT CERTIFICATE FOUND  m={m}  m^2={m2}");
          println!("    sum over edges of b_u.b_v = {s}   need <= {}", -15*m2);
          println!("    objective = ({} - {}/{})/2 = exactly {}/{}  = {:.9}",
                   edges.len(), s, m2, (edges.len() as i64)*m2 - s, 2*m2, val);
          for u in 0..n { println!("    b_{u:<2} = {:?}", b[u]); }
          println!("    all norms = m^2: {}", (0..n).all(|u|dot(&b[u],&b[u])==m2));
          return } } }
    println!("  m={m:<6} best objective so far {:.9} (need >= 30)", best_val);
  }
  if let Some((m,b))=best { let m2=m*m;
    let s:i64=edges.iter().map(|&(u,v)|dot(&b[u],&b[v])).sum();
    println!("\nBEST (not reaching 30): m={m} s={s} objective {:.9}", (edges.len() as f64 - s as f64/m2 as f64)/2.0); }
}

// Fable 2026-12-05: Codex V-010's class — LINEAR NAE instances with every variable in exactly 4
// clauses (he states this restricted class is already NP-complete).  Does depth-3 probing refute
// every unsatisfiable one?  Ground truth exhaustive.
type Sig=Vec<Option<bool>>;
struct R(u64);
impl R{ fn u(&mut self)->u64{let mut x=self.0;x^=x<<13;x^=x>>7;x^=x<<17;self.0=x;x}
  fn b(&mut self,n:usize)->usize{(self.u()%n as u64) as usize} }
fn propagate(h:&Vec<[usize;3]>, s:&mut Sig)->bool{
  loop{ let mut ch=false;
    for c in h.iter(){ let d=[s[c[0]],s[c[1]],s[c[2]]];
      let kn:Vec<bool>=d.iter().filter_map(|x|*x).collect();
      if kn.len()==3 { if kn[0]==kn[1]&&kn[1]==kn[2]{return true} }
      else if kn.len()==2 && kn[0]==kn[1] {
        let fi=(0..3).find(|&i|d[i].is_none()).unwrap(); s[c[fi]]=Some(!kn[0]); ch=true } }
    if !ch {return false} } }
fn analyze(h:&Vec<[usize;3]>, s0:&Sig, nv:usize, d:usize)->bool{
  let mut s=s0.clone();
  if propagate(h,&mut s){return true}
  if d==0 {return false}
  loop{ let mut pr=false;
    for v in 0..nv { if s[v].is_some(){continue}
      let f={let mut u=s.clone(); u[v]=Some(false); analyze(h,&u,nv,d-1)};
      let t={let mut u=s.clone(); u[v]=Some(true);  analyze(h,&u,nv,d-1)};
      if f&&t {return true}
      if f { s[v]=Some(true);  if propagate(h,&mut s){return true} pr=true; break }
      if t { s[v]=Some(false); if propagate(h,&mut s){return true} pr=true; break } }
    if !pr {return false} } }
fn unsat_ex(h:&Vec<[usize;3]>, n:usize)->bool{
  let k=h.len(); let mut inc=vec![Vec::new();n];
  for (t,c) in h.iter().enumerate(){ for &v in c.iter(){ inc[v].push(t) } }
  let mut a=vec![false;n];
  let f=|a:&Vec<bool>,c:&[usize;3]| (a[c[0]]!=a[c[1]]) as i64+(a[c[0]]!=a[c[2]]) as i64+(a[c[1]]!=a[c[2]]) as i64;
  let mut cur:i64=h.iter().map(|c|f(&a,c)).sum(); let mut best=cur;
  for s in 1..(1u64<<(n-1)) { let v=s.trailing_zeros() as usize; let mut d=0i64;
    for &t in &inc[v]{ let c=h[t]; let b0=f(&a,&c); a[v]=!a[v]; let b1=f(&a,&c); a[v]=!a[v]; d+=b1-b0 }
    cur+=d; a[v]=!a[v]; if cur>best{best=cur} }
  best < 2*k as i64 }
// random LINEAR 3-uniform hypergraph with every variable of degree exactly 4
fn gen4(n:usize,r:&mut R)->Option<Vec<[usize;3]>>{
  let k=4*n/3; if 4*n%3!=0 {return None}
  for _ in 0..3000 {
    let mut deg=vec![0usize;n]; let mut used=vec![false;n*n]; let mut h=Vec::new(); let mut ok=true;
    for _ in 0..k {
      let mut placed=false;
      for _try in 0..600 {
        let mut cand:Vec<usize>=(0..n).filter(|&v|deg[v]<4).collect();
        if cand.len()<3 { break }
        for i in (1..cand.len()).rev(){ let j=r.b(i+1); cand.swap(i,j) }
        let (a,b,c)=(cand[0],cand[1],cand[2]);
        if used[a*n+b]||used[a*n+c]||used[b*n+c] { continue }
        for &(x,y) in [(a,b),(a,c),(b,c)].iter(){ used[x*n+y]=true; used[y*n+x]=true }
        deg[a]+=1; deg[b]+=1; deg[c]+=1; h.push([a,b,c]); placed=true; break }
      if !placed { ok=false; break } }
    if ok && h.len()==k && deg.iter().all(|&d|d==4) { return Some(h) } }
  None }
fn main(){
  let mut r=R(0xA11CE4444);
  let mut tot=0; let mut un=0; let mut tal=[0usize;6]; let mut worst=0;
  for n in [6usize,9,12,15,18].iter().cloned() {
    let mut built=0;
    for _ in 0..4000 {
      if built>=600 { break }
      if let Some(h)=gen4(n,&mut r) {
        built+=1; tot+=1;
        if !unsat_ex(&h,n) { continue }
        un+=1;
        let s:Sig=vec![None;n]; let mut fd=5;
        for d in 0..=4 { if analyze(&h,&s,n,d){fd=d;break} }
        tal[fd]+=1; if fd<5 && fd>worst { worst=fd }
        if fd==5 { println!("  *** depth>4 COUNTEREXAMPLE n={n} {:?}",h) }
      } }
    println!("  n={n:<3} k={:<3} built {built}", 4*n/3);
  }
  println!("4-REGULAR LINEAR NAE (Codex V-010's class)");
  println!("  instances built: {tot}   unsatisfiable: {un}");
  for d in 0..=4 { println!("    min probing depth {d}: {}", tal[d]); }
  println!("    not refuted at depth <= 4: {}", tal[5]);
  println!("  worst depth: {worst}");
}

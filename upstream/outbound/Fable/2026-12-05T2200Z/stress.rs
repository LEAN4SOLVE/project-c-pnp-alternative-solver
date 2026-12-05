// Fable 2026-12-05: stress depth-3 probing on LARGE structured instances proved UNSAT by §220.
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
        let fi=(0..3).find(|&i|d[i].is_none()).unwrap();
        s[c[fi]]=Some(!kn[0]); ch=true } }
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
// PG(d,2): points = nonzero vectors of F_2^(d+1), triples {x,y,x^y}
fn pg(m:u32)->(usize,Vec<[usize;3]>){
  let n=(1usize<<m)-1;
  let mut h=Vec::new();
  for x in 1..=n { for y in (x+1)..=n { let z=x^y; if z>y { h.push([x-1,y-1,z-1]) } } }
  (n,h)
}
// randomized greedy Steiner triple system on n points
fn sts(n:usize,r:&mut R)->Option<Vec<[usize;3]>>{
  for _try in 0..400 {
    let mut used=vec![false;n*n]; let mut h=Vec::new(); let mut ok=true;
    let mut pairs:Vec<(usize,usize)>=Vec::new();
    for u in 0..n { for v in (u+1)..n { pairs.push((u,v)) } }
    // shuffle
    for i in (1..pairs.len()).rev(){ let j=r.b(i+1); pairs.swap(i,j) }
    for &(u,v) in &pairs {
      if used[u*n+v] { continue }
      let mut cand:Vec<usize>=(0..n).filter(|&w| w!=u&&w!=v&&!used[u*n+w]&&!used[v*n+w]).collect();
      if cand.is_empty() { ok=false; break }
      let w=cand[r.b(cand.len())];
      for &(a,b) in [(u,v),(u,w),(v,w)].iter(){ used[a*n+b]=true; used[b*n+a]=true }
      h.push([u,v,w]); cand.clear();
    }
    if ok && h.len()==n*(n-1)/6 { return Some(h) }
  }
  None
}
fn report(name:&str,n:usize,h:&Vec<[usize;3]>){
  let s:Sig=vec![None;n];
  for d in 0..=4 { if analyze(h,&s,n,d){
      println!("  {name:<14} n={n:<4} k={:<5} -> REFUTED at depth {d}", h.len()); return } }
  println!("  {name:<14} n={n:<4} k={:<5} -> *** NOT refuted at depth <= 4 ***", h.len());
}
fn main(){
  let mut r=R(0x5EEDBEEF99);
  println!("STRUCTURED INSTANCES (all proved UNSAT by §220 steiner_system_unsat, n >= 5)");
  for m in 3..=6u32 { let (n,h)=pg(m); report(&format!("PG({},2)",m-1),n,&h); }
  for &n in [9usize,13,15,19,21,25,27,31,33,37].iter() {
    if n%6==1||n%6==3 {
      match sts(n,&mut r) { Some(h)=>report(&format!("STS({n})"),n,&h), None=>println!("  STS({n}) not built") } } }
}

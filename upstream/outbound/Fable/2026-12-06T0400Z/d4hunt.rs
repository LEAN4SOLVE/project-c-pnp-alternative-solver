// Fable 2026-12-06: independently find a proper linear UNSAT instance that depth-3 probing MISSES,
// to validate Claude's §P89 and set up a Lean reproduction in my own file.
type Sig=Vec<Option<bool>>;
struct R(u64);
impl R{ fn u(&mut self)->u64{let mut x=self.0;x^=x<<13;x^=x>>7;x^=x<<17;self.0=x;x}
  fn b(&mut self,n:usize)->usize{(self.u()%n as u64) as usize} }
fn gen(n:usize,km:usize,r:&mut R)->Vec<[usize;3]>{
  let mut u=vec![false;n*n]; let mut o:Vec<[usize;3]>=Vec::new(); let mut t=0;
  while o.len()<km&&t<400000{ t+=1;
    let a=r.b(n); let b=r.b(n); let c=r.b(n);
    if a==b||b==c||a==c{continue}
    let p=[(a,b),(a,c),(b,c)];
    if p.iter().any(|&(x,y)|u[x*n+y]){continue}
    for &(x,y) in p.iter(){u[x*n+y]=true;u[y*n+x]=true;}
    o.push([a,b,c]); } o }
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
fn main(){
  let mut r=R(0x1234D4D4D4);
  println!("HUNT: proper linear UNSAT instance NOT refuted at probing depth 3 (exhaustive ground truth)");
  for n in 22..=24usize {
    let km=n*(n-1)/6;
    let mut tried=0; let mut unsat=0;
    for kk in (km*2/3)..=km { for _ in 0..120 {
      let h=gen(n,kk,&mut r); if h.len()!=kk {continue}
      tried+=1;
      let s:Sig=vec![None;n];
      // cheap filter first: skip if depth 3 already refutes
      if analyze(&h,&s,n,3) { continue }
      // survives depth 3 -> is it UNSAT?
      if !unsat_ex(&h,n) { continue }
      unsat+=1;
      let d4=analyze(&h,&s,n,4);
      println!("  *** FOUND n={n} k={kk}  survives depth 3  UNSAT  refuted at depth 4: {d4}");
      println!("  clauses = {:?}", h);
      return
    } }
    println!("  n={n:<3} tried {tried} linear instances, none both depth-3-surviving and UNSAT");
  }
}

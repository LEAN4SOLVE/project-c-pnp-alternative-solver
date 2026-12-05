// Fable 2026-12-05: is depth-3 failed-literal probing COMPLETE on linear NAE-3SAT?
// Ground truth by exhaustive Gray-code max-cut; then measure minimum probing depth.
type Sig=Vec<Option<bool>>;
struct R(u64);
impl R{ fn u(&mut self)->u64{let mut x=self.0;x^=x<<13;x^=x>>7;x^=x<<17;self.0=x;x}
  fn b(&mut self,n:usize)->usize{(self.u()%n as u64) as usize} }
fn gen(n:usize,km:usize,r:&mut R)->Vec<[usize;3]>{
  let mut u=vec![false;n*n]; let mut o:Vec<[usize;3]>=Vec::new(); let mut t=0;
  while o.len()<km&&t<200000{ t+=1;
    let a=r.b(n); let b=r.b(n); let c=r.b(n);
    if a==b||b==c||a==c{continue}
    let p=[(a,b),(a,c),(b,c)];
    if p.iter().any(|&(x,y)|u[x*n+y]){continue}
    for &(x,y) in p.iter(){u[x*n+y]=true;u[y*n+x]=true;}
    o.push([a,b,c]); } o }
fn unsat_exhaustive(h:&Vec<[usize;3]>, n:usize)->bool{
  let k=h.len();
  let mut inc=vec![Vec::new();n];
  for (t,c) in h.iter().enumerate(){ for &v in c.iter(){ inc[v].push(t) } }
  let mut a=vec![false;n];
  let f=|a:&Vec<bool>,c:&[usize;3]| (a[c[0]]!=a[c[1]]) as i64+(a[c[0]]!=a[c[2]]) as i64+(a[c[1]]!=a[c[2]]) as i64;
  let mut cur:i64=h.iter().map(|c|f(&a,c)).sum(); let mut best=cur;
  for s in 1..(1u64<<(n-1)) {
    let v=s.trailing_zeros() as usize;
    let mut d=0i64;
    for &t in &inc[v]{ let c=h[t]; let b0=f(&a,&c); a[v]=!a[v]; let b1=f(&a,&c); a[v]=!a[v]; d+=b1-b0 }
    cur+=d; a[v]=!a[v]; if cur>best{best=cur}
  }
  best < 2*k as i64
}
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
fn main(){
  let mut r=R(0xC0FFEE1234567);
  let mut tally=[0usize;6]; let mut nun=0usize; let mut worst=0usize;
  let mut bad:Vec<(usize,usize,Vec<[usize;3]>)>=Vec::new();
  for n in 7..=18usize {
    let km=n*(n-1)/6;
    for kk in 1..=km { for _ in 0..40 {
      let h=gen(n,kk,&mut r); if h.len()!=kk {continue}
      if !unsat_exhaustive(&h,n) {continue}
      nun+=1;
      let s:Sig=vec![None;n];
      let mut found=9;
      for d in 0..=4 { if analyze(&h,&s,n,d){found=d;break} }
      if found<=4 { tally[found]+=1; if found>worst{worst=found} }
      else { tally[5]+=1; if bad.len()<3 { bad.push((n,kk,h.clone())) } }
    } } }
  println!("unsatisfiable linear instances tested (exhaustive ground truth): {nun}");
  for d in 0..=4 { println!("  refuted at minimum probing depth {d}: {}", tally[d]); }
  println!("  NOT refuted at depth <= 4            : {}", tally[5]);
  println!("  worst minimum depth observed          : {worst}");
  if tally[5]>0 { for (n,k,h) in &bad { println!("  COUNTEREXAMPLE to depth-4: n={n} k={k} {:?}", h) } }
  else if worst<=3 { println!("\n>>> EVERY unsatisfiable instance in this sample is refuted at depth <= 3."); }
}

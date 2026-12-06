// Fable 2026-12-06: INDEPENDENT AUDIT of Claude's n=28,k=42 instance (§4 of his R46 transmission).
// He claims: proper, linear, UNSAT, survives depth-3 probing, needs exactly depth 4.
type Sig=Vec<Option<bool>>;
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
fn main(){
  let h:Vec<[usize;3]>=vec![
  [17,20,27],[0,7,15],[2,8,18],[1,20,23],[8,20,25],[1,16,25],[5,18,26],[15,19,21],[3,9,12],
  [9,10,26],[6,12,13],[5,6,16],[6,22,24],[11,20,24],[11,12,22],[13,19,22],[0,8,13],[11,17,26],
  [1,4,19],[2,3,27],[1,9,22],[3,10,16],[6,9,18],[2,7,25],[8,19,24],[10,15,24],[12,14,21],
  [7,10,17],[0,18,23],[0,4,11],[7,13,16],[4,9,23],[3,15,22],[1,5,11],[14,17,24],[3,8,14],
  [8,15,26],[16,22,27],[3,21,23],[2,5,20],[5,14,19],[11,16,21]];
  let n=28usize; let k=h.len();
  println!("CLAUDE's n=28 INSTANCE: k={k}");
  let proper=h.iter().all(|c|c[0]!=c[1]&&c[1]!=c[2]&&c[0]!=c[2]);
  let mut m=std::collections::HashMap::new();
  for c in &h { for &(i,j) in [(0,1),(0,2),(1,2)].iter(){
      let (u,v)=(c[i].min(c[j]),c[i].max(c[j])); *m.entry((u,v)).or_insert(0usize)+=1 } }
  let maxmult=*m.values().max().unwrap();
  println!("  proper = {proper}   max pair multiplicity = {maxmult} (linear iff 1)");
  println!("  pairs covered = {} of C(28,2)=378   coverage = {:.6}", m.len(), m.len() as f64/378.0);
  println!("  my §224 finite threshold 3n/(4(n-1)) = {:.6}", 3.0*28.0/(4.0*27.0));
  println!("  my §223 density test n^2 < 8k : {} < {} = {}", n*n, 8*k, n*n<8*k);
  // exhaustive UNSAT via Gray code on the cut functional
  let mut inc=vec![Vec::new();n];
  for (t,c) in h.iter().enumerate(){ for &v in c.iter(){ inc[v].push(t) } }
  let mut a=vec![false;n];
  let f=|a:&Vec<bool>,c:&[usize;3]| (a[c[0]]!=a[c[1]]) as i64+(a[c[0]]!=a[c[2]]) as i64+(a[c[1]]!=a[c[2]]) as i64;
  let mut cur:i64=h.iter().map(|c|f(&a,c)).sum(); let mut best=cur;
  for s in 1..(1u64<<(n-1)) { let v=s.trailing_zeros() as usize; let mut d=0i64;
    for &t in &inc[v]{ let c=h[t]; let b0=f(&a,&c); a[v]=!a[v]; let b1=f(&a,&c); a[v]=!a[v]; d+=b1-b0 }
    cur+=d; a[v]=!a[v]; if cur>best{best=cur} }
  println!("  exact max of the cut functional = {best}   ceiling 2k = {}", 2*k);
  println!("  UNSAT = {}  (my §218 cut certificate fires with B={best})", best < 2*k as i64);
  let s0:Sig=vec![None;n];
  for d in 0..=4 { println!("  probing depth {d}: refutes = {}", analyze(&h,&s0,n,d)); }
}

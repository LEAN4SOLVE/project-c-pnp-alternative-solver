// Fable 2026-11-30 -- rs187.  Sheet 009 Path PNP-9, read literally: Psi_0 = 1,
// Psi_m = P_{<=d}( Psi_{m-1} * S_m ), S_m = clause-satisfaction indicator, P_{<=d} the orthogonal
// Walsh projection onto degree <= d.  Claim 220/221: <1, Psi_M> > 0  iff  satisfiable.
// Exact arithmetic: point-value representation scaled by 2^n per step (all values integers).
type Clause=([usize;3],[bool;3]); // literal k is the variable vars[k] with sign pos[k]
struct Rng(u64);
impl Rng{fn next(&mut self)->u64{self.0^=self.0<<13;self.0^=self.0>>7;self.0^=self.0<<17;self.0}
 fn below(&mut self,k:usize)->usize{(self.next()%(k as u64)) as usize}}
fn sat(c:&Clause,x:usize)->bool{(0..3).any(|k| ((x>>c.0[k])&1==1)==c.1[k])}
fn chi(s:usize,x:usize)->i128{ if (s&x).count_ones()%2==1 {-1} else {1} }
// one step: G <- 2^n * G*S - sum_{|T|>d} (sum_y G*S(y) chi_T(y)) chi_T
fn step(n:usize,d:u32,g:&Vec<i128>,c:&Clause)->Vec<i128>{
  let np=1usize<<n; let h:Vec<i128>=(0..np).map(|x| if sat(c,x){g[x]}else{0}).collect();
  let mut out:Vec<i128>=h.iter().map(|v| v*(np as i128)).collect();
  for t in 0..np{ if (t as u32).count_ones()<=d {continue;}
    let coef:i128=(0..np).map(|y| h[y]*chi(t,y)).sum();
    if coef!=0 { for x in 0..np{ out[x]-=coef*chi(t,x); } } }
  out }
fn main(){
  let mut rng=Rng(0xD1B54A32D192ED03);
  for &(n,d,lo,span) in &[(4usize,3u32,6usize,8usize),(4,2,6,8),(5,3,10,14),(6,3,14,16),(6,2,14,16)]{
    let np=1usize<<n; let mut fp=0; let mut fneg=0; let mut tested=0; let mut unsat=0; let mut shown=0; let mut best=usize::MAX;
    for _ in 0..6000{
      let m=lo+rng.below(span);
      let mut cs:Vec<Clause>=Vec::new();
      while cs.len()<m{ let a=rng.below(n);let b=rng.below(n);let c=rng.below(n); if a==b||a==c||b==c{continue;}
        cs.push(([a,b,c],[rng.below(2)==1,rng.below(2)==1,rng.below(2)==1])); }
      let nsol=(0..np).filter(|&x| cs.iter().all(|c| sat(c,x))).count();
      let mut g=vec![1i128;np];
      let mut ok=true;
      for c in &cs{ g=step(n,d,&g,c); if g.iter().any(|v| v.abs()>(1i128<<100)){ok=false;break;} }
      if !ok {continue;}
      tested+=1; let ct:i128=g.iter().sum();
      if nsol==0 && ct>0 { fp+=1; if shown<1 || (m < best) { shown+=1; best=m;
          println!("FALSE POSITIVE n={} d={} m={} const*scale={} clauses={:?}",n,d,m,ct,cs); } }
      if nsol>0 && ct<=0 { fneg+=1; }
      if nsol==0 {unsat+=1;}
    }
    println!("n={} d={}: tested {} (unsat {})  false positives (UNSAT, <1,Psi> > 0): {}   false negatives (SAT, <1,Psi> <= 0): {}",n,d,tested,unsat,fp,fneg);
  } }

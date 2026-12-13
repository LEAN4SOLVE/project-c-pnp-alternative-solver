// kernel3.rs - Fable 2026-12-13.  (A) Codex R58's eight-site block, exhaustively.
// (B) the copying identity.  (C) balanced-support (autarky) census on random proper degree<=4 NAE-3.
// (D) the deletion law tested on random balanced signings.  No external crates; bitmask kernels.
use std::time::Instant;
struct Rng(u64);
impl Rng { fn next(&mut self)->u64{let mut x=self.0;x^=x<<13;x^=x>>7;x^=x<<17;self.0=x;x} fn below(&mut self,k:u64)->u64{self.next()%k} }
#[inline(always)] fn bal(rows:&[u32],pos:u32,neg:u32)->bool{ rows.iter().all(|&m| (m&(pos|neg))==0 || ((m&pos)!=0 && (m&neg)!=0)) }
#[inline(always)] fn nae(rows:&[u32],a:u32,full:u32)->bool{ rows.iter().all(|&m| {let x=a&m; x!=0 && x!=m}) && full!=0 }
fn main(){
  // (A)
  let rows:Vec<u32>=[(2,5,6),(0,3,4),(3,5,7),(0,1,6),(1,2,3),(4,6,7),(1,4,5),(0,2,7)].iter().map(|&(a,b,c)|(1<<a)|(1<<b)|(1<<c)).collect();
  println!("=== (A) Codex R58 eight-site block, rows as masks {:?} ===",rows);
  let mut models=Vec::new();
  for pos in 0u32..256 { let comp=!pos & 255; let mut sub=comp; loop { if bal(&rows,pos,sub){models.push((pos,sub));} if sub==0{break;} sub=(sub-1)&comp; } }
  println!("balanced partial signings: {}",models.len());
  for &(p,q) in &models { let full=(p|q)==255; 
    let eq=|i:u32,j:u32| ((p>>i)&1)==((p>>j)&1);
    let pairs=[(1,7),(2,4),(0,5),(3,6)]; let all_eq=pairs.iter().all(|&(i,j)|eq(i,j));
    let npos=pairs.iter().filter(|&&(i,_)|(p>>i)&1==1).count();
    println!("  pos={:08b} neg={:08b} full={} pairs_equal={} positive_pairs={}",p,q,full,all_eq,npos); }
  // (B)
  let mut ok=true; for a in [-1i32,1] {for b in [-1i32,1]{for c in [-1i32,1]{for x in [-1i32,1]{for y in [-1i32,1]{
    let lhs = a+b+c+x==0 && a-b-c+y==0; let rhs = x==-a && y==-a && b==-c; if lhs!=rhs {ok=false;} }}}}}
  println!("=== (B) copying identity over {{-1,1}}^5: {} ===", if ok {"HOLDS"} else {"FAILS"});
  // (C),(D)
  println!("=== (C) balanced-support census, random proper NAE-3, max degree 4, linear, m = min(floor(4n/3), C(n,2)/3 - 1) ===");
  let mut rng=Rng(0x51ED_2703_0000_0001); let t0=Instant::now();
  let (mut dl_tests,mut dl_fail)=(0u64,0u64);
  for n in 8u32..=13 {
    let m=std::cmp::min((4*n/3) as usize, (n*(n-1)/6) as usize - 1); let mut fails=0u32; let (mut sat,mut unsat,mut unsat_aut,mut kernel_sum)=(0u32,0u32,0u32,0u64);
    let mut inst=0; while inst<60 {
      let mut deg=vec![0u32;n as usize]; let mut rs:Vec<u32>=Vec::new(); let mut tries=0;
      while rs.len()<m && tries<10000 { tries+=1; let a=rng.below(n as u64) as u32; let b=rng.below(n as u64) as u32; let c=rng.below(n as u64) as u32;
        if a==b||b==c||a==c||deg[a as usize]>=4||deg[b as usize]>=4||deg[c as usize]>=4 {continue;}
        let mk=(1<<a)|(1<<b)|(1<<c); if rs.iter().any(|&r|(r&mk).count_ones()>=2){continue;} // linear
        rs.push(mk); for v in [a,b,c]{deg[v as usize]+=1;} }
      if rs.len()<m {fails+=1; if fails>2000 {break;} continue;} inst+=1;
      let full=(1u32<<n)-1; let is_sat=(0..=full).any(|a| nae(&rs,a,1));
      // maximum balanced support
      let mut best=0u32; let mut any_nonempty=false;
      for pos in 0..=full { let comp=!pos&full; let mut sub=comp; loop { if (pos|sub)!=0 && bal(&rs,pos,sub){ any_nonempty=true; best=best.max((pos|sub).count_ones()); } if sub==0{break;} sub=(sub-1)&comp; } }
      if is_sat {sat+=1; assert_eq!(best,n);} else {unsat+=1; if any_nonempty {unsat_aut+=1; kernel_sum+=(n-best) as u64;} }
      // (D) deletion law: for a random nonempty balanced signing, extendable == residual SAT
      for _ in 0..20 { let pos=(rng.next() as u32)&full; let neg=(rng.next() as u32)&full&!pos; if (pos|neg)==0 || !bal(&rs,pos,neg){continue;}
        let supp=pos|neg; let res:Vec<u32>=rs.iter().cloned().filter(|&r| r&supp==0).collect();
        let ext=(0..=full).any(|a| (a&supp)==pos && nae(&rs,a,1));
        let ressat=(0..=full).any(|a| nae(&res,a,1));
        dl_tests+=1; if ext!=ressat {dl_fail+=1;} }
    }
    println!("n={:2} m={:2}: SAT {:2}/60  UNSAT {:2}  UNSAT-with-nonempty-balanced-support {:2}  mean residual (lean kernel) size {:.1}",
      n,m,sat,unsat,unsat_aut, if unsat_aut>0 {kernel_sum as f64/unsat_aut as f64} else {0.0});
  }
  println!("=== (D) deletion law on random balanced signings: {} tests, {} disagreements ({:.1}s) ===",dl_tests,dl_fail,t0.elapsed().as_secs_f64());
}

const LOG_BASE_C: f64 = std::f64::consts::E;
#[inline] fn log_c(x: f64) -> f64 { x.log(LOG_BASE_C) }
struct Rng(u64);
impl Rng { fn u(&mut self)->u64{let mut x=self.0;x^=x<<13;x^=x>>7;x^=x<<17;self.0=x;x}
  fn f(&mut self)->f64{(self.u()>>11) as f64/((1u64<<53) as f64)}
  fn gauss(&mut self)->f64{let a=self.f().max(1e-12);let b=self.f();(-2.0*log_c(a)).sqrt()*(2.0*std::f64::consts::PI*b).cos()}
  fn below(&mut self,n:usize)->usize{(self.u()%n as u64) as usize} }
fn gen(n:usize,km:usize,r:&mut Rng)->Vec<[usize;3]>{let mut u=vec![false;n*n];let mut o:Vec<[usize;3]>=Vec::new();let mut t=0;
  while o.len()<km&&t<300000{t+=1;let a=r.below(n);let b=r.below(n);let c=r.below(n);
   if a==b||b==c||a==c{continue} let p=[(a,b),(a,c),(b,c)];
   if p.iter().any(|&(x,y)|u[x*n+y]){continue} for &(x,y) in p.iter(){u[x*n+y]=true;u[y*n+x]=true;} o.push([a,b,c]);} o}
fn mc(n:usize,e:&[(usize,usize)])->usize{let mut b=0;for m in 0u64..(1u64<<n){let mut c=0;
  for &(x,y) in e{if ((m>>x)&1)!=((m>>y)&1){c+=1}} if c>b{b=c}} b}
fn sdp(n:usize,adj:&[Vec<usize>],e:&[(usize,usize)],r:usize,rs:usize,it:usize,g:&mut Rng)->f64{
  let mut best=0.0;for _ in 0..rs{let mut v=vec![0.0f64;n*r];
   for i in 0..n{let mut q=0.0;for d in 0..r{let z=g.gauss();v[i*r+d]=z;q+=z*z;}let q=q.sqrt().max(1e-12);for d in 0..r{v[i*r+d]/=q;}}
   for _ in 0..it{for i in 0..n{let mut s=vec![0.0f64;r];for &j in &adj[i]{for d in 0..r{s[d]-=v[j*r+d];}}
    let mut q=0.0;for d in 0..r{q+=s[d]*s[d];} if q>1e-20{let q=q.sqrt();for d in 0..r{v[i*r+d]=s[d]/q;}}}}
   let mut val=0.0;for &(x,y) in e{let mut ip=0.0;for d in 0..r{ip+=v[x*r+d]*v[y*r+d];} val+=0.5*(1.0-ip);}
   if val>best{best=val}} best}
fn main(){let mut g=Rng(0xDEADBEEF12345);
 println!("search: smallest n with an UNSAT linear instance whose SDP >= 2k");
 for n in 7..=15usize{ let mut found:Option<(usize,usize,f64,Vec<[usize;3]>)>=None;
  let km=n*(n-1)/6;
  'outer: for kk in 1..=km{ for _ in 0..400{
    let tri=gen(n,kk,&mut g); if tri.len()!=kk{continue}
    let k=tri.len(); let mut e=Vec::new(); let mut adj=vec![Vec::new();n];
    for t in &tri{for &(i,j) in [(0,1),(0,2),(1,2)].iter(){e.push((t[i],t[j]));adj[t[i]].push(t[j]);adj[t[j]].push(t[i]);}}
    let cut=mc(n,&e); if cut==2*k{continue}           // SAT, skip
    let s=sdp(n,&adj,&e,n.min(12),60,300,&mut g);
    if s>=2.0*k as f64{ found=Some((k,cut,s,tri)); break 'outer } }}
  match found{ Some((k,cut,s,tri))=>{
     println!("n={n}: FOUND k={k} maxcut={cut} 2k={} sdp={:.6} gap=+{:.6}",2*k,s,s-2.0*k as f64);
     println!("   clauses = {:?}",tri); println!("   -> minimal n for the SDP-incompleteness witness is at most {n}"); break }
   None=>println!("n={n}: none found in budget") } }
}

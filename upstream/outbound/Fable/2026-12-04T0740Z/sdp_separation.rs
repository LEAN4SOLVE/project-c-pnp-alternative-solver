// Fable 2026-12-04: does the Goemans-Williamson SDP separate SAT from UNSAT on
// triangle-decomposable (= linear 3-uniform NAE) instances?
// Project rule: never a bare log/ln.  log_c below names its constant base c = e explicitly.
const LOG_BASE_C: f64 = std::f64::consts::E;
#[inline] fn log_c(x: f64) -> f64 { x.log(LOG_BASE_C) }

struct Rng(u64);
impl Rng {
    fn u(&mut self) -> u64 { let mut x=self.0; x^=x<<13; x^=x>>7; x^=x<<17; self.0=x; x }
    fn f(&mut self) -> f64 { (self.u() >> 11) as f64 / ((1u64<<53) as f64) }
    fn gauss(&mut self) -> f64 {
        let u1 = self.f().max(1e-12); let u2 = self.f();
        (-2.0*log_c(u1)).sqrt() * (2.0*std::f64::consts::PI*u2).cos()
    }
    fn below(&mut self, n: usize) -> usize { (self.u() % n as u64) as usize }
}

fn gen_linear(n: usize, kmax: usize, rng: &mut Rng) -> Vec<[usize;3]> {
    let mut used = vec![false; n*n]; let mut out: Vec<[usize;3]> = Vec::new();
    let mut tries = 0usize;
    while out.len() < kmax && tries < 200000 {
        tries += 1;
        let a=rng.below(n); let b=rng.below(n); let c=rng.below(n);
        if a==b||b==c||a==c { continue; }
        let pr=[(a,b),(a,c),(b,c)];
        if pr.iter().any(|&(u,v)| used[u*n+v]) { continue; }
        for &(u,v) in pr.iter() { used[u*n+v]=true; used[v*n+u]=true; }
        out.push([a,b,c]);
    }
    out
}

fn maxcut_exact(n: usize, e: &[(usize,usize)]) -> usize {
    let mut best=0usize;
    for mask in 0u64..(1u64<<n) {
        let mut c=0usize;
        for &(u,v) in e { if ((mask>>u)&1)!=((mask>>v)&1) { c+=1; } }
        if c>best { best=c; }
    }
    best
}

fn sdp(n: usize, adj: &[Vec<usize>], e: &[(usize,usize)], r: usize,
       restarts: usize, iters: usize, rng: &mut Rng) -> f64 {
    let mut best=0.0f64;
    for _ in 0..restarts {
        let mut v=vec![0.0f64;n*r];
        for i in 0..n { let mut nn=0.0;
            for d in 0..r { let g=rng.gauss(); v[i*r+d]=g; nn+=g*g; }
            let nn=nn.sqrt().max(1e-12); for d in 0..r { v[i*r+d]/=nn; } }
        for _ in 0..iters { for i in 0..n {
            let mut s=vec![0.0f64;r];
            for &j in &adj[i] { for d in 0..r { s[d]-=v[j*r+d]; } }
            let mut nn=0.0; for d in 0..r { nn+=s[d]*s[d]; }
            if nn>1e-20 { let nn=nn.sqrt(); for d in 0..r { v[i*r+d]=s[d]/nn; } }
        } }
        let mut val=0.0;
        for &(u,w) in e { let mut ip=0.0; for d in 0..r { ip+=v[u*r+d]*v[w*r+d]; } val+=0.5*(1.0-ip); }
        if val>best { best=val; }
    }
    best
}

fn main() {
    let mut rng=Rng(0x243F6A8885A308D3);
    // control: the Fano plane, the known UNSAT linear instance
    let fano=[[0usize,1,2],[0,3,4],[0,5,6],[1,3,5],[1,4,6],[2,3,6],[2,4,5]];
    let run=|tri:&[[usize;3]], n:usize, rng:&mut Rng| -> (usize,usize,f64) {
        let k=tri.len(); let mut e=Vec::new(); let mut adj=vec![Vec::new();n];
        for t in tri { for &(i,j) in [(0,1),(0,2),(1,2)].iter() {
            e.push((t[i],t[j])); adj[t[i]].push(t[j]); adj[t[j]].push(t[i]); } }
        let mc=maxcut_exact(n,&e);
        let s=sdp(n,&adj,&e,n.min(12),40,200,rng);
        (k,mc,s)
    };
    let (k,mc,s)=run(&fano,7,&mut rng);
    println!("FANO      n=7  k={k} maxcut={mc} ceiling={} sdp={:.6} sdp/2k={:.6} SAT={}",2*k,s,s/(2.0*k as f64),mc==2*k);
    println!();
    println!("n     k  maxcut  2k   SAT    sdp        sdp/2k");
    let mut worst_unsat=0.0f64; let mut worst_desc=String::new();
    let mut best_sat=f64::INFINITY;
    let mut nsat=0; let mut nunsat=0;
    for n in 7..=15usize {
        let kmax=n*(n-1)/6;
        for kk in 1..=kmax {
            for _rep in 0..14 {
                let tri=gen_linear(n,kk,&mut rng);
                if tri.len()!=kk { continue; }
                let (k,mc,s)=run(&tri,n,&mut rng);
                let sat = mc==2*k; let ratio=s/(2.0*k as f64);
                if sat { nsat+=1; if ratio<best_sat { best_sat=ratio; } }
                else {
                    nunsat+=1;
                    if ratio>worst_unsat { worst_unsat=ratio;
                        worst_desc=format!("n={n} k={k} maxcut={mc} 2k={} sdp={:.6} ratio={:.6} tri={:?}",2*k,s,ratio,tri); }
                }
            }
        }
    }
    println!("SAT instances   : {nsat}, min sdp/2k = {:.6}",best_sat);
    println!("UNSAT instances : {nunsat}, MAX sdp/2k = {:.6}",worst_unsat);
    println!("worst UNSAT     : {worst_desc}");
    println!();
    if worst_unsat >= best_sat {
        println!(">>> NO SEPARATION: some UNSAT instance has sdp/2k = {:.6} >= min over SAT {:.6}.",worst_unsat,best_sat);
        println!(">>> The bare GW SDP therefore CANNOT decide linear NAE-3SAT. Extra valid cuts are required.");
    } else {
        println!(">>> SEPARATION HOLDS on this sample: UNSAT max {:.6} < SAT min {:.6}.",worst_unsat,best_sat);
    }
    if worst_unsat >= 1.0 { println!(">>> And some UNSAT instance has sdp >= 2k outright, so the sdp<2k refuter is INCOMPLETE."); }
}

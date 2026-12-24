// faldec v18 - THE DECISIVE MEASUREMENT: three-leg degree on IN-CLASS MINIMALLY-UNSAT instances.
// Lean frame: §309 (degree is the gap), §310 (minimality required), §314 (three legs), §318 (the
// real leg's domain is the 2-designs, which are far from satisfiable).
//
// v17 answered the hinge question: in-class minimally-unsatisfiable proper-linear degree-four
// instances EXIST at every n from 9 to 15, and their pair-multiplicity variance RISES with n
// (0.139 at n=9 to 0.248 at n=15).  v16 found the real certificate dies above variance ~0.21.  So
// this family is precisely the hard case: minimal, in-class, growing, and outside the real leg's
// measured domain.  Axis 6 is finally testable.
//
// The question: does the three-leg minimum degree stay BOUNDED on this family as n grows?
use std::collections::HashMap;
use std::io::Write;

struct Rng(u64);
impl Rng { fn next(&mut self)->u64{let mut x=self.0;x^=x<<13;x^=x>>7;x^=x<<17;self.0=x;x}
           fn below(&mut self,n:usize)->usize{(self.next()%(n as u64)) as usize} }

fn monomials(n: usize, d: usize) -> (Vec<u32>, HashMap<u32,usize>) {
    let mut v: Vec<u32> = (0u32..(1u32<<n)).filter(|m| (m.count_ones() as usize) <= d).collect();
    v.sort_by_key(|m| (m.count_ones(), *m));
    let idx = v.iter().enumerate().map(|(i,m)| (*m,i)).collect();
    (v, idx)
}

fn pc_refutes(n: usize, cls: &[[usize;3]], d: usize, p: u16) -> bool {
    let (mons, idx) = monomials(n, d);
    let ncols = mons.len(); let m1 = p - 1;
    let inv: Vec<u16> = (0..p).map(|a| if a==0 {0} else {(1..p).find(|b| (a * *b)%p==1).unwrap()}).collect();
    let mut pivots: Vec<Option<usize>> = vec![None; ncols];
    let mut basis: Vec<Vec<u16>> = Vec::new();
    for cl in cls {
        let (a,b,c) = (1u32<<cl[0], 1u32<<cl[1], 1u32<<cl[2]);
        let terms: [(u32,u16);7] = [(0,1),(a,m1),(b,m1),(c,m1),(a|b,1),(a|c,1),(b|c,1)];
        for &m in mons.iter() {
            if (m.count_ones() as usize) + 2 > d { continue; }
            let mut r = vec![0u16; ncols];
            for &(t,co) in terms.iter() {
                let pr = m | t;
                if (pr.count_ones() as usize) <= d { let j = idx[&pr]; r[j] = (r[j]+co)%p; }
            }
            if r.iter().all(|&x| x==0) { continue; }
            for cc in 0..ncols {
                if r[cc]==0 { continue; }
                if let Some(bi)=pivots[cc] {
                    let f=r[cc]; for j in cc..ncols { r[j]=(r[j]+(p-1)*f%p*basis[bi][j])%p; }
                } else {
                    let f=inv[r[cc] as usize]; for j in cc..ncols { r[j]=r[j]*f%p; }
                    pivots[cc]=Some(basis.len()); basis.push(r); break;
                }
            }
        }
    }
    let mut t = vec![0u16; ncols]; t[idx[&0u32]] = 1;
    for c in 0..ncols {
        if t[c]==0 { continue; }
        match pivots[c] { Some(bi)=>{ let f=t[c];
            for j in c..ncols { t[j]=(t[j]+(p-1)*f%p*basis[bi][j])%p; } }, None=>return false }
    }
    t.iter().all(|&x| x==0)
}

fn lambda_min(mut a: Vec<Vec<f64>>, n: usize) -> f64 {
    for _ in 0..150 {
        let mut off=0.0; for i in 0..n { for j in (i+1)..n { off+=a[i][j]*a[i][j]; } }
        if off<1e-13 { break; }
        for p in 0..n { for q in (p+1)..n {
            if a[p][q].abs()<1e-15 { continue; }
            let th=(a[q][q]-a[p][p])/(2.0*a[p][q]);
            let t=th.signum()/(th.abs()+(th*th+1.0).sqrt());
            let c=1.0/(t*t+1.0).sqrt(); let s=t*c;
            for k in 0..n { let x=a[k][p]; let y=a[k][q]; a[k][p]=c*x-s*y; a[k][q]=s*x+c*y; }
            for k in 0..n { let x=a[p][k]; let y=a[q][k]; a[p][k]=c*x-s*y; a[q][k]=s*x+c*y; }
        }}
    }
    (0..n).map(|i| a[i][i]).fold(f64::INFINITY, f64::min)
}

fn real_refutes(n: usize, cls: &[[usize;3]]) -> bool {
    let mut a = vec![vec![0.0f64;n];n];
    for cl in cls { for i in 0..3 { for j in 0..3 { if i!=j { a[cl[i]][cl[j]]+=1.0; } } } }
    0.5*lambda_min(a,n)*(n as f64) > -(cls.len() as f64) + 1e-9
}

fn is_sat(n: usize, cls: &[[usize;3]]) -> bool {
    (0u32..(1u32<<n)).any(|x| cls.iter().all(|cl| {
        let (p,q,r)=((x>>cl[0])&1,(x>>cl[1])&1,(x>>cl[2])&1); !(p==q&&q==r) }))
}
fn is_minimal_unsat(n: usize, cls: &[[usize;3]]) -> bool {
    if is_sat(n,cls) { return false; }
    (0..cls.len()).all(|i| {
        let sub: Vec<[usize;3]> = cls.iter().enumerate().filter(|(j,_)| *j!=i).map(|(_,c)| *c).collect();
        is_sat(n,&sub) })
}
fn gen(n: usize, m: usize, rng: &mut Rng) -> Option<Vec<[usize;3]>> {
    let mut cls=Vec::new(); let mut deg=vec![0usize;n]; let mut used=vec![false;n*n]; let mut t=0;
    while cls.len()<m { t+=1; if t>20000 { return None; }
        let (x,y,z)=(rng.below(n),rng.below(n),rng.below(n));
        if x==y||y==z||x==z { continue; }
        if deg[x]>=4||deg[y]>=4||deg[z]>=4 { continue; }
        let mut v=[x,y,z]; v.sort(); let (a,b,c)=(v[0],v[1],v[2]);
        if used[a*n+b]||used[b*n+c]||used[a*n+c] { continue; }
        used[a*n+b]=true; used[b*n+c]=true; used[a*n+c]=true;
        deg[a]+=1; deg[b]+=1; deg[c]+=1; cls.push([a,b,c]); }
    Some(cls)
}
fn pair_var(n: usize, cls: &[[usize;3]]) -> f64 {
    let mut mult=vec![0usize;n*n];
    for cl in cls { for i in 0..3 { for j in (i+1)..3 {
        let (a,b)=(cl[i].min(cl[j]),cl[i].max(cl[j])); mult[a*n+b]+=1; } } }
    let vals: Vec<f64> = (0..n).flat_map(|x| ((x+1)..n).map(move |y| (x,y)))
        .map(|(x,y)| mult[x*n+y] as f64).collect();
    let mean = vals.iter().sum::<f64>()/vals.len() as f64;
    vals.iter().map(|v| (v-mean)*(v-mean)).sum::<f64>()/vals.len() as f64
}

fn main() {
    println!("faldec v18 - THREE-LEG DEGREE ON IN-CLASS MINIMALLY-UNSAT INSTANCES (§309, §314, §318)\n");
    println!("  v17 found these exist at every n = 9..15 with pair-variance RISING 0.139 -> 0.248,");
    println!("  and v16 found the real certificate dies above variance ~0.21.  So this is the hard");
    println!("  case: minimal, in-class, growing, outside the real leg's measured domain.\n");
    println!("   n   m  found  pair-var   GF(2) min d   GF(3) min d   real   THREE-LEG min degree");
    println!("  --  --  -----  --------   -----------   -----------   ----   --------------------");
    let mut rng = Rng(0xDEC2_4201);
    for n in 9..=15usize {
        let mhi = std::cmp::min((4*n)/3, (n*(n-1))/6);
        let m = mhi;                      // densest in-window, where minimals are most findable
        let dmax = if n <= 11 { 5 } else { 4 };
        let mut found: Vec<Vec<[usize;3]>> = Vec::new();
        let mut gct = 0;
        while found.len() < 5 && gct < 60000 {
            gct += 1;
            let cls = match gen(n, m, &mut rng) { Some(c)=>c, None=>continue };
            if is_minimal_unsat(n, &cls) { found.push(cls); }
        }
        if found.is_empty() { println!("  {:>2}  {:>2}  {:>5}  {:>8}   none found in {} tries", n, m, 0, "-", gct); continue; }
        let mut g2v = Vec::new(); let mut g3v = Vec::new(); let mut rv = 0;
        let mut pv = 0.0;
        for cls in &found {
            pv += pair_var(n, cls);
            let mut a = None; for d in 2..=dmax { if pc_refutes(n, cls, d, 2) { a = Some(d); break; } }
            let mut b = None; for d in 2..=dmax { if pc_refutes(n, cls, d, 3) { b = Some(d); break; } }
            if real_refutes(n, cls) { rv += 1; }
            g2v.push(a); g3v.push(b);
        }
        pv /= found.len() as f64;
        let fmt = |v: &Vec<Option<usize>>| {
            let ok: Vec<usize> = v.iter().filter_map(|x| *x).collect();
            if ok.is_empty() { format!(">{}", dmax) }
            else { format!("{}-{}", ok.iter().min().unwrap(), ok.iter().max().unwrap()) } };
        let all: Vec<usize> = g2v.iter().chain(g3v.iter()).filter_map(|x| *x).collect();
        let three = if rv > 0 { "2".to_string() }
                    else if all.is_empty() { format!(">{}", dmax) }
                    else { format!("{}", all.iter().min().unwrap()) };
        println!("  {:>2}  {:>2}  {:>5}  {:>8.3}   {:>11}   {:>11}   {:>2}/{}   {}",
            n, m, found.len(), pv, fmt(&g2v), fmt(&g3v), rv, found.len(), three);
        std::io::stdout().flush().ok();
    }
    println!("\nReading.  This is axis 6's test.  If the THREE-LEG column stays bounded as n grows on");
    println!("a family that is minimal, in-class and growing, constant-degree completeness survives");
    println!("its first honest test.  If it climbs, §309's target is refuted on the target class.");
}

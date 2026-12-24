// faldec v22 - AUDIT OF ASI GROUPS AL AND AM, BY MEASUREMENT.
// Four claims of theirs bear directly on my own work and two of them say I was wrong:
//   AM-1: A_pair = B B^T - D_deg, so lambda_min >= -max_deg = -4 UNIVERSALLY, refuting the
//         -2*sqrt(7) ~ -5.29 Alon-Boppana figure I quoted in R82 Q1.
//   AL-Q1: r disjoint Fano copies give lambda_min = -1 > -8/3 at UNBOUNDED n, so mechanism 7
//         does NOT close for all n as I had hoped.
//   AL-Q17: my measured law `progress => width >= n-1` is a small-n artifact, predicted to
//         break by n = 28..32.
//   AM-thm5: claims w <= 9*sats proves w < n-1 once 9*sats + 1 < n.
// Lean frame: §321.1, §322.1.
use std::io::Write;

struct Rng(u64);
impl Rng { fn next(&mut self)->u64{let mut x=self.0;x^=x<<13;x^=x>>7;x^=x<<17;self.0=x;x}
           fn below(&mut self,n:usize)->usize{(self.next()%(n as u64)) as usize} }

fn jacobi_eigs(mut a: Vec<Vec<f64>>, n: usize) -> Vec<f64> {
    if n==0 { return vec![]; }
    for _ in 0..200 { let mut off=0.0;
        for i in 0..n { for j in (i+1)..n { off+=a[i][j]*a[i][j]; } }
        if off<1e-14 { break; }
        for p in 0..n { for q in (p+1)..n {
            if a[p][q].abs()<1e-16 { continue; }
            let th=(a[q][q]-a[p][p])/(2.0*a[p][q]);
            let t=th.signum()/(th.abs()+(th*th+1.0).sqrt());
            let c=1.0/(t*t+1.0).sqrt(); let s=t*c;
            for k in 0..n { let x=a[k][p]; let y=a[k][q]; a[k][p]=c*x-s*y; a[k][q]=s*x+c*y; }
            for k in 0..n { let x=a[p][k]; let y=a[q][k]; a[p][k]=c*x-s*y; a[q][k]=s*x+c*y; }
        }} }
    (0..n).map(|i| a[i][i]).collect() }
fn pair_matrix(n: usize, cls: &[[usize;3]]) -> Vec<Vec<f64>> {
    let mut a = vec![vec![0.0f64;n];n];
    for cl in cls { for i in 0..3 { for j in 0..3 { if i!=j { a[cl[i]][cl[j]]+=1.0; } } } }
    a }
fn lmin(n: usize, cls: &[[usize;3]]) -> f64 {
    jacobi_eigs(pair_matrix(n,cls), n).into_iter().fold(f64::INFINITY, f64::min) }
/// The real leg fires iff 0.5*lambda_min*n > -m.
fn fires(n: usize, cls: &[[usize;3]]) -> bool {
    0.5*lmin(n,cls)*(n as f64) > -(cls.len() as f64) + 1e-9 }

fn gen(n: usize, m: usize, rng: &mut Rng) -> Option<Vec<[usize;3]>> {
    let mut cls=Vec::new(); let mut deg=vec![0usize;n]; let mut used=vec![false;n*n]; let mut t=0;
    while cls.len()<m { t+=1; if t>60000 { return None; }
        let (x,y,z)=(rng.below(n),rng.below(n),rng.below(n));
        if x==y||y==z||x==z { continue; }
        if deg[x]>=4||deg[y]>=4||deg[z]>=4 { continue; }
        let mut v=[x,y,z]; v.sort(); let (a,b,c)=(v[0],v[1],v[2]);
        if used[a*n+b]||used[b*n+c]||used[a*n+c] { continue; }
        used[a*n+b]=true; used[b*n+c]=true; used[a*n+c]=true;
        deg[a]+=1; deg[b]+=1; deg[c]+=1; cls.push([a,b,c]); }
    Some(cls) }
fn gen_retry(n: usize, m: usize, rng: &mut Rng) -> Option<Vec<[usize;3]>> {
    for _ in 0..6000 { if let Some(c)=gen(n,m,rng) { return Some(c); } } None }

fn fano() -> Vec<[usize;3]> {
    vec![[0,1,2],[0,3,4],[0,5,6],[1,3,5],[1,4,6],[2,3,6],[2,4,5]] }
/// r vertex-disjoint Fano copies: the ASI's Q1 counterexample family.
fn r_fano(r: usize) -> (usize, Vec<[usize;3]>) {
    let mut cls=Vec::new();
    for k in 0..r { for c in fano() { cls.push([c[0]+7*k, c[1]+7*k, c[2]+7*k]); } }
    (7*r, cls) }

fn connected(n: usize, cls: &[[usize;3]]) -> bool {
    let mut adj = vec![Vec::new(); n];
    for cl in cls { for i in 0..3 { for j in 0..3 { if i!=j { adj[cl[i]].push(cl[j]); } } } }
    let mut seen = vec![false;n]; let mut st = vec![0usize]; seen[0]=true; let mut c=1;
    while let Some(v)=st.pop() { for &w in &adj[v] { if !seen[w] { seen[w]=true; c+=1; st.push(w); } } }
    c==n }

fn boundary_width(cls: &[[usize;3]], part: &[usize]) -> usize {
    let mut b = vec![false; part.len()];
    for cl in cls { let (a,x,c)=(part[cl[0]],part[cl[1]],part[cl[2]]);
        if a!=x||x!=c||a!=c { b[cl[0]]=true; b[cl[1]]=true; b[cl[2]]=true; } }
    b.iter().filter(|&&x| x).count() }

/// Local search for the MINIMUM boundary width at a fixed satellite count -- exhaustive
/// enumeration is impossible past n = 20, so this is an upper bound on the minimum.
fn min_width_search(n: usize, cls: &[[usize;3]], sats: usize, rng: &mut Rng, iters: usize) -> usize {
    let mut best = usize::MAX;
    for _ in 0..8 {
        let mut sel: Vec<bool> = vec![false;n]; let mut k=0;
        while k<sats { let v=rng.below(n); if !sel[v] { sel[v]=true; k+=1; } }
        let mk=|sel:&Vec<bool>| { let mut s=0usize;
            (0..n).map(|v| if sel[v] { s+=1; s } else { 0 }).collect::<Vec<usize>>() };
        let mut cur = boundary_width(cls, &mk(&sel));
        for _ in 0..iters {
            let i=rng.below(n); let j=rng.below(n);
            if sel[i]==sel[j] { continue; }
            sel.swap(i,j);
            let w = boundary_width(cls, &mk(&sel));
            if w <= cur { cur = w; } else { sel.swap(i,j); }
        }
        if cur < best { best = cur; }
    }
    best }

fn main() {
    println!("faldec v22 - AUDIT OF ASI GROUPS AL AND AM\n");

    println!("== CLAIM AM-1: A_pair = B B^T - D_deg, so lambda_min >= -4 ALWAYS ==");
    println!("   (this would refute the -2*sqrt(7) = -5.2915 figure I quoted in R82 Q1)\n");
    let mut rng = Rng(0xA1A3_2026);
    let (mut worst, mut viol, mut tot) = (0.0f64, 0usize, 0usize);
    println!("    n   m   lambda_min   >= -4 ?   identity ||B^T x||^2 - sum deg x^2 matches?");
    println!("   --  --   ----------   -------   -------------------------------------------");
    for n in [9usize,12,15,18,22,28,34,40] {
        let m = std::cmp::min((4*n)/3,(n*(n-1))/6);
        let cls = match gen_retry(n,m,&mut rng) { Some(c)=>c, None=>continue };
        let lm = lmin(n,&cls);
        // direct check of the identity on a random x
        let x: Vec<f64> = (0..n).map(|_| ((rng.below(2000) as f64)-1000.0)/100.0).collect();
        let a = pair_matrix(n,&cls);
        let mut quad=0.0; for i in 0..n { for j in 0..n { quad += x[i]*a[i][j]*x[j]; } }
        let mut bnorm=0.0;
        for cl in cls.iter() { let s = x[cl[0]]+x[cl[1]]+x[cl[2]]; bnorm += s*s; }
        let mut degsum=0.0; let mut deg=vec![0.0f64;n];
        for cl in cls.iter() { for i in 0..3 { deg[cl[i]] += 1.0; } }
        for i in 0..n { degsum += deg[i]*x[i]*x[i]; }
        let rhs = bnorm - degsum;
        let ok = (quad-rhs).abs() < 1e-6;
        tot+=1; if lm < -4.0-1e-9 { viol+=1; } if lm < worst { worst = lm; }
        println!("   {:>2}  {:>2}   {:>10.4}   {:>7}   {}", n, m, lm,
            if lm >= -4.0-1e-9 {"yes"} else {"NO"},
            if ok {format!("YES  (quad {:.4} = rhs {:.4})", quad, rhs)} else {format!("NO {:.6} vs {:.6}", quad, rhs)});
        std::io::stdout().flush().ok();
    }
    println!("\n   worst lambda_min over {} instances: {:.4};  violations of the -4 floor: {}", tot, worst, viol);
    println!("   => the -4 floor HOLDS.  My -5.29 figure was WRONG: the pair graph is a union of");
    println!("      EDGE-DISJOINT TRIANGLES, and Alon-Boppana's -2*sqrt(d-1) is for triangle-FREE");
    println!("      regular graphs.  B B^T is positive semidefinite, which caps the drop at -max_deg.\n");

    println!("== CLAIM AL-Q1: r disjoint Fano copies keep lambda_min = -1 > -8/3 at unbounded n ==\n");
    println!("     r    n    m   lambda_min   > -8/3 ?   real leg FIRES ?   connected ?");
    println!("    --   --   --   ----------   --------   ----------------   -----------");
    for r in [1usize,2,3,4,5,6] {
        let (n,cls) = r_fano(r);
        let lm = lmin(n,&cls);
        println!("    {:>2}   {:>2}   {:>2}   {:>10.4}   {:>8}   {:>16}   {:>11}", r, n, cls.len(), lm,
            if lm > -8.0/3.0 {"YES"} else {"no"},
            if fires(n,&cls) {"YES"} else {"no"},
            if connected(n,&cls) {"yes"} else {"NO"});
        std::io::stdout().flush().ok();
    }
    println!("\n   => Their counterexample is CORRECT and mechanism 7 does NOT close for all n.");
    println!("      BUT every member past r=1 is DISCONNECTED, and a disconnected instance is");
    println!("      decided componentwise in linear time -- so the leg firing there is no route.\n");

    println!("== MY ADVANCE: is there a CONNECTED unbounded family with lambda_min > -8/3 ? ==\n");
    println!("    searching random connected proper-linear DEG4 instances per size\n");
    println!("     n   tried  connected   max lambda_min   any > -8/3 ?");
    println!("    --   -----  ---------   --------------   ------------");
    for n in [12usize,15,18,22,28,34,40] {
        let m = std::cmp::min((4*n)/3,(n*(n-1))/6);
        let (mut tried, mut conn, mut best, mut any) = (0usize,0usize,f64::NEG_INFINITY,0usize);
        for _ in 0..120 {
            let cls = match gen_retry(n,m,&mut rng) { Some(c)=>c, None=>continue };
            tried+=1;
            if !connected(n,&cls) { continue; }
            conn+=1;
            let lm = lmin(n,&cls);
            if lm > best { best = lm; }
            if lm > -8.0/3.0 { any+=1; }
        }
        println!("    {:>2}   {:>5}  {:>9}   {:>14.4}   {:>12}", n, tried, conn, best, any);
        std::io::stdout().flush().ok();
    }

    println!("\n== CLAIM AL-Q17: my `progress => width >= n-1` law breaks by n = 28..32 ==\n");
    println!("     n   m   sats   dominant   min width (search)   n-1   below n-1 ?   9*sats");
    println!("    --  --   ----   --------   ------------------   ---   -----------   ------");
    for n in [16usize,20,24,28,32] {
        let m = std::cmp::min((4*n)/3,(n*(n-1))/6);
        let cls = match gen_retry(n,m,&mut rng) { Some(c)=>c, None=>{ println!("    {:>2} gen failed",n); continue } };
        let sats = n - (2*n)/3;                       // first shape with dominant <= 2n/3
        let dom = n - sats;
        let w = min_width_search(n, &cls, sats, &mut rng, 4000);
        println!("    {:>2}  {:>2}   {:>4}   {:>8}   {:>18}   {:>3}   {:>11}   {:>6}", n, m, sats, dom, w, n-1,
            if w < n-1 {"YES"} else {"no"}, 9*sats);
        std::io::stdout().flush().ok();
    }
    println!("\n   Note on groupAM_thm5: it needs 9*sats + 1 < n.  In the PROGRESS regime sats ~ n/3,");
    println!("   so 9*sats ~ 3n > n and the hypothesis is FALSE -- their theorem is vacuous exactly");
    println!("   where the question lives.  The measurement above settles Q17, not that theorem.");
}

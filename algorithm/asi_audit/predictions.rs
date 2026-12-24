// Testing the ASI's Group AJ/AK falsifiable predictions.
//   P1 (groupAJ_thm4): on a LINEAR hypergraph, pair-multiplicity variance = rho*(1-rho),
//       rho = 6m/(n(n-1)).  Claimed to match Fable's v18 table to 3 decimals.
//   P2 (Q0b turnover): variance peaks at 0.250 near n=16, then FALLS for n >= 17, while the
//       real/SOS leg stays permanently dead -- proving coverage rho, not variance, is the parameter.
//   P3 (Q0a): d_PC(n) ~ 0.25n + 1.5, hitting degree 6 by n = 16-18.
//   P4 (Q7): asymptotic balanced-bisection expansion h* ~ 0.814, bounded away from 0.
use std::io::Write;

struct Rng(u64);
impl Rng { fn next(&mut self)->u64{let mut x=self.0;x^=x<<13;x^=x>>7;x^=x<<17;self.0=x;x}
           fn below(&mut self,n:usize)->usize{(self.next()%(n as u64)) as usize} }

fn gen(n: usize, m: usize, rng: &mut Rng) -> Option<Vec<[usize;3]>> {
    let mut cls=Vec::new(); let mut deg=vec![0usize;n]; let mut used=vec![false;n*n]; let mut t=0;
    while cls.len()<m { t+=1; if t>40000 { return None; }
        let (x,y,z)=(rng.below(n),rng.below(n),rng.below(n));
        if x==y||y==z||x==z { continue; }
        if deg[x]>=4||deg[y]>=4||deg[z]>=4 { continue; }
        let mut v=[x,y,z]; v.sort(); let (a,b,c)=(v[0],v[1],v[2]);
        if used[a*n+b]||used[b*n+c]||used[a*n+c] { continue; }
        used[a*n+b]=true; used[b*n+c]=true; used[a*n+c]=true;
        deg[a]+=1; deg[b]+=1; deg[c]+=1; cls.push([a,b,c]); }
    Some(cls)
}

fn measured_pair_variance(n: usize, cls: &[[usize;3]]) -> (f64, f64, bool) {
    let mut mult = vec![0usize; n*n];
    for cl in cls { for i in 0..3 { for j in (i+1)..3 {
        let (a,b)=(cl[i].min(cl[j]), cl[i].max(cl[j])); mult[a*n+b]+=1; } } }
    let vals: Vec<f64> = (0..n).flat_map(|x| ((x+1)..n).map(move |y| (x,y)))
        .map(|(x,y)| mult[x*n+y] as f64).collect();
    let mean = vals.iter().sum::<f64>()/vals.len() as f64;
    let var = vals.iter().map(|v| (v-mean)*(v-mean)).sum::<f64>()/vals.len() as f64;
    let linear = vals.iter().all(|&v| v <= 1.0);
    (mean, var, linear)
}

fn lambda_min(mut a: Vec<Vec<f64>>, n: usize) -> f64 {
    for _ in 0..200 { let mut off=0.0;
        for i in 0..n { for j in (i+1)..n { off+=a[i][j]*a[i][j]; } }
        if off<1e-12 { break; }
        for p in 0..n { for q in (p+1)..n {
            if a[p][q].abs()<1e-14 { continue; }
            let th=(a[q][q]-a[p][p])/(2.0*a[p][q]);
            let t=th.signum()/(th.abs()+(th*th+1.0).sqrt());
            let c=1.0/(t*t+1.0).sqrt(); let s=t*c;
            for k in 0..n { let x=a[k][p]; let y=a[k][q]; a[k][p]=c*x-s*y; a[k][q]=s*x+c*y; }
            for k in 0..n { let x=a[p][k]; let y=a[q][k]; a[p][k]=c*x-s*y; a[q][k]=s*x+c*y; }
        }} }
    (0..n).map(|i| a[i][i]).fold(f64::INFINITY, f64::min)
}
fn real_fires(n: usize, cls: &[[usize;3]]) -> bool {
    let mut a = vec![vec![0.0f64;n];n];
    for cl in cls { for i in 0..3 { for j in 0..3 { if i!=j { a[cl[i]][cl[j]]+=1.0; } } } }
    0.5*lambda_min(a,n)*(n as f64) > -(cls.len() as f64) + 1e-9
}

/// Greedy + local-search balanced bisection; upper bound on the true minimum.
fn bisection_expansion(n: usize, cls: &[[usize;3]], rng: &mut Rng) -> f64 {
    let half = n/2;
    let mut best = f64::INFINITY;
    for _ in 0..40 {
        let mut side = vec![false; n];
        let mut idx: Vec<usize> = (0..n).collect();
        for i in (1..n).rev() { let j = rng.below(i+1); idx.swap(i,j); }
        for k in 0..half { side[idx[k]] = true; }
        let cut = |s: &Vec<bool>| cls.iter().filter(|cl| {
            let k = (s[cl[0]] as usize)+(s[cl[1]] as usize)+(s[cl[2]] as usize); k>0 && k<3 }).count();
        let mut cur = cut(&side);
        loop {
            let mut improved = false;
            'swap: for u in 0..n { for v in 0..n {
                if side[u] && !side[v] {
                    side[u]=false; side[v]=true;
                    let c2 = cut(&side);
                    if c2 < cur { cur = c2; improved = true; break 'swap; }
                    side[u]=true; side[v]=false;
                }
            }}
            if !improved { break; }
        }
        let h = cur as f64 / half as f64;
        if h < best { best = h; }
    }
    best
}

fn main() {
    println!("TESTING THE ASI's FALSIFIABLE PREDICTIONS (Group AJ / AK)\n");
    println!("P1+P2: variance law rho*(1-rho) and the claimed turnover past n=16");
    println!("   n   m   rho=6m/(n(n-1))   predicted rho(1-rho)   MEASURED var   linear?  real leg fires?");
    println!("  --  --   ---------------   --------------------   ------------   -------  ---------------");
    let mut rng = Rng(0xA51BEEF2026);
    let mut peak_n = 0; let mut peak_v = 0.0;
    for n in [9usize,11,12,13,14,15,16,17,18,20,24,30,36,40] {
        let m = std::cmp::min((4*n)/3, (n*(n-1))/6);
        let mut cls = None;
        for _ in 0..200 { if let Some(c) = gen(n, m, &mut rng) { cls = Some(c); break; } }
        let cls = match cls { Some(c)=>c, None=>{ println!("  {:>2}  {:>2}   generation failed", n, m); continue } };
        let rho = 6.0*(m as f64)/((n as f64)*((n-1) as f64));
        let pred = rho*(1.0-rho);
        let (_mean, var, linear) = measured_pair_variance(n, &cls);
        let fires = real_fires(n, &cls);
        if pred > peak_v { peak_v = pred; peak_n = n; }
        println!("  {:>2}  {:>2}   {:>15.4}   {:>20.4}   {:>12.4}   {:<7}  {}",
            n, m, rho, pred, var, if linear {"yes"} else {"NO"},
            if fires {"YES"} else {"dead"});
        std::io::stdout().flush().ok();
    }
    println!("\n  Predicted peak at n = {} with variance {:.4}", peak_n, peak_v);

    println!("\nP4: balanced-bisection expansion (local-search upper bound on the minimum)");
    println!("  ASI predicts h* -> ~0.814, bounded away from zero.");
    println!("   n   m   expansion upper bound");
    println!("  --  --   --------------------");
    for n in [10usize,12,14,16,18,20,24,28,32,36,40] {
        let m = std::cmp::min((4*n)/3, (n*(n-1))/6);
        let mut cls = None;
        for _ in 0..200 { if let Some(c) = gen(n, m, &mut rng) { cls = Some(c); break; } }
        let cls = match cls { Some(c)=>c, None=>continue };
        let h = bisection_expansion(n, &cls, &mut rng);
        println!("  {:>2}  {:>2}   {:>20.4}", n, m, h);
        std::io::stdout().flush().ok();
    }
    println!("\nReading.  P1 exact match confirms the variance law.  P2 is confirmed if variance");
    println!("turns over while the real leg stays dead -- which together prove variance is a");
    println!("REPARAMETRIZATION of coverage, not an independent governing quantity.");
}

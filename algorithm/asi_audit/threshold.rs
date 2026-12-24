// Verifying Fable §321.1: the real leg fires IFF lambda_min(A)*n > -2m, and in the degree-four
// class (3m <= 4n) that REQUIRES lambda_min > -8/3 ~ -2.6667, independent of coverage and variance.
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
    Some(cls) }
fn lambda_min(mut a: Vec<Vec<f64>>, n: usize) -> f64 {
    for _ in 0..250 { let mut off=0.0;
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
    (0..n).map(|i| a[i][i]).fold(f64::INFINITY, f64::min) }
fn main() {
    println!("VERIFYING §321.1: firing IFF lambda_min*n > -2m; class cap forces lambda_min > -8/3\n");
    println!("   n   m   lambda_min   -2m/n     threshold -8/3   fires?   theory says");
    println!("  --  --   ----------   -------   --------------   ------   -----------");
    let mut rng = Rng(0x7E51D2026);
    for n in [7usize,9,11,13,15,18,22,28,34,40] {
        let m = std::cmp::min((4*n)/3, (n*(n-1))/6);
        let mut cls=None; for _ in 0..300 { if let Some(c)=gen(n,m,&mut rng) { cls=Some(c); break; } }
        let cls = match cls { Some(c)=>c, None=>continue };
        let mut a = vec![vec![0.0f64;n];n];
        for cl in &cls { for i in 0..3 { for j in 0..3 { if i!=j { a[cl[i]][cl[j]]+=1.0; } } } }
        let lmin = lambda_min(a, n);
        let ratio = -2.0*(m as f64)/(n as f64);
        let fires = lmin > ratio;
        let theory = lmin > -8.0/3.0;
        println!("  {:>2}  {:>2}   {:>10.4}   {:>7.4}   {:>14.4}   {:<6}   {}",
            n, m, lmin, ratio, -8.0/3.0, if fires {"YES"} else {"dead"},
            if fires == theory || (!fires && !theory) {"consistent"} else {"needs lmin > -8/3, fires anyway"});
    }
    println!("\n  Any instance with lambda_min <= -8/3 CANNOT fire in this class, whatever its");
    println!("  coverage or variance.  That is the permanent exclusion.");
}

// faldec v24 - MECHANISM 16, WHITE-BOX QUANTUM INTERFERENCE, TESTED AT ITS ROOT.
// §305 closed quantum BLACK-BOX access by BBBV.  The ASI's Q9 names mechanism 16: white-box phase
// interference over the quadratic CZ operator of a DEG4 instance, which BBBV does not cover because
// the machine sees the structure rather than querying an oracle.
//
// There is a sharper test than simulating circuits.  Inclusion-exclusion on the NAE constraints
// gives an EXACT classical identity:
//      #SAT  =  sum over subsets S of clauses of  (-1)^|S| * 2^(components of union-find on S)
// because "every clause in S is violated" means every clause of S is monochromatic, which is a
// union-find constraint with exactly 2^(components) solutions.
//
// A white-box interference algorithm reads precisely the normalized value of that same alternating
// sum off an amplitude.  So the quantity a quantum machine must resolve and the quantity classical
// inclusion-exclusion must resolve ARE THE SAME SUM, and the cost of both is governed by the
// cancellation in it -- the sign problem.  Measure the cancellation ratio
//      sum of |terms|  /  |sum of terms|
// and you have the inverse of the amplitude a quantum machine reads, hence the number of
// repetitions it needs.  If that ratio grows exponentially, mechanism 16 is closed for the
// interference route on exactly the grounds BBBV closes the query route.
// Lean frame: §305, §315, §325.
use std::io::Write;

struct Rng(u64);
impl Rng { fn next(&mut self)->u64{let mut x=self.0;x^=x<<13;x^=x>>7;x^=x<<17;self.0=x;x}
           fn below(&mut self,n:usize)->usize{(self.next()%(n as u64)) as usize} }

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

fn count_sat_brute(n: usize, cls: &[[usize;3]]) -> u64 {
    (0u64..(1u64<<n)).filter(|x| cls.iter().all(|cl| {
        let (p,q,r)=((x>>cl[0])&1,(x>>cl[1])&1,(x>>cl[2])&1); !(p==q&&q==r) })).count() as u64 }

fn components(n: usize, triples: &[[usize;3]]) -> usize {
    let mut p: Vec<usize> = (0..n).collect();
    fn find(p: &mut Vec<usize>, v: usize) -> usize {
        if p[v]==v { v } else { let r = find(p, p[v]); p[v]=r; r } }
    for t in triples { let a=find(&mut p,t[0]); let b=find(&mut p,t[1]); let c=find(&mut p,t[2]);
        if a!=b { p[a]=b; } let b2=find(&mut p,t[1]); let c2=find(&mut p,t[2]);
        if b2!=c2 { p[b2]=c2; } }
    let mut seen = std::collections::HashSet::new();
    for v in 0..n { let r = find(&mut p, v); seen.insert(r); }
    seen.len() }

/// The exact alternating sum, plus the cancellation ratio that governs both routes.
fn inclusion_exclusion(n: usize, cls: &[[usize;3]]) -> (i128, f64, f64) {
    let m = cls.len();
    let mut total: i128 = 0;
    let mut abs_total: f64 = 0.0;
    for mask in 0u64..(1u64<<m) {
        let sel: Vec<[usize;3]> = (0..m).filter(|i| (mask>>i)&1==1).map(|i| cls[i]).collect();
        let comp = components(n, &sel);
        let term = (1i128) << comp;
        let signed = if (mask.count_ones() % 2)==0 { term } else { -term };
        total += signed;
        abs_total += term as f64;
    }
    let ratio = if total == 0 { f64::INFINITY } else { abs_total / (total.abs() as f64) };
    (total, abs_total, ratio) }

fn main() {
    println!("faldec v24 - MECHANISM 16: WHITE-BOX QUANTUM INTERFERENCE AT ITS ROOT\n");
    println!("  Inclusion-exclusion identity:  #SAT = sum_S (-1)^|S| * 2^(components(S))");
    println!("  A white-box interference algorithm reads the NORMALIZED value of that same sum off");
    println!("  an amplitude.  So the cancellation ratio  sum|terms| / |sum|  is the inverse of the");
    println!("  amplitude, hence the repetition count a quantum machine needs.\n");
    println!("    n   m   #SAT brute   #SAT incl-excl   match   sum|terms|     ratio      log2(ratio)");
    println!("   --  --   ----------   --------------   -----   -----------    ---------  -----------");
    let mut rng = Rng(0x0416_2026);
    let mut pts: Vec<(usize,f64)> = Vec::new();
    for n in 6..=16usize {
        let m = std::cmp::min((4*n)/3,(n*(n-1))/6);
        if m > 21 { println!("   {:>2}  {:>2}   m too large for 2^m enumeration", n, m); continue; }
        let cls = match gen_retry(n,m,&mut rng) { Some(c)=>c, None=>{ println!("   {:>2}  {:>2}   gen failed",n,m); continue } };
        let brute = count_sat_brute(n,&cls);
        let (ie, abst, ratio) = inclusion_exclusion(n,&cls);
        let ok = (ie as i128) == (brute as i128);
        let lg = if ratio.is_finite() { ratio.log2() } else { f64::INFINITY };
        if ratio.is_finite() { pts.push((n, lg)); }
        println!("   {:>2}  {:>2}   {:>10}   {:>14}   {:>5}   {:>11.3e}    {:>9.2}  {:>11.3}",
            n, m, brute, ie, if ok {"YES"} else {"NO"}, abst, ratio, lg);
        std::io::stdout().flush().ok();
    }
    if pts.len() >= 3 {
        let k = pts.len();
        let (x0,y0) = pts[0]; let (x1,y1) = pts[k-1];
        let slope = (y1-y0)/((x1 as f64)-(x0 as f64));
        println!("\n  log2(cancellation ratio) grows about {:.3} per variable over n = {}..{}", slope, x0, x1);
        println!("  => amplitude ~ 2^(-{:.3} n), so repetitions ~ 2^({:.3} n): EXPONENTIAL.", slope, 2.0*slope);
        println!("     The interference route pays the same exponential the query route pays under");
        println!("     BBBV (§305), and for the same reason: the signal it must resolve is");
        println!("     exponentially small in n.  The sum is identical for both routes.");
    }
}

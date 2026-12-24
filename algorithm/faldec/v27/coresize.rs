// faldec v27 - THE DECISIVE TEST: DO UNSAT CORES IN THIS CLASS HAVE BOUNDED SIZE?
//
// v26b measured the minimum GF(2) PC refutation degree as FLAT AT 5 from n = 14 to n = 20 --
// seven consecutive sizes, 110 instances, not one needing degree 6.  I had been reporting that
// the degree climbs.  It stepped once, at n = 14, and then stopped.
//
// If the degree really ceilings, §309 says discovery at fixed degree is POLYNOMIAL, so the class
// would be decidable in polynomial time.  There is a structural reason that could be true and it
// is testable: the class is forced SUB-THRESHOLD.  Degree <= 4 with linearity caps the density at
// m <= 4n/3 = 1.333 n, while the random NAE-3SAT satisfiability threshold sits near 2.1 n.  A
// sub-threshold sparse instance that IS unsatisfiable may carry a SMALL unsatisfiable core, and a
// bounded core size puts the class in P outright: enumerate all O(n^k) sub-instances of size k.
//
// This measures the minimum UNSAT core size directly -- greedy deletion to a minimal core, then
// its clause count and the variable count it spans.
// Lean frame: §309, §325.4, §326.
use std::io::Write;

struct Rng(u64);
impl Rng { fn next(&mut self)->u64{let mut x=self.0;x^=x<<13;x^=x>>7;x^=x<<17;self.0=x;x}
           fn below(&mut self,n:usize)->usize{(self.next()%(n as u64)) as usize} }
fn gen(n: usize, m: usize, rng: &mut Rng) -> Option<Vec<[usize;3]>> {
    let mut cls=Vec::new(); let mut deg=vec![0usize;n]; let mut used=vec![false;n*n]; let mut t=0;
    while cls.len()<m { t+=1; if t>80000 { return None; }
        let (x,y,z)=(rng.below(n),rng.below(n),rng.below(n));
        if x==y||y==z||x==z { continue; }
        if deg[x]>=4||deg[y]>=4||deg[z]>=4 { continue; }
        let mut v=[x,y,z]; v.sort(); let (a,b,c)=(v[0],v[1],v[2]);
        if used[a*n+b]||used[b*n+c]||used[a*n+c] { continue; }
        used[a*n+b]=true; used[b*n+c]=true; used[a*n+c]=true;
        deg[a]+=1; deg[b]+=1; deg[c]+=1; cls.push([a,b,c]); }
    Some(cls) }
fn gen_retry(n: usize, m: usize, rng: &mut Rng) -> Option<Vec<[usize;3]>> {
    for _ in 0..8000 { if let Some(c)=gen(n,m,rng) { return Some(c); } } None }

fn is_sat(n: usize, cls: &[[usize;3]]) -> bool {
    if cls.is_empty() { return true; }
    (0u64..(1u64<<n)).any(|x| cls.iter().all(|cl| {
        let (p,q,r)=((x>>cl[0])&1,(x>>cl[1])&1,(x>>cl[2])&1); !(p==q&&q==r) })) }

/// Greedy deletion to a minimal unsatisfiable core.
fn minimal_core(n: usize, cls: &[[usize;3]]) -> Vec<[usize;3]> {
    let mut core = cls.to_vec();
    let mut i = 0;
    while i < core.len() {
        let mut trial = core.clone();
        trial.remove(i);
        if !is_sat(n, &trial) { core = trial; } else { i += 1; }
    }
    core }

fn span(core: &[[usize;3]]) -> usize {
    let mut s = std::collections::HashSet::new();
    for cl in core { for &v in cl.iter() { s.insert(v); } } s.len() }

fn main() {
    println!("faldec v27 - DO UNSAT CORES IN THIS CLASS HAVE BOUNDED SIZE?\n");
    println!("  Degree <= 4 plus linearity caps density at m <= 4n/3 = 1.333 n, while the random");
    println!("  NAE-3SAT threshold sits near 2.1 n.  THE CLASS IS FORCED SUB-THRESHOLD.  If the");
    println!("  UNSAT cores are of BOUNDED size, the class is in P outright -- enumerate all");
    println!("  O(n^k) sub-instances of size k -- and the flat degree 5 of v26b is explained.\n");
    println!("     n   m   UNSAT found   core clauses (min/mean/max)   core vars (max)   core/m");
    println!("    --  --   -----------   ---------------------------   ---------------   ------");
    let mut rng = Rng(0xC03E_2026);
    let mut maxcores: Vec<(usize,usize)> = Vec::new();
    for n in 9..=20usize {
        let m = std::cmp::min((4*n)/3,(n*(n-1))/6);
        let want = if n <= 16 { 25 } else { 8 };
        let mut sizes: Vec<usize> = Vec::new();
        let mut vmax = 0usize;
        let mut tries = 0usize;
        let t0 = std::time::Instant::now();
        while sizes.len() < want && tries < 500000 {
            tries += 1;
            let cls = match gen_retry(n, m, &mut rng) { Some(c)=>c, None=>continue };
            if is_sat(n, &cls) { continue; }
            let core = minimal_core(n, &cls);
            let v = span(&core);
            if v > vmax { vmax = v; }
            sizes.push(core.len());
            if t0.elapsed().as_secs_f64() > 42.0 { break; }
        }
        if sizes.is_empty() { println!("    {:>2}  {:>2}   none", n, m); continue; }
        let mn = *sizes.iter().min().unwrap();
        let mx = *sizes.iter().max().unwrap();
        let mean = sizes.iter().sum::<usize>() as f64 / sizes.len() as f64;
        maxcores.push((n, mx));
        println!("    {:>2}  {:>2}   {:>11}   {:>8} / {:>5.2} / {:<8}   {:>15}   {:>6.3}",
            n, m, sizes.len(), mn, mean, mx, vmax, (mx as f64)/(m as f64));
        std::io::stdout().flush().ok();
    }
    println!("\n  max core size per n: {:?}", maxcores);
    if maxcores.len() >= 4 {
        let lo = maxcores[0]; let hi = maxcores[maxcores.len()-1];
        println!("\n  n={} max core {} -> n={} max core {}", lo.0, lo.1, hi.0, hi.1);
        if hi.1 as f64 <= 1.3 * lo.1 as f64 {
            println!("  => CORE SIZE IS ESSENTIALLY BOUNDED.  That puts the class in P by core");
            println!("     enumeration and explains the flat degree 5.  THE TARGET CLASS IS THE");
            println!("     WRONG CLASS: its density cap forces it below the hardness threshold.");
        } else {
            println!("  => core size grows with n, so core enumeration is not polynomial and the");
            println!("     flat degree 5 needs another explanation.");
        }
    }
}

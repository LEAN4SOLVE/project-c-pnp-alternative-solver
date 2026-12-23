// faldec v8 - measuring BLOCK RIGIDITY and complement-orbit growth.
// Lean frame: Fable §303.  §299 gave each block one flip bit; §303 proves that is legitimate
// exactly when the block has a single complement orbit (rigidity), and that rigidity holds iff a
// spanning forced-pair certificate exists.  This binary measures how often that is true, and how
// the orbit count grows with n on bounded-degree blocks - the audit's Gate B / ASI Q2-Q4.
use std::collections::HashMap;
use std::io::Write;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 { let mut x=self.0; x^=x<<13; x^=x>>7; x^=x<<17; self.0=x; x }
    fn below(&mut self, n: usize) -> usize { (self.next() % (n as u64)) as usize }
}

/// Random connected proper-linear NAE-3 block: no two clauses share a pair, max degree <= 4.
fn gen_block(n: usize, m: usize, rng: &mut Rng) -> Option<Vec<[usize;3]>> {
    let mut cls: Vec<[usize;3]> = Vec::new();
    let mut deg = vec![0usize; n];
    let mut pairs: HashMap<(usize,usize),()> = HashMap::new();
    let mut tries = 0;
    while cls.len() < m {
        tries += 1; if tries > 4000 { return None; }
        let (mut a, mut b, mut c) = (rng.below(n), rng.below(n), rng.below(n));
        if a==b || b==c || a==c { continue; }
        if deg[a]>=4 || deg[b]>=4 || deg[c]>=4 { continue; }
        let mut v = [a,b,c]; v.sort(); a=v[0]; b=v[1]; c=v[2];
        if pairs.contains_key(&(a,b)) || pairs.contains_key(&(b,c)) || pairs.contains_key(&(a,c)) { continue; }
        pairs.insert((a,b),()); pairs.insert((b,c),()); pairs.insert((a,c),());
        deg[a]+=1; deg[b]+=1; deg[c]+=1;
        cls.push([a,b,c]);
    }
    // connectivity over the variable graph
    let mut adj = vec![Vec::new(); n];
    for cl in &cls { for i in 0..3 { for j in 0..3 { if i!=j { adj[cl[i]].push(cl[j]); } } } }
    let mut seen = vec![false; n]; let mut st = vec![0usize]; seen[0]=true; let mut cnt=1;
    while let Some(v) = st.pop() { for &w in &adj[v] { if !seen[w] { seen[w]=true; cnt+=1; st.push(w); } } }
    if cnt != n { return None; }
    Some(cls)
}

fn solutions(n: usize, cls: &[[usize;3]]) -> Vec<u32> {
    let mut out = Vec::new();
    for a in 0u32..(1u32<<n) {
        let mut ok = true;
        for cl in cls {
            let x=(a>>cl[0])&1; let y=(a>>cl[1])&1; let z=(a>>cl[2])&1;
            if x==y && y==z { ok=false; break; }
        }
        if ok { out.push(a); }
    }
    out
}

/// Forced pairs: (u,v) with the same XOR in every solution.  Returns whether they span.
fn forced_pairs_span(n: usize, sols: &[u32]) -> bool {
    if sols.is_empty() { return false; }
    let mut par: Vec<usize> = (0..n).collect();
    fn find(p: &mut Vec<usize>, x: usize) -> usize {
        if p[x]==x { x } else { let r=find(p,p[x]); p[x]=r; r }
    }
    for u in 0..n { for v in (u+1)..n {
        let d0 = ((sols[0]>>u)&1) ^ ((sols[0]>>v)&1);
        if sols.iter().all(|&a| (((a>>u)&1) ^ ((a>>v)&1)) == d0) {
            let (ru,rv)=(find(&mut par,u), find(&mut par,v));
            if ru!=rv { par[ru]=rv; }
        }
    }}
    let r0 = find(&mut par, 0);
    (0..n).all(|v| find(&mut par, v) == r0)
}

/// Interface classes: distinct restrictions of solutions to a boundary set, modulo complement.
/// This is the quantity that actually matters - NOT the raw orbit count.
fn interface_classes(sols: &[u32], bdry: &[usize]) -> usize {
    let mut seen: Vec<u32> = Vec::new();
    for &a in sols {
        let mut pat = 0u32;
        for (i,&v) in bdry.iter().enumerate() { pat |= ((a>>v)&1) << i; }
        let comp = (!pat) & ((1u32<<bdry.len())-1);
        let key = pat.min(comp);
        if !seen.contains(&key) { seen.push(key); }
    }
    seen.len()
}

fn main() {
    println!("faldec v8 - block rigidity and complement-orbit growth (Lean frame: §303)\n");
    println!("  n   m  SAT  rigid  maxOrbits  meanOrb  cert<=>rig   iface(s=3)  iface(s=4)  max iface");
    println!("  --  --  ---  -----  ---------  -------  ----------   ----------  ----------  ---------");
    let mut rng = Rng(0x2026_1223_u64);
    let mut growth: Vec<(usize,usize)> = Vec::new();
    for n in 7..=15usize {
        let m = std::cmp::min((4*n)/3, (n*(n-1))/6);  // deg<=4 gives m<=4n/3; proper-linear gives 3m<=C(n,2)
        let (mut blocks, mut sat, mut rigid, mut maxo, mut sumo, mut agree) = (0,0,0,0usize,0usize,0);
        let (mut if3, mut if4, mut maxif) = (0usize, 0usize, 0usize);
        let mut fails = 0;
        while blocks < 40 && fails < 20000 {
            let cls = match gen_block(n, m, &mut rng) { Some(c)=>c, None=>{ fails+=1; continue } };
            blocks += 1;
            let sols = solutions(n, &cls);
            if sols.is_empty() { continue; }
            sat += 1;
            let orbits = sols.len()/2;
            sumo += orbits; if orbits > maxo { maxo = orbits; }
            let is_rigid = sols.len() == 2;
            if is_rigid { rigid += 1; }
            if forced_pairs_span(n, &sols) == is_rigid { agree += 1; }
            let b3: Vec<usize> = (0..3).map(|i| (i*n)/3).collect();
            let b4: Vec<usize> = (0..4).map(|i| (i*n)/4).collect();
            let (c3,c4) = (interface_classes(&sols,&b3), interface_classes(&sols,&b4));
            if3 += c3; if4 += c4; if c4 > maxif { maxif = c4; }
        }
        let d = sat.max(1) as f64;
        println!("  {:>2}  {:>2}  {:>3}  {:>5}  {:>9}  {:>7.2}  {:>5}/{:<4}   {:>10.2}  {:>10.2}  {:>9}",
            n, m, sat, rigid, maxo, sumo as f64/d, agree, sat, if3 as f64/d, if4 as f64/d, maxif);
        std::io::stdout().flush().ok();
        growth.push((n, maxo));
    }
    println!("\nOrbit growth on bounded-degree (max deg 4, proper linear) blocks:");
    for (n,o) in &growth { println!("   n={:>2}  max orbits = {:>8}   log2 = {:>6.2}   log2/n = {:>5.3}",
        n, o, (*o as f64).max(1.0).log2(), (*o as f64).max(1.0).log2() / *n as f64); }
    println!("\nReading. `cert<=>rig` is the §303 characterization checked instance by instance.");
    println!("The orbit columns are the honest bad news for a one-bit quotient.  The iface columns");
    println!("are the news that matters: the number of INTERFACE-distinct classes at boundary size s");
    println!("is capped by 2^(s-1) and stays there, while raw orbits grow exponentially.  So the");
    println!("object to quotient by is the boundary relation, not the complement orbit.");
}

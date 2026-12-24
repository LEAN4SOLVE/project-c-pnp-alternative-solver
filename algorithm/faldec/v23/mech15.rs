// faldec v23 - LIVE TEST OF MECHANISM 15 (EXTENSION VARIABLES / EXTENDED FREGE).
// The ASI's answer to R82 Q9 names a FIFTEENTH escape mechanism not in my inventory: introducing a
// fresh variable w := x_a * x_b inside GF(2) PC, which collapses a cubic term x_a x_b x_c to the
// quadratic w x_c and so breaks the degree conservation of §309.  Their groupAL_thm5 (compiled
// here) shows the Boolean identity.  Their UQ-R82.4 proposes the decisive experiment: on the two
// n = 14 minimally-UNSAT instances where degree-4 PC stalls, add ONE extension variable on the
// highest-frequency pair in the stalled basis and re-run at degree 4.
// If the degree drops, mechanism 15 is LIVE and my inventory has a hole.
// Lean frame: §309, §315, §322, §323.
use std::collections::HashMap;
use std::io::Write;

struct Rng(u64);
impl Rng { fn next(&mut self)->u64{let mut x=self.0;x^=x<<13;x^=x>>7;x^=x<<17;self.0=x;x}
           fn below(&mut self,n:usize)->usize{(self.next()%(n as u64)) as usize} }

fn monomials(n: usize, d: usize) -> (Vec<u32>, HashMap<u32,usize>) {
    let mut v: Vec<u32> = (0u32..(1u32<<n)).filter(|m| (m.count_ones() as usize) <= d).collect();
    v.sort_by_key(|m| (m.count_ones(), *m));
    let idx = v.iter().enumerate().map(|(i,m)| (*m,i)).collect();
    (v, idx) }

/// GF(2) PC at degree d over a list of polynomials given as sets of monomial masks.
/// Returns (refuted, pair frequency in the final basis).
fn pc_gf2(n: usize, polys: &[Vec<u32>], d: usize) -> (bool, HashMap<(usize,usize),usize>) {
    let (mons, idx) = monomials(n, d);
    let ncols = mons.len();
    let mut pivots: Vec<Option<usize>> = vec![None; ncols];
    let mut basis: Vec<Vec<u8>> = Vec::new();
    let mut freq: HashMap<(usize,usize),usize> = HashMap::new();
    for poly in polys {
        let maxdeg = poly.iter().map(|m| m.count_ones() as usize).max().unwrap_or(0);
        for &shift in mons.iter() {
            if (shift.count_ones() as usize) + maxdeg > d { continue; }
            let mut r = vec![0u8; ncols];
            for &m in poly {
                let pr = m | shift;
                if (pr.count_ones() as usize) <= d { let j = idx[&pr]; r[j] ^= 1; }
            }
            if r.iter().all(|&x| x==0) { continue; }
            for cc in 0..ncols {
                if r[cc]==0 { continue; }
                if let Some(bi)=pivots[cc] { for j in cc..ncols { r[j] ^= basis[bi][j]; } }
                else {
                    // record pair frequency of this pivot row's degree-2 support
                    for c2 in 0..ncols {
                        if r[c2]==1 && mons[c2].count_ones()==2 {
                            let mm = mons[c2];
                            let a = mm.trailing_zeros() as usize;
                            let b = (31 - (mm & !(1u32<<a)).leading_zeros()) as usize;
                            *freq.entry((a.min(b), a.max(b))).or_insert(0) += 1;
                        }
                    }
                    pivots[cc]=Some(basis.len()); basis.push(r); break;
                }
            }
        }
    }
    let reduce = |v: &mut Vec<u8>| { for c in 0..ncols {
        if v[c]==1 { if let Some(bi)=pivots[c] { for j in c..ncols { v[j] ^= basis[bi][j]; } } } } };
    let mut t = vec![0u8; ncols]; t[idx[&0u32]] = 1; reduce(&mut t);
    (t.iter().all(|&x| x==0), freq) }

/// NAE clause as a GF(2) polynomial: 1 + xa + xb + xc + xa xb + xb xc + xa xc.
fn nae_poly(a: usize, b: usize, c: usize) -> Vec<u32> {
    vec![0, 1<<a, 1<<b, 1<<c, (1<<a)|(1<<b), (1<<b)|(1<<c), (1<<a)|(1<<c)] }

fn is_sat(n: usize, cls: &[[usize;3]]) -> bool {
    (0u32..(1u32<<n)).any(|x| cls.iter().all(|cl| {
        let (p,q,r)=((x>>cl[0])&1,(x>>cl[1])&1,(x>>cl[2])&1); !(p==q&&q==r) })) }
fn is_minimal_unsat(n: usize, cls: &[[usize;3]]) -> bool {
    if is_sat(n,cls) { return false; }
    (0..cls.len()).all(|i| { let sub: Vec<[usize;3]> = cls.iter().enumerate()
        .filter(|(j,_)| *j!=i).map(|(_,c)| *c).collect(); is_sat(n,&sub) }) }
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

fn main() {
    println!("faldec v23 - LIVE TEST OF MECHANISM 15 (EXTENSION VARIABLES), per ASI UQ-R82.4\n");
    println!("  An extension variable w := x_a x_b is added as the GF(2) axiom w + x_a x_b = 0 on a");
    println!("  FRESH variable index n.  If degree-4 PC refutes the extended system where it stalls");
    println!("  on the original, mechanism 15 is LIVE and my 14-entry inventory has a hole.\n");
    let mut rng = Rng(0x15EC_2026);
    let n = 13usize;                      // n+1 = 14 columns once the extension variable is added
    let m = std::cmp::min((4*n)/3,(n*(n-1))/6);
    let mut found: Vec<Vec<[usize;3]>> = Vec::new();
    let mut g = 0;
    while found.len() < 4 && g < 200000 {
        g += 1;
        let cls = match gen(n, m, &mut rng) { Some(c)=>c, None=>continue };
        if is_minimal_unsat(n, &cls) { found.push(cls); }
    }
    println!("  found {} minimally-UNSAT in-class instances at n={}, m={}\n", found.len(), n, m);
    println!("   inst   base d=3   base d=4   best pair   +ext d=3   +ext d=4   mechanism 15");
    println!("   ----   --------   --------   ---------   --------   --------   ------------");
    let (mut live, mut tot) = (0usize, 0usize);
    for (ii, cls) in found.iter().enumerate() {
        let polys: Vec<Vec<u32>> = cls.iter().map(|c| nae_poly(c[0],c[1],c[2])).collect();
        let (r3, _) = pc_gf2(n, &polys, 3);
        let (r4, freq) = pc_gf2(n, &polys, 4);
        // highest-frequency degree-2 pair in the stalled basis
        let mut best = ((0usize,1usize), 0usize);
        for (k,v) in freq.iter() { if *v > best.1 { best = (*k, *v); } }
        let (pa, pb) = best.0;
        // extension variable w = x_pa * x_pb on fresh index n, as w + x_pa x_pb = 0
        let w = n;
        let mut ext = polys.clone();
        ext.push(vec![1u32<<w, (1u32<<pa)|(1u32<<pb)]);
        let (e3, _) = pc_gf2(n+1, &ext, 3);
        let (e4, _) = pc_gf2(n+1, &ext, 4);
        // MANY extension variables: the top-k degree-2 pairs, k = 1..5, as Extended Frege allows
        let mut ranked: Vec<((usize,usize),usize)> = freq.iter().map(|(k,v)| (*k,*v)).collect();
        ranked.sort_by(|a,b| b.1.cmp(&a.1));
        let mut multi3 = String::new();
        for k in 1..=5usize {
            if ranked.len() < k || n + k > 19 { multi3.push_str(" -"); continue; }
            let mut e = polys.clone();
            for q in 0..k { let (qa,qb) = ranked[q].0;
                e.push(vec![1u32<<(n+q), (1u32<<qa)|(1u32<<qb)]); }
            let (rk, _) = pc_gf2(n+k, &e, 3);
            multi3.push_str(if rk { " U" } else { " s" });
        }
        tot += 1;
        let verdict = if (e4 && !r4) || (e3 && !r3) { live += 1; "LIVE - ESCAPE" } else { "inert" };
        println!("   {:>4}   {:>8}   {:>8}   ({:>2},{:>2}){:>3}   {:>8}   {:>8}   {:<13} d=3 with k=1..5 ext:{}",
            ii, if r3 {"UNSAT"} else {"stall"}, if r4 {"UNSAT"} else {"stall"},
            pa, pb, best.1, if e3 {"UNSAT"} else {"stall"}, if e4 {"UNSAT"} else {"stall"}, verdict, multi3);
        std::io::stdout().flush().ok();
    }
    println!("\n  mechanism 15 gave a strict degree gain on {}/{} instances", live, tot);
    println!("\nReading.  A strict gain means Extended PC refutes at a degree where plain PC cannot,");
    println!("so §309's fixed-degree conservation has a genuine hole and the inventory needs a");
    println!("fifteenth entry.  Inert on every instance means the extension variable buys nothing");
    println!("at this degree, and the ASI's mechanism 15 joins the closed list instead.");
}

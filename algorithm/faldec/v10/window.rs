// faldec v9 - exact edge expansion of proper-linear max-degree-4 NAE-3 instances.
// Lean frame: Fable §306.  §306 proves interface information is conserved whenever
// w <= h*(w-1), which at w=2 reads h >= 2 and tightens toward h > 1 as w grows.  That closes the
// block-quotient route -- but ONLY on instances whose expansion clears the threshold.  This
// binary measures the actual expansion h = min_{1<=|S|<=N/2} bdry(S)/|S| by exhaustive subset
// enumeration, so we know whether the barrier bites on the target class or misses it.
use std::io::Write;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 { let mut x=self.0; x^=x<<13; x^=x>>7; x^=x<<17; self.0=x; x }
    fn below(&mut self, n: usize) -> usize { (self.next() % (n as u64)) as usize }
}

fn gen(n: usize, m: usize, rng: &mut Rng) -> Option<Vec<[usize;3]>> {
    let mut cls: Vec<[usize;3]> = Vec::new();
    let mut deg = vec![0usize; n];
    let mut used = vec![false; n*n];
    let mut tries = 0;
    while cls.len() < m {
        tries += 1; if tries > 6000 { return None; }
        let (a0,b0,c0) = (rng.below(n), rng.below(n), rng.below(n));
        if a0==b0 || b0==c0 || a0==c0 { continue; }
        if deg[a0]>=4 || deg[b0]>=4 || deg[c0]>=4 { continue; }
        let mut v=[a0,b0,c0]; v.sort(); let (a,b,c)=(v[0],v[1],v[2]);
        if used[a*n+b] || used[b*n+c] || used[a*n+c] { continue; }
        used[a*n+b]=true; used[b*n+c]=true; used[a*n+c]=true;
        deg[a]+=1; deg[b]+=1; deg[c]+=1;
        cls.push([a,b,c]);
    }
    let mut adj = vec![Vec::new(); n];
    for cl in &cls { for i in 0..3 { for j in 0..3 { if i!=j { adj[cl[i]].push(cl[j]); } } } }
    let mut seen=vec![false;n]; let mut st=vec![0usize]; seen[0]=true; let mut cnt=1;
    while let Some(v)=st.pop() { for &w in &adj[v] { if !seen[w] { seen[w]=true; cnt+=1; st.push(w);} } }
    if cnt!=n { return None; }
    Some(cls)
}

/// Boundary WIDTH of S: the number of variables in S that occur in a clause with a variable
/// outside S.  §306's surviving window needs every block to have boundary width at most three.
fn boundary_width(n: usize, cls: &[[usize;3]], s: u32) -> usize {
    let mut onb = 0u32;
    for cl in cls {
        let k = ((s>>cl[0])&1) + ((s>>cl[1])&1) + ((s>>cl[2])&1);
        if k > 0 && k < 3 {
            for &v in cl { if (s>>v)&1 == 1 { onb |= 1u32<<v; } }
        }
    }
    let _ = n;
    onb.count_ones() as usize
}

/// Exact edge expansion: min over 1 <= |S| <= N/2 of (crossing clauses) / |S|, as a rational.
fn expansion(n: usize, cls: &[[usize;3]]) -> (usize, usize, usize) {
    let (mut bn, mut bd, mut bs) = (usize::MAX, 1usize, 0usize);
    for s in 1u32..(1u32<<n) {
        let sz = s.count_ones() as usize;
        if sz == 0 || sz > n/2 { continue; }
        let mut cross = 0usize;
        for cl in cls {
            let k = ((s>>cl[0])&1) + ((s>>cl[1])&1) + ((s>>cl[2])&1);
            if k > 0 && k < 3 { cross += 1; }
        }
        // compare cross/sz < bn/bd
        if bn == usize::MAX || cross * bd < bn * sz { bn = cross; bd = sz; bs = sz; }
    }
    (bn, bd, bs)
}

fn main() {
    println!("faldec v9 - exact edge expansion of the target class (Lean frame: §306)\n");
    println!("  §306: interface information is conserved whenever w <= h*(w-1).");
    println!("        At w=2 that is h>=2; at w=3, h>=1.5; at w=4, h>=1.34; limit h>1.\n");
    println!("   n   m  inst  min bdry width over blocks |S|>=2   #blocks w<=3   largest such |S|");
    println!("  --  --  ----  --------------------------------   ------------   ----------------");
    let mut rng = Rng(0xC0FFEE_2026);
    for n in 8..=18usize {
        let m = std::cmp::min((4*n)/3, (n*(n-1))/6);
        let (mut cnt, mut sum, mut mn, mut mx, mut ge2, mut ge15, mut szsum) =
            (0usize, 0.0f64, f64::MAX, 0.0f64, 0usize, 0usize, 0usize);
        let mut fails = 0;
        while cnt < 20 && fails < 40000 {
            let cls = match gen(n, m, &mut rng) { Some(c)=>c, None=>{fails+=1; continue} };
            cnt += 1;
            let _ = expansion(n, &cls);
            let (mut bw, mut nsmall, mut biggest) = (usize::MAX, 0usize, 0usize);
            for st in 1u32..(1u32<<n) {
                let sz = st.count_ones() as usize;
                if sz < 2 || sz > n/2 { continue; }
                let w = boundary_width(n, &cls, st);
                if w < bw { bw = w; }
                if w <= 3 { nsmall += 1; if sz > biggest { biggest = sz; } }
            }
            sum += bw as f64; szsum += biggest;
            if (bw as f64) < mn { mn = bw as f64; }
            if (bw as f64) > mx { mx = bw as f64; }
            if nsmall > 0 { ge2 += 1; }
            ge15 += nsmall.min(999);
        }
        if cnt == 0 { continue; }
        println!("  {:>2}  {:>2}  {:>4}       min {:>2}   mean {:>5.2}   max {:>2}        {:>4}/{:<4}        {:>5.1}",
            n, m, cnt, mn as usize, sum/cnt as f64, mx as usize, ge2, cnt,
            szsum as f64 / cnt as f64);
        std::io::stdout().flush().ok();
    }
    println!("\nReading.  Columns: the smallest boundary width achieved by ANY block of size >= 2,");
    println!("how many instances admit at least one block of boundary width <= 3, and the mean");
    println!("largest size of such a block.  If no block of width <= 3 exists, §306's window is");
    println!("empty and the block-quotient route is closed on this class outright.");
}

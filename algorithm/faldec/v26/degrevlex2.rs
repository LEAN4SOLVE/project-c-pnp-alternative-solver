// faldec v26 - SPARSE DegRevLex BIT-SLICED PC, ANSWERING R82 Q14 TO ATTACK THE ONE REMAINING
// QUESTION: IS THE MINIMUM REFUTATION DEGREE GROWING?
//
// §325.4 collapsed the whole 16-entry inventory to a single question -- whether bounded-degree
// derivation on this class needs degree growing with n.  faldec v18 measured 4, 4, 4, 5 at
// n = 11..14 and then ran out of memory.  This is the engine that gets past that.
//
// Layout, following the ASI's Q14 answer and then diverging where measurement demanded:
//   * columns in ASCENDING degree, so the HIGHEST degree holds the HIGHEST index and a top-down
//     leading-bit pivot loop eliminates high degree FIRST (their DegRevLex point);
//   * rows packed as Vec<u64> bit-slices, one bit per monomial;
//   * leading column tracked by a reverse word scan with leading_zeros, so reduction walks only the
//     pivots it actually hits rather than every column.
// At n = 18, d = 5: 12,616 columns = 198 words = 1,584 B a row, pivot table under 20 MB.
// Lean frame: §309, §315, §325.4, §326.
use std::collections::HashMap;
use std::io::Write;
use std::time::Instant;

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
    (0u64..(1u64<<n)).any(|x| cls.iter().all(|cl| {
        let (p,q,r)=((x>>cl[0])&1,(x>>cl[1])&1,(x>>cl[2])&1); !(p==q&&q==r) })) }
fn is_minimal_unsat(n: usize, cls: &[[usize;3]]) -> bool {
    if is_sat(n,cls) { return false; }
    (0..cls.len()).all(|i| { let sub: Vec<[usize;3]> = cls.iter().enumerate()
        .filter(|(j,_)| *j!=i).map(|(_,c)| *c).collect(); is_sat(n,&sub) }) }

/// Columns in ascending degree: index 0 is the constant, highest index is highest degree.
struct Cols { masks: Vec<u32>, idx: HashMap<u32,usize>, words: usize }
fn build_cols(n: usize, d: usize) -> Cols {
    let mut masks: Vec<u32> = Vec::new();
    for deg in 0..=d {
        let mut cur: Vec<usize> = (0..deg).collect();
        if deg == 0 { masks.push(0); continue; }
        loop {
            let mut mm = 0u32; for &i in cur.iter() { mm |= 1u32<<i; }
            masks.push(mm);
            let mut i = deg;
            loop { if i == 0 { break; } i -= 1;
                if cur[i] != i + n - deg { cur[i] += 1;
                    for j in (i+1)..deg { cur[j] = cur[j-1] + 1; } break; }
                if i == 0 { cur[0] = n; } }
            if cur[0] >= n { break; }
        }
    }
    let idx: HashMap<u32,usize> = masks.iter().enumerate().map(|(i,m)| (*m,i)).collect();
    let words = (masks.len() + 63) >> 6;
    Cols { masks, idx, words } }

#[inline(always)]
fn lead(w: &[u64]) -> Option<usize> {
    for i in (0..w.len()).rev() { if w[i] != 0 {
        return Some((i<<6) | (63 - w[i].leading_zeros() as usize)); } }
    None }

/// Degree-d GF(2) PC.  Returns (refuted, pivots used, peak MB).
fn pc(n: usize, cls: &[[usize;3]], d: usize) -> (bool, usize, f64) {
    let c = build_cols(n, d);
    let ncols = c.masks.len(); let nw = c.words;
    let mut pivot: Vec<i32> = vec![-1; ncols];
    let mut basis: Vec<Vec<u64>> = Vec::new();
    let shifts: Vec<u32> = c.masks.iter().cloned()
        .filter(|m| (m.count_ones() as usize) + 2 <= d).collect();
    for cl in cls {
        let (a,b,cc) = (1u32<<cl[0], 1u32<<cl[1], 1u32<<cl[2]);
        let terms = [0u32, a, b, cc, a|b, b|cc, a|cc];
        for &sh in shifts.iter() {
            let mut r = vec![0u64; nw];
            for &t in terms.iter() {
                let pr = sh | t;
                if (pr.count_ones() as usize) <= d {
                    let j = c.idx[&pr]; r[j>>6] ^= 1u64 << (j & 63); } }
            loop {
                match lead(&r) {
                    None => break,
                    Some(l) => {
                        if pivot[l] >= 0 {
                            let bi = pivot[l] as usize;
                            for k in 0..nw { r[k] ^= basis[bi][k]; }
                        } else {
                            pivot[l] = basis.len() as i32;
                            basis.push(r);
                            break; } } } } } }
    // is the constant 1 in the span?
    let mut t = vec![0u64; nw]; t[0] ^= 1u64;
    loop { match lead(&t) { None => break, Some(l) => {
        if pivot[l] >= 0 { let bi = pivot[l] as usize;
            for k in 0..nw { t[k] ^= basis[bi][k]; } } else { break; } } } }
    let refuted = t.iter().all(|&x| x==0);
    let mb = (basis.len() * nw * 8) as f64 / 1_048_576.0;
    (refuted, basis.len(), mb) }

fn main() {
    println!("faldec v26b - DEGREE DISTRIBUTION OVER MANY INSTANCES, PUSHED TO n = 22\n");
    println!("  v26a gave 4,4,4,5,5,5,5,5 at n = 11..18 on ONE minimal instance per size -- it");
    println!("  stepped once and flattened.  One instance per size cannot separate a step function");
    println!("  from saturation.  This takes the MAXIMUM over many UNSAT in-class instances, which");
    println!("  is the right statistic for a lower bound, and pushes to n = 22.\n");
    let mut rng = Rng(0xD157_2026);
    println!("     n   m   insts   degree distribution         MAX   mean    secs");
    println!("    --  --   -----   -------------------------   ---   ----    ----");
    let mut maxes: Vec<(usize,usize)> = Vec::new();
    for n in 12..=22usize {
        let m = std::cmp::min((4*n)/3,(n*(n-1))/6);
        let want = if n <= 18 { 30 } else { 12 };
        let t0 = Instant::now();
        let mut degs: Vec<usize> = Vec::new();
        let mut tries = 0usize;
        while degs.len() < want && tries < 400000 {
            tries += 1;
            let cls = match gen_retry(n, m, &mut rng) { Some(c)=>c, None=>continue };
            if is_sat(n, &cls) { continue; }
            let mut found = 0usize;
            for d in 2..=6usize { if pc(n,&cls,d).0 { found = d; break; } }
            if found > 0 { degs.push(found); }
            if t0.elapsed().as_secs_f64() > 70.0 { break; }
        }
        if degs.is_empty() { println!("    {:>2}  {:>2}   none", n, m); continue; }
        let mut hist = [0usize; 8];
        for &d in degs.iter() { hist[d] += 1; }
        let mx = *degs.iter().max().unwrap();
        let mean = degs.iter().sum::<usize>() as f64 / degs.len() as f64;
        maxes.push((n, mx));
        let h: String = (2..=6).map(|d| format!("d{}:{:<3} ", d, hist[d])).collect();
        println!("    {:>2}  {:>2}   {:>5}   {:<25}   {:>3}   {:>4.2}    {:>4.1}",
            n, m, degs.len(), h, mx, mean, t0.elapsed().as_secs_f64());
        std::io::stdout().flush().ok();
    }
    println!("\n  MAX degree series: {:?}", maxes);
    if maxes.len() >= 3 {
        let lo = maxes[0]; let hi = maxes[maxes.len()-1];
        println!("  n={} max {} -> n={} max {}: {}", lo.0, lo.1, hi.0, hi.1,
            if hi.1 > lo.1 { "CLIMBING" } else { "FLAT over this range" });
    }
    println!("\nReading.  A max that keeps stepping is the lower-bound witness the inventory routes");
    println!("through.  A max that holds at 5 across ten sizes is evidence of a CEILING, which");
    println!("would mean a bounded-degree method exists and §309's polynomial discovery applies --");
    println!("the one outcome that would reopen the positive route.");
    return; }
#[allow(dead_code)]
fn old_main() {
    println!("faldec v26 - SPARSE DegRevLex BIT-SLICED PC: IS THE DEGREE GROWING?\n");
    println!("  §325.4 collapsed the whole inventory to one question.  v18 measured 4,4,4,5 at");
    println!("  n = 11..14 and then OOMed.  This engine gets past that.\n");
    let mut rng = Rng(0xDE61_2026);
    println!("     n   m   cols(d=5)   min refutation degree   pivots   peak MB   secs");
    println!("    --  --   ---------   ---------------------   ------   -------   ----");
    let mut series: Vec<(usize,usize)> = Vec::new();
    for n in 11..=18usize {
        let m = std::cmp::min((4*n)/3,(n*(n-1))/6);
        // minimally-UNSAT in-class instance
        let mut inst: Option<Vec<[usize;3]>> = None;
        let mut tries = 0;
        while inst.is_none() && tries < 400000 {
            tries += 1;
            if let Some(cl) = gen_retry(n, m, &mut rng) {
                if is_minimal_unsat(n, &cl) { inst = Some(cl); } }
        }
        let cls = match inst { Some(c)=>c, None=>{ println!("    {:>2}  {:>2}   no minimal instance found", n, m); continue } };
        let c5 = build_cols(n,5).masks.len();
        let t0 = Instant::now();
        let mut found = 0usize; let mut piv = 0usize; let mut mb = 0.0;
        for d in 2..=6usize {
            let (r, p, mm) = pc(n, &cls, d);
            if r { found = d; piv = p; mb = mm; break; }
            piv = p; mb = mm;
        }
        let secs = t0.elapsed().as_secs_f64();
        if found > 0 { series.push((n, found)); }
        println!("    {:>2}  {:>2}   {:>9}   {:>21}   {:>6}   {:>7.1}   {:>4.1}",
            n, m, c5, if found>0 {format!("{}", found)} else {"> 6".to_string()}, piv, mb, secs);
        std::io::stdout().flush().ok();
    }
    println!("\n  degree series: {:?}", series);
    if series.len() >= 2 {
        let lo = series[0]; let hi = series[series.len()-1];
        println!("  from n={} (degree {}) to n={} (degree {}): {}",
            lo.0, lo.1, hi.0, hi.1,
            if hi.1 > lo.1 { "DEGREE IS CLIMBING" } else { "degree is FLAT" });
    }
    println!("\nReading.  A climbing degree with no ceiling is the lower-bound witness the whole");
    println!("inventory now routes through.  A degree that FLATTENS is the opposite -- it would");
    println!("mean a bounded-degree method exists and mechanism 3's polynomial discovery applies.");
}

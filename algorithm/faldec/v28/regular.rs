// faldec v28 - THE EXPERIMENT WAS MEASURING THE WRONG INSTANCES.
//
// v26b measured the GF(2) PC refutation degree FLAT AT 5 from n = 14 to 20, and v27 showed the
// UNSAT cores are linear-size and span every variable, so the sub-threshold explanation failed.
// With the class NP-complete in the literature (Linear 4-REGULAR NAE-3-SAT is NP-hard, and
// Positive Linear 4-Disjoint NAE-3-SAT-E4 is NP-complete), a genuine degree ceiling plus §309's
// polynomial fixed-degree discovery would give P = NP.  Something in the experiment is wrong.
//
// It is the generator.  The hardness result is for 4-REGULAR instances -- every variable in
// EXACTLY four clauses, so 3m = 4n exactly.  My generator produced degree AT MOST four, and the
// instances it made are full of degree-2 and degree-3 variables, which are the easy ones: a
// low-degree variable is exactly the cheap satellite that v21 found halves the boundary width.
//
// This generates genuinely 4-REGULAR proper-linear instances by repair-based annealing and
// re-runs the degree probe on them.
// Lean frame: §309, §325.4, §326.
use std::collections::HashMap;
use std::io::Write;

struct Rng(u64);
impl Rng { fn next(&mut self)->u64{let mut x=self.0;x^=x<<13;x^=x>>7;x^=x<<17;self.0=x;x}
           fn below(&mut self,n:usize)->usize{(self.next()%(n as u64)) as usize} }

/// 4-regular proper-linear 3-uniform: every variable in EXACTLY 4 clauses, every pair in <= 1.
/// Built by repair: start from a random 4-regular multiset of triples, then repair collisions.
fn gen_4regular(n: usize, rng: &mut Rng) -> Option<Vec<[usize;3]>> {
    if n % 3 != 0 { return None; }
    let m = 4*n/3;
    for _restart in 0..4000 {
        // configuration model: 4 copies of each variable, shuffled into triples
        let mut stubs: Vec<usize> = (0..n).flat_map(|v| std::iter::repeat(v).take(4)).collect();
        for i in (1..stubs.len()).rev() { let j = rng.below(i+1); stubs.swap(i,j); }
        let mut cls: Vec<[usize;3]> = Vec::with_capacity(m);
        let mut ok = true;
        for t in 0..m {
            let mut v = [stubs[3*t], stubs[3*t+1], stubs[3*t+2]];
            v.sort();
            if v[0]==v[1] || v[1]==v[2] { ok = false; break; }
            cls.push(v);
        }
        if !ok { continue; }
        // repair pair collisions by swapping stubs between clauses
        let mut pairs: HashMap<(usize,usize), usize> = HashMap::new();
        let count_bad = |cls: &Vec<[usize;3]>, pairs: &mut HashMap<(usize,usize),usize>| -> usize {
            pairs.clear();
            for cl in cls.iter() {
                for (a,b) in [(cl[0],cl[1]),(cl[1],cl[2]),(cl[0],cl[2])] {
                    *pairs.entry((a,b)).or_insert(0) += 1; } }
            pairs.values().filter(|&&c| c>1).map(|&c| c-1).sum() };
        let mut bad = count_bad(&cls, &mut pairs);
        let mut steps = 0;
        while bad > 0 && steps < 60000 {
            steps += 1;
            let i = rng.below(m); let j = rng.below(m);
            if i==j { continue; }
            let a = rng.below(3); let b = rng.below(3);
            let mut c2 = cls.clone();
            let tmp = c2[i][a]; c2[i][a] = c2[j][b]; c2[j][b] = tmp;
            c2[i].sort(); c2[j].sort();
            if c2[i][0]==c2[i][1] || c2[i][1]==c2[i][2] { continue; }
            if c2[j][0]==c2[j][1] || c2[j][1]==c2[j][2] { continue; }
            let nb = count_bad(&c2, &mut pairs);
            if nb <= bad { cls = c2; bad = nb; }
        }
        if bad == 0 {
            // verify regularity and linearity
            let mut deg = vec![0usize; n];
            for cl in cls.iter() { for &v in cl.iter() { deg[v] += 1; } }
            if deg.iter().all(|&d| d == 4) { return Some(cls); }
        }
    }
    None }

fn is_sat(n: usize, cls: &[[usize;3]]) -> bool {
    (0u64..(1u64<<n)).any(|x| cls.iter().all(|cl| {
        let (p,q,r)=((x>>cl[0])&1,(x>>cl[1])&1,(x>>cl[2])&1); !(p==q&&q==r) })) }

struct Cols { masks: Vec<u32>, idx: HashMap<u32,usize>, words: usize }
fn build_cols(n: usize, d: usize) -> Cols {
    let mut masks: Vec<u32> = (0u32..(1u32<<n)).filter(|m| (m.count_ones() as usize) <= d).collect();
    masks.sort_by_key(|m| (m.count_ones(), *m));
    let idx: HashMap<u32,usize> = masks.iter().enumerate().map(|(i,m)| (*m,i)).collect();
    let words = (masks.len() + 63) >> 6;
    Cols { masks, idx, words } }
#[inline(always)]
fn lead(w: &[u64]) -> Option<usize> {
    for i in (0..w.len()).rev() { if w[i] != 0 {
        return Some((i<<6) | (63 - w[i].leading_zeros() as usize)); } }
    None }
fn pc(n: usize, cls: &[[usize;3]], d: usize) -> bool {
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
            for &t in terms.iter() { let pr = sh | t;
                if (pr.count_ones() as usize) <= d {
                    let j = c.idx[&pr]; r[j>>6] ^= 1u64 << (j & 63); } }
            loop { match lead(&r) { None => break, Some(l) => {
                if pivot[l] >= 0 { let bi = pivot[l] as usize;
                    for k in 0..nw { r[k] ^= basis[bi][k]; } }
                else { pivot[l] = basis.len() as i32; basis.push(r); break; } } } } } }
    let mut t = vec![0u64; nw]; t[0] ^= 1u64;
    loop { match lead(&t) { None => break, Some(l) => {
        if pivot[l] >= 0 { let bi = pivot[l] as usize;
            for k in 0..nw { t[k] ^= basis[bi][k]; } } else { break; } } } }
    t.iter().all(|&x| x==0) }

fn main() {
    println!("faldec v28 - 4-REGULAR PROPER-LINEAR INSTANCES, THE ACTUALLY NP-HARD CLASS\n");
    println!("  Literature: Linear 4-REGULAR NAE-3-SAT is NP-hard, and Positive Linear 4-Disjoint");
    println!("  NAE-3-SAT-E4 is NP-complete.  REGULAR means EXACTLY four occurrences, so 3m = 4n.");
    println!("  My generator produced degree AT MOST four -- full of degree-2 and degree-3");
    println!("  variables, which v21 showed are exactly the cheap satellites.  Re-running on the");
    println!("  real class.\n");
    println!("     n   m   4-regular found   UNSAT   degree distribution            MAX");
    println!("    --  --   ---------------   -----   ----------------------------   ---");
    let mut rng = Rng(0x4E60_2026);
    let mut maxes: Vec<(usize,usize)> = Vec::new();
    for n in [9usize,12,15,18,21] {
        if n % 3 != 0 { continue; }
        let m = 4*n/3;
        let want = if n <= 15 { 14 } else { 5 };
        let t0 = std::time::Instant::now();
        let (mut got, mut unsat) = (0usize, 0usize);
        let mut degs: Vec<usize> = Vec::new();
        let mut tries = 0usize;
        while got < want && tries < 3000 {
            tries += 1;
            let cls = match gen_4regular(n, &mut rng) { Some(c)=>c, None=>continue };
            got += 1;
            if is_sat(n, &cls) { continue; }
            unsat += 1;
            let mut found = 0usize;
            for d in 2..=7usize { if pc(n,&cls,d) { found = d; break; } }
            if found > 0 { degs.push(found); }
            if t0.elapsed().as_secs_f64() > 95.0 { break; }
        }
        if degs.is_empty() {
            println!("    {:>2}  {:>2}   {:>15}   {:>5}   no UNSAT instance found", n, m, got, unsat);
            continue; }
        let mut hist = [0usize; 9];
        for &d in degs.iter() { hist[d] += 1; }
        let mx = *degs.iter().max().unwrap();
        maxes.push((n, mx));
        let h: String = (2..=7).map(|d| format!("d{}:{} ", d, hist[d])).collect();
        println!("    {:>2}  {:>2}   {:>15}   {:>5}   {:<28}   {:>3}", n, m, got, unsat, h, mx);
        std::io::stdout().flush().ok();
    }
    println!("\n  MAX degree on 4-REGULAR instances: {:?}", maxes);
    println!("\nReading.  If the degree on genuinely 4-regular instances exceeds the flat 5 that");
    println!("degree-at-most-4 instances gave, then v26b was measuring the easy sub-family and the");
    println!("ceiling was an artifact of my generator, not a property of the class.");
}

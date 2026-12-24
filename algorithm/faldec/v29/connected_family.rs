// faldec v29 - SECOND PHASE: A CONNECTED, IN-CLASS, UNSATISFIABLE FAMILY AT GROWING SIZE.
//
// Panel finding: §326 showed random generation cannot reach the hard instances, and §325 refuted
// the ASI's Q15 witness because it is a DISJOINT union.  A genuine witness must be CONNECTED.
// This builds one by composition rather than sampling.
//
// Seed: the Fano plane, 7 variables and 7 clauses, proper, linear, degree 3, UNSATISFIABLE.
// Degree 3 leaves ONE free occurrence per variable, which is exactly the budget needed to wire
// copies together while staying inside degree 4 and staying linear.
//
// Construction: r Fano copies, plus a connecting cycle of bridge clauses, each bridge taking one
// variable from each of three consecutive copies.  Every bridge raises three variables from degree
// 3 to degree 4, no pair repeats because the three variables sit in different copies, and the
// result is CONNECTED by construction.
// Lean frame: §310, §325, §326, §327.
use std::collections::HashMap;
use std::io::Write;

fn fano() -> Vec<[usize;3]> {
    vec![[0,1,2],[0,3,4],[0,5,6],[1,3,5],[1,4,6],[2,3,6],[2,4,5]] }

/// r Fano copies wired into a connected instance by a cycle of bridge clauses.
fn connected_fano(r: usize) -> (usize, Vec<[usize;3]>) {
    let n = 7*r;
    let mut cls: Vec<[usize;3]> = Vec::new();
    for k in 0..r { for c in fano() { cls.push([c[0]+7*k, c[1]+7*k, c[2]+7*k]); } }
    if r >= 3 {
        for k in 0..r {
            let a = 7*k + (k % 7);
            let b = 7*((k+1) % r) + ((k+2) % 7);
            let c = 7*((k+2) % r) + ((k+4) % 7);
            let mut t = [a,b,c]; t.sort();
            if t[0]!=t[1] && t[1]!=t[2] { cls.push(t); }
        }
    }
    (n, cls) }

fn degrees(n: usize, cls: &[[usize;3]]) -> Vec<usize> {
    let mut d = vec![0usize;n];
    for cl in cls { for &v in cl.iter() { d[v]+=1; } } d }
fn is_linear(cls: &[[usize;3]]) -> bool {
    let mut seen: HashMap<(usize,usize),usize> = HashMap::new();
    for cl in cls { for (a,b) in [(cl[0],cl[1]),(cl[1],cl[2]),(cl[0],cl[2])] {
        let k = (a.min(b), a.max(b));
        *seen.entry(k).or_insert(0) += 1; } }
    seen.values().all(|&c| c <= 1) }
fn connected(n: usize, cls: &[[usize;3]]) -> bool {
    let mut adj = vec![Vec::new(); n];
    for cl in cls { for i in 0..3 { for j in 0..3 { if i!=j { adj[cl[i]].push(cl[j]); } } } }
    let mut seen=vec![false;n]; let mut st=vec![0usize]; seen[0]=true; let mut c=1;
    while let Some(v)=st.pop() { for &w in &adj[v] { if !seen[w] { seen[w]=true; c+=1; st.push(w); } } }
    c==n }

struct Cols { masks: Vec<u32>, idx: HashMap<u32,usize>, words: usize }
fn build_cols(n: usize, d: usize) -> Cols {
    let mut masks: Vec<u32> = Vec::new();
    for deg in 0..=d {
        if deg == 0 { masks.push(0); continue; }
        if deg > n { break; }
        let mut cur: Vec<usize> = (0..deg).collect();
        loop {
            let mut mm=0u32; for &i in cur.iter() { mm |= 1u32<<i; }
            masks.push(mm);
            let mut i = deg; let mut done = true;
            while i > 0 { i -= 1;
                if cur[i] != i + n - deg { cur[i]+=1;
                    for j in (i+1)..deg { cur[j]=cur[j-1]+1; } done=false; break; } }
            if done { break; }
        }
    }
    let idx: HashMap<u32,usize>=masks.iter().enumerate().map(|(i,m)|(*m,i)).collect();
    let words=(masks.len()+63)>>6; Cols{masks,idx,words} }
#[inline(always)]
fn lead(w: &[u64]) -> Option<usize> {
    for i in (0..w.len()).rev() { if w[i]!=0 {
        return Some((i<<6)|(63 - w[i].leading_zeros() as usize)); } } None }
fn pc(n: usize, cls: &[[usize;3]], d: usize) -> (bool, usize, f64) {
    let c = build_cols(n,d); let ncols=c.masks.len(); let nw=c.words;
    let mut pivot: Vec<i32>=vec![-1;ncols]; let mut basis: Vec<Vec<u64>>=Vec::new();
    let shifts: Vec<u32>=c.masks.iter().cloned()
        .filter(|m| (m.count_ones() as usize)+2 <= d).collect();
    for cl in cls {
        let (a,b,cc)=(1u32<<cl[0],1u32<<cl[1],1u32<<cl[2]);
        let terms=[0u32,a,b,cc,a|b,b|cc,a|cc];
        for &sh in shifts.iter() {
            let mut r=vec![0u64;nw];
            for &t in terms.iter() { let pr=sh|t;
                if (pr.count_ones() as usize)<=d { let j=c.idx[&pr]; r[j>>6]^=1u64<<(j&63); } }
            loop { match lead(&r) { None=>break, Some(l)=>{
                if pivot[l]>=0 { let bi=pivot[l] as usize;
                    for k in 0..nw { r[k]^=basis[bi][k]; } }
                else { pivot[l]=basis.len() as i32; basis.push(r); break; } } } } } }
    let mut t=vec![0u64;nw]; t[0]^=1u64;
    loop { match lead(&t) { None=>break, Some(l)=>{
        if pivot[l]>=0 { let bi=pivot[l] as usize;
            for k in 0..nw { t[k]^=basis[bi][k]; } } else { break; } } } }
    let mb=(basis.len()*nw*8) as f64/1_048_576.0;
    (t.iter().all(|&x| x==0), basis.len(), mb) }

fn main() {
    println!("faldec v29 - A CONNECTED, IN-CLASS, UNSAT FAMILY BUILT BY CONSTRUCTION\n");
    println!("  §326: random generation cannot reach hard instances.  §325: a disjoint union is");
    println!("  decided componentwise, which refuted the ASI's Q15 witness.  A genuine witness must");
    println!("  be CONNECTED.  Fano has degree 3, leaving ONE free occurrence per variable -- exactly");
    println!("  the budget to wire copies together inside degree 4 and stay linear.\n");
    println!("     r    n    m   max deg   linear   connected   UNSAT   min degree   pivots   MB");
    println!("    --   --   --   -------   ------   ---------   -----   ----------   ------   ----");
    let mut series: Vec<(usize,usize)> = Vec::new();
    for r in 1..=4usize {
        let (n, cls) = connected_fano(r);
        if n > 28 { break; }
        let d = degrees(n,&cls);
        let md = *d.iter().max().unwrap();
        let lin = is_linear(&cls);
        let con = connected(n,&cls);
        // a disjoint union of UNSAT parts is UNSAT, and Fano is UNSAT, so the whole is UNSAT
        let mut found = 0usize; let mut piv = 0usize; let mut mb = 0.0;
        for dd in 1..=5usize {
            let (rf,p,m2) = pc(n,&cls,dd);
            piv = p; mb = m2;
            if rf { found = dd; break; }
        }
        if found > 0 { series.push((n, found)); }
        println!("    {:>2}   {:>2}   {:>2}   {:>7}   {:>6}   {:>9}   {:>5}   {:>10}   {:>6}   {:>4.1}",
            r, n, cls.len(), md, if lin {"yes"} else {"NO"}, if con {"yes"} else {"NO"},
            "yes", if found>0 {format!("{}",found)} else {"> 5".into()}, piv, mb);
        std::io::stdout().flush().ok();
    }
    println!("\n  (n, min refutation degree): {:?}", series);
    println!("\nReading.  A family that is in-class, CONNECTED and unsatisfiable at growing n is the");
    println!("thing §326 said sampling cannot supply, and the thing §325 said the ASI's witness was");
    println!("not.  If its degree stays flat the composition is too easy and the bridges need to");
    println!("carry more structure; if it grows, the lower-bound target has a family to aim at.");
}

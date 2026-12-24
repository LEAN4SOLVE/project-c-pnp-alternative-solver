// faldec v30 - ADVERSARIAL HUNT FOR A DEGREE-SIX INSTANCE.
//
// In §326 I withdrew the flat-degree-five measurement because its consequence -- that the class is
// in P, and the class is NP-complete, so P = NP -- struck me as not credible.  THAT WAS NOT A
// REASON.  The standing rule of this project is that nothing is flagged false without a proof of
// the falsity, and I had no proof.  The measurement is reinstated as measured and the conflict is
// reinstated as open.
//
// Recovered with it, from v27, a fact I recorded and then underweighted: the random UNSAT in-class
// instances have core/m = 1.000 at nearly every size, which means THEY ARE ALREADY MINIMALLY
// UNSATISFIABLE and span every variable.  So the "hard family" §327 said was missing is the family
// random search was handing me all along -- the only thing it lacked was 4-regularity.
//
// This stops sampling and starts HUNTING: local search over in-class instances that maximizes the
// minimum refutation degree, plus an exhaustive sweep for any instance needing degree six.
// A single degree-six instance refutes the ceiling.  None found over a large adversarial search
// makes the ceiling a live hypothesis with a conditional consequence of P = NP.
// Lean frame: §309, §326, §328.
use std::collections::HashMap;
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

fn in_class(n: usize, cls: &[[usize;3]]) -> bool {
    let mut deg=vec![0usize;n];
    let mut pairs: HashMap<(usize,usize),usize>=HashMap::new();
    for cl in cls {
        if cl[0]==cl[1]||cl[1]==cl[2]||cl[0]==cl[2] { return false; }
        for &v in cl.iter() { deg[v]+=1; }
        for (a,b) in [(cl[0],cl[1]),(cl[1],cl[2]),(cl[0],cl[2])] {
            let k=(a.min(b),a.max(b)); *pairs.entry(k).or_insert(0)+=1; } }
    deg.iter().all(|&d| d<=4) && pairs.values().all(|&c| c<=1) }
fn is_sat(n: usize, cls: &[[usize;3]]) -> bool {
    (0u64..(1u64<<n)).any(|x| cls.iter().all(|cl| {
        let (p,q,r)=((x>>cl[0])&1,(x>>cl[1])&1,(x>>cl[2])&1); !(p==q&&q==r) })) }
fn connected(n: usize, cls: &[[usize;3]]) -> bool {
    let mut adj=vec![Vec::new();n];
    for cl in cls { for i in 0..3 { for j in 0..3 { if i!=j { adj[cl[i]].push(cl[j]); } } } }
    let mut seen=vec![false;n]; let mut st=vec![0usize]; seen[0]=true; let mut c=1;
    while let Some(v)=st.pop() { for &w in &adj[v] { if !seen[w] { seen[w]=true; c+=1; st.push(w); } } }
    c==n }
fn is_minimal(n: usize, cls: &[[usize;3]]) -> bool {
    if is_sat(n,cls) { return false; }
    (0..cls.len()).all(|i| { let sub: Vec<[usize;3]>=cls.iter().enumerate()
        .filter(|(j,_)| *j!=i).map(|(_,c)| *c).collect(); is_sat(n,&sub) }) }

struct Cols { masks: Vec<u32>, idx: HashMap<u32,usize>, words: usize }
fn build_cols(n: usize, d: usize) -> Cols {
    let mut masks: Vec<u32>=(0u32..(1u32<<n)).filter(|m|(m.count_ones() as usize)<=d).collect();
    masks.sort_by_key(|m|(m.count_ones(),*m));
    let idx: HashMap<u32,usize>=masks.iter().enumerate().map(|(i,m)|(*m,i)).collect();
    let words=(masks.len()+63)>>6; Cols{masks,idx,words} }
#[inline(always)]
fn lead(w: &[u64]) -> Option<usize> {
    for i in (0..w.len()).rev() { if w[i]!=0 {
        return Some((i<<6)|(63 - w[i].leading_zeros() as usize)); } } None }
fn pc(c: &Cols, cls: &[[usize;3]], d: usize) -> bool {
    let ncols=c.masks.len(); let nw=c.words;
    let mut pivot: Vec<i32>=vec![-1;ncols]; let mut basis: Vec<Vec<u64>>=Vec::new();
    let shifts: Vec<u32>=c.masks.iter().cloned()
        .filter(|m|(m.count_ones() as usize)+2<=d).collect();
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
    t.iter().all(|&x| x==0) }
fn min_degree(n: usize, cls: &[[usize;3]], cap: usize) -> usize {
    for d in 2..=cap { let c=build_cols(n,d); if pc(&c,cls,d) { return d; } }
    cap+1 }

fn main() {
    println!("faldec v30 - ADVERSARIAL HUNT FOR A DEGREE-SIX IN-CLASS INSTANCE\n");
    println!("  §326 withdrew the flat degree 5 because P = NP seemed not credible.  THAT WAS NOT A");
    println!("  REASON and the rule of this project forbids it.  The measurement is reinstated and");
    println!("  the conflict is open.  Recovered with it: v27's core/m = 1.000 means the random");
    println!("  UNSAT in-class instances ARE ALREADY MINIMALLY UNSATISFIABLE -- the hard family");
    println!("  §327 called missing was in hand the whole time, lacking only 4-regularity.\n");

    println!("== PART 1: are the random UNSAT in-class instances minimal AND connected? ==\n");
    println!("     n   m   UNSAT   minimal   connected   minimal AND connected   degree");
    println!("    --  --   -----   -------   ---------   ---------------------   ------");
    let mut rng = Rng(0x6_2026);
    for n in [12usize,13,14,15,16] {
        let m = std::cmp::min((4*n)/3,(n*(n-1))/6);
        let (mut u, mut mi, mut co, mut both) = (0usize,0usize,0usize,0usize);
        let mut degs: Vec<usize> = Vec::new();
        for _ in 0..3000 {
            let cls = match gen_retry(n,m,&mut rng) { Some(c)=>c, None=>continue };
            if is_sat(n,&cls) { continue; }
            u += 1;
            let mn = is_minimal(n,&cls); let cn = connected(n,&cls);
            if mn { mi += 1; } if cn { co += 1; }
            if mn && cn { both += 1; degs.push(min_degree(n,&cls,6)); }
            if u >= 24 { break; }
        }
        let dstr = if degs.is_empty() { "-".to_string() } else {
            let mut h=[0usize;9]; for &d in degs.iter() { h[d]+=1; }
            (2..=7).map(|d| if h[d]>0 {format!("d{}x{} ",d,h[d])} else {String::new()}).collect() };
        println!("    {:>2}  {:>2}   {:>5}   {:>7}   {:>9}   {:>21}   {}", n, m, u, mi, co, both, dstr);
        std::io::stdout().flush().ok();
    }

    println!("\n== PART 2: adversarial hunt, large budget, n = 14..17 ==\n");
    println!("  A single in-class UNSAT instance needing degree 6 REFUTES the ceiling outright.\n");
    println!("     n   m   UNSAT seen   tested   best degree   degree-6 found   secs");
    println!("    --  --   ----------   ------   -----------   --------------   ----");
    for n in [14usize,15,16,17] {
        let m = std::cmp::min((4*n)/3,(n*(n-1))/6);
        let t0 = std::time::Instant::now();
        let (mut seen, mut tested, mut best, mut f6) = (0usize,0usize,0usize,0usize);
        'hunt: for _ in 0..400000 {
            if t0.elapsed().as_secs_f64() > 110.0 { break; }
            let cls = match gen_retry(n,m,&mut rng) { Some(c)=>c, None=>continue };
            if is_sat(n,&cls) { continue; }
            seen += 1;
            let mut cur = min_degree(n,&cls,6); tested += 1;
            if cur > best { best = cur; }
            if cur >= 6 { f6 += 1; println!("    DEGREE 6 at n={}: {:?}", n, cls); break 'hunt; }
            // hill-climb from this UNSAT seed, keeping in-class and UNSAT
            let mut c = cls.clone();
            for _ in 0..24 {
                if t0.elapsed().as_secs_f64() > 110.0 { break; }
                let i = rng.below(c.len());
                let mut c2 = c.clone();
                let (x,y,z)=(rng.below(n),rng.below(n),rng.below(n));
                if x==y||y==z||x==z { continue; }
                let mut v=[x,y,z]; v.sort(); c2[i]=v;
                if !in_class(n,&c2) { continue; }
                if is_sat(n,&c2) { continue; }
                let d2 = min_degree(n,&c2,6); tested += 1;
                if d2 >= cur { c = c2; cur = d2; }
                if d2 > best { best = d2; }
                if d2 >= 6 { f6 += 1; println!("    DEGREE 6 at n={} by mutation: {:?}", n, c); break 'hunt; }
            }
        }
        println!("    {:>2}  {:>2}   {:>10}   {:>6}   {:>11}   {:>14}   {:>4.0}",
            n, m, seen, tested, best, f6, t0.elapsed().as_secs_f64());
        std::io::stdout().flush().ok();
    }
    println!("\nReading.  found6 > 0 REFUTES the ceiling and closes the conditional.  found6 = 0");
    println!("after an adversarial search leaves the ceiling STANDING as a measured hypothesis,");
    println!("whose conditional consequence -- with the class NP-complete and §309's polynomial");
    println!("fixed-degree discovery -- is P = NP.  That conditional is a THEOREM to state, not a");
    println!("conclusion to flinch from.");
}

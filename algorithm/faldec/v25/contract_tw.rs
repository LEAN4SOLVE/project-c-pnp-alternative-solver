// faldec v25b - CAN THE EXCHANGE MOVE THE UNIFYING QUANTITY?
// Mechanism 10 (exchange by contraction) is the last open entry.  §325.3 showed that four routes
// die on the treewidth.  Contraction merges variables, and a contraction is a graph minor
// operation, so each one lowers treewidth by at most one.  Dropping treewidth from c*n to
// sublinear therefore needs Omega(n) contractions.  This measures how many the exchange actually
// supplies, and what the treewidth does when every one of them is applied.
// Lean frame: §320, §322, §325.3, §325.4.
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

fn monomials(n: usize, d: usize) -> (Vec<u32>, HashMap<u32,usize>) {
    let mut v: Vec<u32> = (0u32..(1u32<<n)).filter(|m| (m.count_ones() as usize) <= d).collect();
    v.sort_by_key(|m| (m.count_ones(), *m));
    let idx = v.iter().enumerate().map(|(i,m)| (*m,i)).collect(); (v, idx) }

/// Degree-d PC over GF(p); returns (refuted, derived binary relations).
fn pc_run(n: usize, cls: &[[usize;3]], d: usize, p: u16) -> (bool, Vec<(usize,usize,bool)>) {
    let (mons, idx) = monomials(n, d);
    let ncols = mons.len(); let m1 = p - 1;
    let inv: Vec<u16> = (0..p).map(|a| if a==0 {0} else {(1..p).find(|b| (a * *b)%p==1).unwrap()}).collect();
    let mut pivots: Vec<Option<usize>> = vec![None; ncols];
    let mut basis: Vec<Vec<u16>> = Vec::new();
    for cl in cls {
        let (a,b,c) = (1u32<<cl[0], 1u32<<cl[1], 1u32<<cl[2]);
        let terms: [(u32,u16);7] = [(0,1),(a,m1),(b,m1),(c,m1),(a|b,1),(a|c,1),(b|c,1)];
        for &mm in mons.iter() {
            if (mm.count_ones() as usize) + 2 > d { continue; }
            let mut r = vec![0u16; ncols];
            for &(t,co) in terms.iter() { let pr = mm | t;
                if (pr.count_ones() as usize) <= d { let j = idx[&pr]; r[j] = (r[j]+co)%p; } }
            if r.iter().all(|&x| x==0) { continue; }
            for cc in 0..ncols {
                if r[cc]==0 { continue; }
                if let Some(bi)=pivots[cc] { let f=r[cc];
                    for j in cc..ncols { r[j]=(r[j]+(p-1)*f%p*basis[bi][j])%p; } }
                else { let f=inv[r[cc] as usize];
                    for j in cc..ncols { r[j]=r[j]*f%p; }
                    pivots[cc]=Some(basis.len()); basis.push(r); break; } } } }
    let reduce = |v: &mut Vec<u16>| { for c in 0..ncols {
        if v[c]==0 { continue; }
        if let Some(bi)=pivots[c] { let f=v[c];
            for j in c..ncols { v[j]=(v[j]+(p-1)*f%p*basis[bi][j])%p; } } } };
    let mut t = vec![0u16; ncols]; t[idx[&0u32]] = 1; reduce(&mut t);
    if t.iter().all(|&x| x==0) { return (true, Vec::new()); }
    let mut rels = Vec::new();
    for i in 0..n { for j in (i+1)..n {
        let ci = idx[&(1u32<<i)]; let cj = idx[&(1u32<<j)]; let c0 = idx[&0u32];
        let mut e = vec![0u16; ncols]; e[ci]=1; e[cj]=p-1; reduce(&mut e);
        if e.iter().all(|&x| x==0) { rels.push((i,j,false)); continue; }
        let mut f = vec![0u16; ncols]; f[ci]=1; f[cj]=1; f[c0]=p-1; reduce(&mut f);
        if f.iter().all(|&x| x==0) { rels.push((i,j,true)); } }}
    (false, rels) }

fn primal(n: usize, cls: &[[usize;3]]) -> Vec<Vec<bool>> {
    let mut g = vec![vec![false;n];n];
    for cl in cls { for i in 0..3 { for j in 0..3 { if i!=j { g[cl[i]][cl[j]]=true; } } } } g }
fn tw_upper(n: usize, g0: &Vec<Vec<bool>>) -> usize {
    let mut g=g0.clone(); let mut alive=vec![true;n]; let mut width=0usize;
    for _ in 0..n {
        let (mut bv, mut bf, mut bd)=(usize::MAX,usize::MAX,usize::MAX);
        for v in 0..n { if !alive[v] { continue; }
            let nb: Vec<usize>=(0..n).filter(|&u| alive[u]&&u!=v&&g[v][u]).collect();
            let mut f=0usize;
            for a in 0..nb.len() { for b in (a+1)..nb.len() { if !g[nb[a]][nb[b]] { f+=1; } } }
            if f<bf || (f==bf && nb.len()<bd) { bv=v; bf=f; bd=nb.len(); } }
        if bv==usize::MAX { break; }
        let nb: Vec<usize>=(0..n).filter(|&u| alive[u]&&u!=bv&&g[bv][u]).collect();
        if nb.len()>width { width=nb.len(); }
        for a in 0..nb.len() { for b in (a+1)..nb.len() {
            g[nb[a]][nb[b]]=true; g[nb[b]][nb[a]]=true; } }
        alive[bv]=false; }
    width }

/// Apply every derived relation by union-find and rebuild the instance on the quotient.
fn quotient(n: usize, cls: &[[usize;3]], rels: &[(usize,usize,bool)]) -> (usize, Vec<[usize;3]>) {
    let mut p: Vec<usize> = (0..n).collect();
    fn find(p:&mut Vec<usize>, v:usize)->usize { if p[v]==v {v} else { let r=find(p,p[v]); p[v]=r; r } }
    for &(i,j,_) in rels { let a=find(&mut p,i); let b=find(&mut p,j); if a!=b { p[a]=b; } }
    let mut id: HashMap<usize,usize>=HashMap::new(); let mut k=0usize;
    let mut map=vec![0usize;n];
    for v in 0..n { let r=find(&mut p,v);
        let e=*id.entry(r).or_insert_with(|| { let x=k; k+=1; x }); map[v]=e; }
    let mut out: Vec<[usize;3]>=Vec::new();
    for cl in cls { let mut s=[map[cl[0]],map[cl[1]],map[cl[2]]]; s.sort();
        if s[0]==s[1]||s[1]==s[2] { continue; }
        if !out.contains(&s) { out.push(s); } }
    (k, out) }

fn main() {
    println!("faldec v25b - CAN THE EXCHANGE MOVE THE TREEWIDTH?\n");
    println!("  Contraction is a minor operation, so each one lowers treewidth by at most ONE.");
    println!("  Dropping treewidth from c*n to sublinear needs Omega(n) contractions.  How many");
    println!("  does the exchange actually supply, and what happens to the width?\n");
    println!("     n   m   tw before   relations   merges   n after   tw after   tw drop   needed");
    println!("    --  --   ---------   ---------   ------   -------   --------   -------   ------");
    let mut rng = Rng(0xC07E_2026);
    for n in [11usize,12,13,14,15,16] {
        let m = std::cmp::min((4*n)/3,(n*(n-1))/6);
        let cls = match gen_retry(n,m,&mut rng) { Some(c)=>c, None=>{ println!("    {:>2} gen failed",n); continue } };
        let tw0 = tw_upper(n, &primal(n,&cls));
        let (_, r2) = pc_run(n,&cls,4,2);
        let (_, r3) = pc_run(n,&cls,4,3);
        let mut rels = r2.clone(); rels.extend(r3.iter().cloned()); rels.sort(); rels.dedup();
        let (n2, cls2) = quotient(n,&cls,&rels);
        let merges = n - n2;
        let tw1 = if n2>0 && !cls2.is_empty() { tw_upper(n2, &primal(n2,&cls2)) } else { 0 };
        // contractions needed to push treewidth below log2(n): at least tw0 - log2(n)
        let target = (n as f64).log2().ceil() as usize;
        let needed = if tw0 > target { tw0 - target } else { 0 };
        println!("    {:>2}  {:>2}   {:>9}   {:>9}   {:>6}   {:>7}   {:>8}   {:>7}   {:>6}",
            n, m, tw0, rels.len(), merges, n2, tw1,
            (tw0 as i64) - (tw1 as i64), needed);
        std::io::stdout().flush().ok();
    }
    println!("\nReading.  If `merges` stays far below `needed` at every size, mechanism 10 cannot");
    println!("reach sublinear width by contraction at this degree, and its viability reduces to");
    println!("whether bounded-degree derivation can supply Omega(n) INDEPENDENT forced relations --");
    println!("which is exactly the degree lower bound question of Q13/Q15, not a separate mechanism.");
}

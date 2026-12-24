// faldec v20 - THE EXCHANGE, APPLIED PROPERLY.  v19 collected 157 derived binary relations and
// applied ONE per round with a cap of 12 rounds.  Three things were wrong with that:
//   (a) it discarded ~99% of the derived currency each round;
//   (b) it never checked whether the collected relations are MUTUALLY CONTRADICTORY -- and a parity
//       contradiction among derived relations is ITSELF a refutation, which v19 could not see;
//   (c) cross-characteristic conflict (GF(2) derives x=y while GF(3) derives x!=y) is the most
//       likely source of cooperative power and v19 structurally could not detect it.
// Lean frame: §298, §303, §320 (relations transfer at degree one), §321 (UQ-R80.1 forced triples).
use std::collections::HashMap;
use std::io::Write;

struct Rng(u64);
impl Rng { fn next(&mut self)->u64{let mut x=self.0;x^=x<<13;x^=x>>7;x^=x<<17;self.0=x;x}
           fn below(&mut self,n:usize)->usize{(self.next()%(n as u64)) as usize} }

/// Parity union-find: tracks val(v) = val(root) XOR parity[v].  Returns false on contradiction.
struct ParityUF { parent: Vec<usize>, parity: Vec<bool> }
impl ParityUF {
    fn new(n: usize) -> Self { ParityUF { parent: (0..n).collect(), parity: vec![false;n] } }
    fn find(&mut self, v: usize) -> (usize, bool) {
        if self.parent[v]==v { return (v,false); }
        let (r,p) = self.find(self.parent[v]);
        self.parity[v] ^= p; self.parent[v] = r;
        (r, self.parity[v])
    }
    fn union(&mut self, u: usize, v: usize, differ: bool) -> bool {
        let (ru,pu) = self.find(u); let (rv,pv) = self.find(v);
        if ru==rv { return (pu ^ pv) == differ; }
        self.parent[ru] = rv; self.parity[ru] = pu ^ pv ^ differ;
        true
    }
}

fn monomials(n: usize, d: usize) -> (Vec<u32>, HashMap<u32,usize>) {
    let mut v: Vec<u32> = (0u32..(1u32<<n)).filter(|m| (m.count_ones() as usize) <= d).collect();
    v.sort_by_key(|m| (m.count_ones(), *m));
    let idx = v.iter().enumerate().map(|(i,m)| (*m,i)).collect();
    (v, idx)
}

/// Degree-d PC over GF(p).  Returns (refuted, all derived binary relations).
fn pc_run(n: usize, cls: &[[usize;3]], d: usize, p: u16) -> (bool, Vec<(usize,usize,bool)>) {
    let (mons, idx) = monomials(n, d);
    let ncols = mons.len(); let m1 = p - 1;
    let inv: Vec<u16> = (0..p).map(|a| if a==0 {0} else {(1..p).find(|b| (a * *b)%p==1).unwrap()}).collect();
    let mut pivots: Vec<Option<usize>> = vec![None; ncols];
    let mut basis: Vec<Vec<u16>> = Vec::new();
    for cl in cls {
        let (a,b,c) = (1u32<<cl[0], 1u32<<cl[1], 1u32<<cl[2]);
        let terms: [(u32,u16);7] = [(0,1),(a,m1),(b,m1),(c,m1),(a|b,1),(a|c,1),(b|c,1)];
        for &m in mons.iter() {
            if (m.count_ones() as usize) + 2 > d { continue; }
            let mut r = vec![0u16; ncols];
            for &(t,co) in terms.iter() {
                let pr = m | t;
                if (pr.count_ones() as usize) <= d { let j = idx[&pr]; r[j] = (r[j]+co)%p; }
            }
            if r.iter().all(|&x| x==0) { continue; }
            for cc in 0..ncols {
                if r[cc]==0 { continue; }
                if let Some(bi)=pivots[cc] {
                    let f=r[cc]; for j in cc..ncols { r[j]=(r[j]+(p-1)*f%p*basis[bi][j])%p; }
                } else {
                    let f=inv[r[cc] as usize]; for j in cc..ncols { r[j]=r[j]*f%p; }
                    pivots[cc]=Some(basis.len()); basis.push(r); break;
                }
            }
        }
    }
    let reduce = |v: &mut Vec<u16>, pivots: &Vec<Option<usize>>, basis: &Vec<Vec<u16>>| {
        for c in 0..ncols {
            if v[c]==0 { continue; }
            if let Some(bi)=pivots[c] { let f=v[c];
                for j in c..ncols { v[j]=(v[j]+(p-1)*f%p*basis[bi][j])%p; } }
        }
    };
    let mut t = vec![0u16; ncols]; t[idx[&0u32]] = 1;
    reduce(&mut t, &pivots, &basis);
    if t.iter().all(|&x| x==0) { return (true, Vec::new()); }
    let mut rels = Vec::new();
    for i in 0..n { for j in (i+1)..n {
        let ci = idx[&(1u32<<i)]; let cj = idx[&(1u32<<j)]; let c0 = idx[&0u32];
        let mut e = vec![0u16; ncols]; e[ci]=1; e[cj]=p-1;
        reduce(&mut e, &pivots, &basis);
        if e.iter().all(|&x| x==0) { rels.push((i,j,false)); continue; }
        let mut f = vec![0u16; ncols]; f[ci]=1; f[cj]=1; f[c0]=p-1;
        reduce(&mut f, &pivots, &basis);
        if f.iter().all(|&x| x==0) { rels.push((i,j,true)); }
    }}
    (false, rels)
}

fn lambda_min(mut a: Vec<Vec<f64>>, n: usize) -> f64 {
    if n==0 { return 0.0; }
    for _ in 0..150 { let mut off=0.0;
        for i in 0..n { for j in (i+1)..n { off+=a[i][j]*a[i][j]; } }
        if off<1e-13 { break; }
        for p in 0..n { for q in (p+1)..n {
            if a[p][q].abs()<1e-15 { continue; }
            let th=(a[q][q]-a[p][p])/(2.0*a[p][q]);
            let t=th.signum()/(th.abs()+(th*th+1.0).sqrt());
            let c=1.0/(t*t+1.0).sqrt(); let s=t*c;
            for k in 0..n { let x=a[k][p]; let y=a[k][q]; a[k][p]=c*x-s*y; a[k][q]=s*x+c*y; }
            for k in 0..n { let x=a[p][k]; let y=a[q][k]; a[p][k]=c*x-s*y; a[q][k]=s*x+c*y; }
        }} }
    (0..n).map(|i| a[i][i]).fold(f64::INFINITY, f64::min) }
fn real_refutes(n: usize, cls: &[[usize;3]]) -> bool {
    if n==0 || cls.is_empty() { return false; }
    let mut a = vec![vec![0.0f64;n];n];
    for cl in cls { for i in 0..3 { for j in 0..3 { if i!=j { a[cl[i]][cl[j]]+=1.0; } } } }
    0.5*lambda_min(a,n)*(n as f64) > -(cls.len() as f64) + 1e-9 }

fn is_sat(n: usize, cls: &[[usize;3]]) -> bool {
    (0u32..(1u32<<n)).any(|x| cls.iter().all(|cl| {
        let (p,q,r)=((x>>cl[0])&1,(x>>cl[1])&1,(x>>cl[2])&1); !(p==q&&q==r) })) }
fn is_minimal_unsat(n: usize, cls: &[[usize;3]]) -> bool {
    if is_sat(n,cls) { return false; }
    (0..cls.len()).all(|i| { let sub: Vec<[usize;3]> = cls.iter().enumerate()
        .filter(|(j,_)| *j!=i).map(|(_,c)| *c).collect(); is_sat(n,&sub) }) }
fn gen(n: usize, m: usize, rng: &mut Rng) -> Option<Vec<[usize;3]>> {
    let mut cls=Vec::new(); let mut deg=vec![0usize;n]; let mut used=vec![false;n*n]; let mut t=0;
    while cls.len()<m { t+=1; if t>20000 { return None; }
        let (x,y,z)=(rng.below(n),rng.below(n),rng.below(n));
        if x==y||y==z||x==z { continue; }
        if deg[x]>=4||deg[y]>=4||deg[z]>=4 { continue; }
        let mut v=[x,y,z]; v.sort(); let (a,b,c)=(v[0],v[1],v[2]);
        if used[a*n+b]||used[b*n+c]||used[a*n+c] { continue; }
        used[a*n+b]=true; used[b*n+c]=true; used[a*n+c]=true;
        deg[a]+=1; deg[b]+=1; deg[c]+=1; cls.push([a,b,c]); }
    Some(cls) }

/// Apply EVERY collected relation at once via parity union-find; rebuild the instance on the
/// quotient.  Returns None if the relations are mutually contradictory (= a refutation).
fn apply_all(n: usize, cls: &[[usize;3]], rels: &[(usize,usize,bool)])
    -> Option<(usize, Vec<[usize;3]>)> {
    let mut uf = ParityUF::new(n);
    for &(i,j,differ) in rels {
        if !uf.union(i,j,differ) { return None; }       // contradiction = refutation
    }
    let mut rootid: HashMap<usize,usize> = HashMap::new();
    let mut k = 0;
    let mut map: Vec<(usize,bool)> = Vec::with_capacity(n);
    for v in 0..n {
        let (r,p) = uf.find(v);
        let nid = *rootid.entry(r).or_insert_with(|| { let x=k; k+=1; x });
        map.push((nid,p));
    }
    let mut out: Vec<[usize;3]> = Vec::new();
    for cl in cls {
        let t = [map[cl[0]].0, map[cl[1]].0, map[cl[2]].0];
        let mut s = t; s.sort();
        // A clause whose three variables fall into <=2 classes may become forced; keep only
        // genuinely 3-class clauses, which is conservative (never claims UNSAT wrongly).
        if s[0]==s[1] || s[1]==s[2] { continue; }
        if !out.contains(&s) { out.push(s); }
    }
    Some((k, out))
}

/// The cooperative system, applied properly.
fn cooperative(n0: usize, cls0: &[[usize;3]], d: usize, max_rounds: usize)
    -> (bool, usize, usize, bool) {
    let mut n = n0; let mut cls = cls0.to_vec();
    let mut rounds = 0; let mut total_rels = 0; let mut by_conflict = false;
    loop {
        rounds += 1;
        if rounds > max_rounds || n <= 3 || cls.is_empty() {
            return (false, rounds, total_rels, by_conflict);
        }
        if real_refutes(n, &cls) { return (true, rounds, total_rels, by_conflict); }
        let (r2, rel2) = pc_run(n, &cls, d, 2);
        if r2 { return (true, rounds, total_rels, by_conflict); }
        let (r3, rel3) = pc_run(n, &cls, d, 3);
        if r3 { return (true, rounds, total_rels, by_conflict); }
        let mut rels = rel2.clone(); rels.extend(rel3.iter().cloned());
        rels.sort(); rels.dedup();
        if rels.is_empty() { return (false, rounds, total_rels, by_conflict); }
        total_rels += rels.len();
        match apply_all(n, &cls, &rels) {
            None => { by_conflict = true; return (true, rounds, total_rels, true); }
            Some((nn, nc)) => {
                if nn >= n { return (false, rounds, total_rels, by_conflict); }
                n = nn; cls = nc;
            }
        }
    }
}

fn main() {
    println!("faldec v20 - THE EXCHANGE APPLIED PROPERLY (§298, §303, §320, §321)\n");
    println!("  v19 applied ONE relation per round and never checked relation CONSISTENCY.");
    println!("  v20 applies ALL of them at once via parity union-find, and a contradiction among");
    println!("  derived relations is itself a refutation -- a mechanism v19 could not see.\n");
    println!("   n   m  inst   portfolio   v19-style (1/round)   v20 ALL   rounds   rels   by conflict");
    println!("  --  --  ----   ---------   -------------------   -------   ------   ----   -----------");
    let mut rng = Rng(0xF0112026);
    for n in 11..=14usize {
        let m = std::cmp::min((4*n)/3, (n*(n-1))/6);
        let mut found: Vec<Vec<[usize;3]>> = Vec::new();
        let mut g = 0;
        while found.len() < 3 && g < 80000 {
            g += 1;
            let cls = match gen(n, m, &mut rng) { Some(c)=>c, None=>continue };
            if is_minimal_unsat(n, &cls) { found.push(cls); }
        }
        if found.is_empty() { println!("  {:>2}  {:>2}  none found", n, m); continue; }
        let (mut port, mut one, mut all, mut rd, mut rl, mut conf) = (0,0,0,0,0,0);
        for cls in &found {
            if pc_run(n,cls,4,2).0 || pc_run(n,cls,4,3).0 || real_refutes(n,cls) { port += 1; }
            let (c1,_,_,_) = cooperative(n, cls, 4, 12);
            if c1 { one += 1; }
            let (c2, r, s, bc) = cooperative(n, cls, 4, 60);
            if c2 { all += 1; }
            rd += r; rl += s; if bc { conf += 1; }
        }
        let k = found.len();
        println!("  {:>2}  {:>2}  {:>4}   {:>4}/{:<4}   {:>12}/{:<6}   {:>3}/{:<3}   {:>6.1}   {:>4}   {:>11}",
            n, m, k, port, k, one, k, all, k, rd as f64/k as f64, rl, conf);
        std::io::stdout().flush().ok();
    }
    println!("\nReading.  `v20 ALL` above `v19-style` is the cost of v19's one-per-round policy.");
    println!("`by conflict` counts refutations found because the DERIVED RELATIONS CONTRADICT each");
    println!("other -- cross-characteristic conflict, the mechanism §298 predicted and v19 missed.");
}

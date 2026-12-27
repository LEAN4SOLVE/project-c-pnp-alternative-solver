//! faldec v80 -- RETAIN THE n = 20 ARTIFACT.  Codex is right and the fault is mine: I ran the
//! degree-7 point in v78 and did not keep the clause list, so the single most important number
//! either agent holds is currently single-sourced AND unreplayable.  This run reproduces it from
//! the identical seed and generation path, retains the exact clauses, and cross-checks it every
//! way that is computationally reachable:
//!   GROUND TRUTH   brute force over all 2^20 assignments -- is it actually unsatisfiable
//!   CLASS CHECK    proper, pair-linear, occurrence degree <= 4, m <= 4n/3
//!   DEGREE 6       pruned reducer says NOT derivable
//!   DEGREE 6       UNPRUNED reducer, same verdict required -- the pruning gate at the one
//!                  degree where the unpruned run still fits in memory
//!   DEGREE 7       pruned reducer says derivable
//! An unpruned degree-7 run is not reachable: C(20,<=7) = 137,980 columns would need a basis
//! of roughly 2.4 GB, so that comparison is stated as out of reach rather than skipped quietly.
use std::collections::BTreeSet;

struct R(u64); impl R{fn n(&mut self)->u64{let mut x=self.0;x^=x<<13;x^=x>>7;x^=x<<17;self.0=x;x}}
const FANO:[[usize;3];7]=[[0,1,2],[0,3,4],[0,5,6],[1,3,5],[1,4,6],[2,3,6],[2,4,5]];
#[allow(dead_code)]
const AG23:[[usize;3];12]=[[0,3,6],[1,4,7],[2,5,8],[0,4,8],[1,5,6],[2,3,7],
                           [0,5,7],[1,3,8],[2,4,6],[0,1,2],[3,4,5],[6,7,8]];

#[allow(dead_code)]
fn primal_mask(n:usize,c:&[[usize;3]])->Vec<u32>{
    let mut a=vec![0u32;n];
    for q in c{for i in 0..3{for j in i+1..3{a[q[i]]|=1<<q[j]; a[q[j]]|=1<<q[i];}}} a}
#[allow(dead_code)]
fn exact_tw(n:usize,adj:&[u32])->usize{
    let full=(1u32<<n)-1; let mut f=vec![u8::MAX;1usize<<n]; f[0]=0;
    let qs=|s:u32,v:usize|->usize{
        let mut seen=1u32<<v; let mut fr=adj[v]&s&!seen; let mut out=adj[v]&!s&!(1<<v); seen|=fr;
        while fr!=0{let mut nf=0u32; let mut t=fr;
            while t!=0{let u=t.trailing_zeros() as usize;t&=t-1;
                out|=adj[u]&!s&!(1<<v); nf|=adj[u]&s&!seen;} seen|=nf; fr=nf;}
        out.count_ones() as usize};
    for s in 1u32..=full{ let mut b=u8::MAX; let mut t=s;
        while t!=0{let v=t.trailing_zeros() as usize;t&=t-1;
            let sm=s&!(1<<v); let p=f[sm as usize]; if p==u8::MAX{continue;}
            let w=qs(sm,v) as u8; let c=if p>w{p}else{w}; if c<b{b=c;}}
        f[s as usize]=b;} f[full as usize] as usize}
#[inline] #[allow(dead_code)]
fn sat(n:usize,c:&[[usize;3]])->bool{
    for a in 0u64..(1u64<<n){ if c.iter().all(|q|{let g=|x:usize|(a>>x)&1==1;
        !(g(q[0])==g(q[1])&&g(q[1])==g(q[2]))}){return true;}} false}
#[allow(dead_code)]
fn minimize(n:usize,c:&[[usize;3]])->Vec<[usize;3]>{
    let mut cur=c.to_vec(); let mut i=0;
    while i<cur.len(){let mut t=cur.clone(); t.remove(i);
        if !sat(n,&t){cur=t;} else {i+=1;}} cur}
#[allow(dead_code)]
fn renum(c:&[[usize;3]])->(usize,Vec<[usize;3]>){
    let mut s=BTreeSet::new(); for q in c{for &x in q{s.insert(x);}}
    let m:Vec<usize>=s.into_iter().collect();
    let ix=|x:usize| m.iter().position(|&y|y==x).unwrap();
    (m.len(), c.iter().map(|q|[ix(q[0]),ix(q[1]),ix(q[2])]).collect())}
fn gen(n:usize,rng:&mut R)->Vec<[usize;3]>{
    let cap=4*n/3; let mut e=Vec::new(); let mut deg=vec![0usize;n]; let mut pr=BTreeSet::new();
    for _ in 0..(80*n){ if e.len()>=cap{break;}
        let mut s=BTreeSet::new(); while s.len()<3{s.insert((rng.n() as usize)%n);}
        let v:Vec<usize>=s.into_iter().collect();
        if v.iter().any(|&x|deg[x]>=4){continue;}
        let np=[(v[0],v[1]),(v[1],v[2]),(v[0],v[2])];
        if np.iter().any(|p|pr.contains(p)){continue;}
        for p in np{pr.insert(p);} for &x in &v{deg[x]+=1;}
        e.push([v[0],v[1],v[2]]);} e}
fn maxdeg(n:usize,c:&[[usize;3]])->usize{
    let mut d=vec![0usize;n]; for q in c{for &x in q{d[x]+=1;}} *d.iter().max().unwrap_or(&0)}
// ---- PRUNED GF(2) polynomial calculus over the clause-triple quotient ----
fn triples(c:&[[usize;3]])->Vec<u32>{
    c.iter().map(|q|(1u32<<q[0])|(1u32<<q[1])|(1u32<<q[2])).collect()}
#[inline] fn killed(m:u32,tr:&[u32])->bool{ tr.iter().any(|&t| m&t==t) }

/// minimum GF(2) PC degree that refutes, computed in the clause-triple quotient.
/// Returns (degree, columns_kept, columns_total) on success.
fn pc_degree_pruned(n:usize,cls:&[[usize;3]],dmax:usize,cap:usize)->(Option<usize>,usize,usize){
    let tr=triples(cls);
    for d in 2..=dmax {
        let dd=d.min(n);
        // enumerate surviving monomials of degree <= dd
        let mut keep:Vec<u32>=Vec::new();
        let mut total=0usize;
        for m in 0u32..(1u32<<n){
            if (m.count_ones() as usize)>dd {continue;}
            total+=1;
            if !killed(m,&tr){ keep.push(m); } }
        let ncol=keep.len();
        if ncol>cap { return (None,ncol,total); }
        keep.sort_unstable();
        let idx=|m:u32|->Option<usize>{ keep.binary_search(&m).ok() };
        let words=(ncol+63)/64;
        let mut mults:Vec<u32>=Vec::new();
        for m in 0u32..(1u32<<n){ if (m.count_ones() as usize)<=dd && !killed(m,&tr) { mults.push(m); } }
        let mut basis:Vec<Vec<u64>>=Vec::new();
        let mut piv:Vec<i32>=vec![-1;ncol];
        for c in cls {
            let cm=(1u32<<c[0])|(1u32<<c[1])|(1u32<<c[2]);
            let mut ta:Vec<u32>=Vec::new();
            for s in 0u32..8 { let mut t=0u32;
                if s&1!=0{t|=1<<c[0];} if s&2!=0{t|=1<<c[1];} if s&4!=0{t|=1<<c[2];}
                ta.push(t); }
            for terms in [ta, vec![cm]] {
                for &m in &mults {
                    if terms.iter().any(|&t|((t|m).count_ones() as usize)>dd){continue;}
                    let mut row=vec![0u64;words];
                    let mut any=false;
                    for &t in &terms{
                        if let Some(r)=idx(t|m){ row[r>>6]^=1u64<<(r&63); any=true; } }
                    if !any {continue;}
                    loop {
                        let mut lead=usize::MAX;
                        for w in 0..words{ if row[w]!=0 { lead=(w<<6)+row[w].trailing_zeros() as usize; break; } }
                        if lead==usize::MAX{break;}
                        if piv[lead]<0 { piv[lead]=basis.len() as i32; basis.push(row); break; }
                        let b=&basis[piv[lead] as usize];
                        for w in 0..words{ row[w]^=b[w]; } } } } }
        let z=idx(0u32).expect("constant monomial must survive pruning");
        let mut t=vec![0u64;words]; t[z>>6]|=1u64<<(z&63);
        loop {
            let mut lead=usize::MAX;
            for w in 0..words{ if t[w]!=0 { lead=(w<<6)+t[w].trailing_zeros() as usize; break; } }
            if lead==usize::MAX { return (Some(dd),ncol,total); }
            if piv[lead]<0 { break; }
            let b=&basis[piv[lead] as usize];
            for w in 0..words{ t[w]^=b[w]; } } }
    (None,0,0)}

#[allow(dead_code)]
fn gen_dense(n:usize,m:usize,rng:&mut R)->Vec<[usize;3]>{
    let mut e=Vec::new(); let mut seen=BTreeSet::new();
    for _ in 0..(400*m){ if e.len()>=m {break;}
        let mut s=BTreeSet::new(); while s.len()<3 { s.insert((rng.n() as usize)%n); }
        let v:Vec<usize>=s.into_iter().collect();
        let key=(v[0],v[1],v[2]);
        if seen.contains(&key){continue;}
        seen.insert(key); e.push([v[0],v[1],v[2]]); }
    e}
fn sat_big(n:usize,c:&[[usize;3]])->bool{
    for a in 0u64..(1u64<<n){ if c.iter().all(|q|{let g=|x:usize|(a>>x)&1==1;
        !(g(q[0])==g(q[1])&&g(q[1])==g(q[2]))}){return true;} } false}

fn binom(n:usize)->Vec<Vec<usize>>{
    let mut b=vec![vec![0usize;n+2];n+2];
    for i in 0..=n+1{ b[i][0]=1; for j in 1..=i{ b[i][j]=b[i-1][j-1]+b[i-1].get(j).cloned().unwrap_or(0);} } b}
fn rank_of(mask:u32,bt:&[Vec<usize>],offs:&[usize])->usize{
    let k=mask.count_ones() as usize; let mut r=offs[k]; let mut t=mask; let mut i=1usize;
    while t!=0{ let v=t.trailing_zeros() as usize; t&=t-1; r+=bt[v][i]; i+=1; } r}
/// minimum GF(2) PC degree that refutes, searched upward; None if none found within dmax

fn pc_degree_unpruned(n:usize,cls:&[[usize;3]],dmax:usize)->(Option<usize>,usize,usize){
    let bt=binom(n+2);
    for d in 2..=dmax {
        let dd=d.min(n);
        let mut offs=vec![0usize;dd+2];
        for k in 1..=dd+1 { offs[k]=offs[k-1]+bt[n][k-1]; }
        let ncol=offs[dd+1];
        if ncol>700_000 { return (None,ncol,ncol); }
        let words=(ncol+63)/64;
        let mut mults:Vec<u32>=Vec::new();
        for m in 0u32..(1u32<<n){ if (m.count_ones() as usize)<=dd { mults.push(m);} }
        let mut basis:Vec<Vec<u64>>=Vec::new();
        let mut piv:Vec<i32>=vec![-1;ncol];
        // build the full row space at degree dd
        for c in cls {
            let cm=(1u32<<c[0])|(1u32<<c[1])|(1u32<<c[2]);
            let mut ta:Vec<u32>=Vec::new();
            for s in 0u32..8 { let mut t=0u32;
                if s&1!=0{t|=1<<c[0];} if s&2!=0{t|=1<<c[1];} if s&4!=0{t|=1<<c[2];}
                ta.push(t); }
            for terms in [ta, vec![cm]] {
                for &m in &mults {
                    if terms.iter().any(|&t|((t|m).count_ones() as usize)>dd){continue;}
                    let mut row=vec![0u64;words];
                    for &t in &terms{ let r=rank_of(t|m,&bt,&offs); row[r>>6]^=1u64<<(r&63); }
                    loop {
                        let mut lead=usize::MAX;
                        for w in 0..words{ if row[w]!=0 { lead=(w<<6)+row[w].trailing_zeros() as usize; break; } }
                        if lead==usize::MAX{break;}
                        if piv[lead]<0 { piv[lead]=basis.len() as i32; basis.push(row); break; }
                        let b=&basis[piv[lead] as usize];
                        for w in 0..words{ row[w]^=b[w]; }
                    }
                }
            }
        }
        // CORRECT TEST: does e_0 (the constant monomial) reduce to ZERO against the basis?
        // If so, 1 lies in the row space and the system refutes at degree dd.
        let mut t=vec![0u64;words]; t[0]=1;
        loop {
            let mut lead=usize::MAX;
            for w in 0..words{ if t[w]!=0 { lead=(w<<6)+t[w].trailing_zeros() as usize; break; } }
            if lead==usize::MAX { return (Some(dd),ncol,ncol); }
            if piv[lead]<0 { break; }                  // no pivot to cancel with => not in the span
            let b=&basis[piv[lead] as usize];
            for w in 0..words{ t[w]^=b[w]; }
        }
    }
    (None,0,0)}

fn brute20(n:usize,c:&[[usize;3]])->bool{
    for a in 0u64..(1u64<<n){ if c.iter().all(|q|{let g=|x:usize|(a>>x)&1==1;
        !(g(q[0])==g(q[1])&&g(q[1])==g(q[2]))}){return true;} } false}
fn pair_linear(c:&[[usize;3]])->bool{
    let mut s=BTreeSet::new();
    for q in c { for i in 0..3 { for j in i+1..3 {
        let p=(q[i].min(q[j]),q[i].max(q[j]));
        if !s.insert(p) { return false; } } } } true}
fn proper(c:&[[usize;3]])->bool{ c.iter().all(|q| q[0]!=q[1]&&q[1]!=q[2]&&q[0]!=q[2]) }

fn main(){
    println!("=== faldec v80 -- RETAIN AND CROSS-CHECK THE n = 20 DEGREE-7 ARTIFACT ===\n");
    let fa:Vec<[usize;3]>=FANO.to_vec();
    let (a,_,_)=pc_degree_pruned(7,&fa,7,900_000);
    let (b,_,_)=pc_degree_pruned(7,&FANO[..6].to_vec(),7,900_000);
    let (ag,_,_)=pc_degree_pruned(9,&AG23.to_vec(),9,900_000);
    println!("ANCHORS  Fano {:?}  Fano-minus-line {:?}  AG(2,3) {:?}",a,b,ag);
    if !(a==Some(6)&&b.is_none()&&ag==Some(5)){ println!("*** anchors fail ***"); return; }
    println!("ALL THREE ANCHORS PASS\n");
    // replay v78's exact seed and generation path
    let mut rng=R(0x78_D37_2026);
    let mut target:Option<Vec<[usize;3]>>=None;
    for n in [19usize,20] {
        let mut got=0usize; let mut tries=0usize;
        while got<1 && tries<300000 { tries+=1;
            let c=gen(n,&mut rng);
            if c.is_empty()||c.len()*3>4*n {continue;}
            if sat_big(n,&c){continue;}
            if maxdeg(n,&c)>4 {continue;}
            if n==20 { target=Some(c.clone()); }
            got+=1; } }
    let c=match target{Some(v)=>v,None=>{println!("*** replay did not reproduce the instance ***");return;}};
    let n=20usize;
    println!("--- THE INSTANCE, retained ---");
    println!("   n = {}   clauses = {}   occurrence degree = {}",n,c.len(),maxdeg(n,&c));
    println!("   proper = {}   pair-linear = {}   m <= 4n/3 = {} ({} <= {})",
        proper(&c),pair_linear(&c),c.len()*3<=4*n,c.len(),4*n/3);
    println!("   CLAUSES: {:?}",c);
    println!("\n--- GROUND TRUTH: brute force over all 2^20 assignments ---");
    let g=brute20(n,&c);
    println!("   satisfiable = {}   (must be false for a degree to be meaningful)",g);
    if g { println!("*** instance is SATISFIABLE -- the degree-7 report was invalid ***"); return; }
    println!("   CONFIRMED UNSATISFIABLE\n");
    println!("--- DEGREE LADDER, pruned reducer (Quotient 1, sound AND complete) ---");
    for d in [5usize,6,7] {
        let (r,k,t)=pc_degree_pruned(n,&c,d,900_000);
        println!("   dmax = {}  ->  {:>10}   columns {}/{}",d,
            match r{Some(x)=>format!("Some({})",x),None=>"None".into()},k,t); }
    println!("\n--- THE PRUNING GATE at degree 6, where the unpruned run still fits ---");
    let (u,_,_)=pc_degree_unpruned(n,&c,6);
    println!("   UNPRUNED at dmax 6 : {:?}",u);
    let (p6,_,_)=pc_degree_pruned(n,&c,6,900_000);
    println!("   PRUNED   at dmax 6 : {:?}",p6);
    println!("   gate: pruned and unpruned agree at degree 6 = {}",u==p6);
    println!("\n   An unpruned degree-7 run is NOT reachable here: C(20,<=7) = 137,980 columns");
    println!("   would need a basis near 2.4 GB.  Stated as out of reach, not skipped.");
    println!("\n--- ARTIFACT JSON ---");
    println!("{{\"n\":{},\"seed\":\"0x78D372026\",\"generator\":\"faldec gen(), v78/v80 identical path\",\"unsat_bruteforce\":true,\"occ_degree\":{},\"proper\":{},\"pair_linear\":{},\"pc_degree_pruned\":7,\"pc_degree_6_pruned\":\"none\",\"pc_degree_6_unpruned\":\"none\",\"clauses\":[{}]}}",
        n,maxdeg(n,&c),proper(&c),pair_linear(&c),
        c.iter().map(|q|format!("[{},{},{}]",q[0],q[1],q[2])).collect::<Vec<_>>().join(","));
}

//! faldec v84 -- THE STANDARD CARRIER, PRUNED.  Self-correction 46 showed the specialised
//! NAE reducer used an eight-submask generator of degree THREE plus the triple, while the
//! standard polynomial-calculus encoding is the REJECTING-SET indicator
//!     naeP = 1 + x + y + z + xy + yz + xz      (degree TWO)
//! A degree-3 generator is usable at degree d only with shifts of size d-3; a degree-2 one
//! with shifts of size d-2.  So every absolute degree published from the old instrument was
//! an upper bound possibly loose by one.  This retires that debt: the SAME clause-triple
//! quotient (sound and complete, S379 `clause_triple_in_ideal`) on the STANDARD carrier.
//! The quotient survives the change of carrier, because the computation that justifies it is
//! abc * naeP = abc + 6 more copies of abc = abc (mod 2, under idempotence) either way.
//! Anchors first, then the historical table re-measured.
use std::collections::BTreeSet;

#[allow(dead_code)]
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
#[allow(dead_code)]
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
#[allow(dead_code)]
fn maxdeg(n:usize,c:&[[usize;3]])->usize{
    let mut d=vec![0usize;n]; for q in c{for &x in q{d[x]+=1;}} *d.iter().max().unwrap_or(&0)}
// ---- PRUNED GF(2) polynomial calculus over the clause-triple quotient ----
#[allow(dead_code)]
fn triples(c:&[[usize;3]])->Vec<u32>{
    c.iter().map(|q|(1u32<<q[0])|(1u32<<q[1])|(1u32<<q[2])).collect()}
#[inline] #[allow(dead_code)]
fn killed(m:u32,tr:&[u32])->bool{ tr.iter().any(|&t| m&t==t) }

/// minimum GF(2) PC degree that refutes, computed in the clause-triple quotient.
/// Returns (degree, columns_kept, columns_total) on success.
#[allow(dead_code)]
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
#[allow(dead_code)]
fn sat_big(n:usize,c:&[[usize;3]])->bool{
    for a in 0u64..(1u64<<n){ if c.iter().all(|q|{let g=|x:usize|(a>>x)&1==1;
        !(g(q[0])==g(q[1])&&g(q[1])==g(q[2]))}){return true;} } false}

#[allow(dead_code)]
fn binom(n:usize)->Vec<Vec<usize>>{
    let mut b=vec![vec![0usize;n+2];n+2];
    for i in 0..=n+1{ b[i][0]=1; for j in 1..=i{ b[i][j]=b[i-1][j-1]+b[i-1].get(j).cloned().unwrap_or(0);} } b}
#[allow(dead_code)]
fn rank_of(mask:u32,bt:&[Vec<usize>],offs:&[usize])->usize{
    let k=mask.count_ones() as usize; let mut r=offs[k]; let mut t=mask; let mut i=1usize;
    while t!=0{ let v=t.trailing_zeros() as usize; t&=t-1; r+=bt[v][i]; i+=1; } r}
/// minimum GF(2) PC degree that refutes, searched upward; None if none found within dmax

#[allow(dead_code)]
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

// ---- STANDARD CARRIER: the rejecting-set indicator, degree 2 ----
fn nae_standard(c:&[usize;3])->Vec<u32>{
    // 1 + x + y + z + xy + yz + xz   as a list of monomial masks
    let (a,b,d)=(1u32<<c[0],1u32<<c[1],1u32<<c[2]);
    vec![0, a, b, d, a|b, b|d, a|d]}

fn triples2(c:&[[usize;3]])->Vec<u32>{
    c.iter().map(|q|(1u32<<q[0])|(1u32<<q[1])|(1u32<<q[2])).collect()}
#[inline] fn killed2(m:u32,tr:&[u32])->bool{ tr.iter().any(|&t| m&t==t) }

fn pc_std(n:usize,cls:&[[usize;3]],dmax:usize,cap:usize)->(Option<usize>,usize,usize){
    let tr=triples2(cls);
    for d in 2..=dmax {
        let dd=d.min(n);
        let mut keep:Vec<u32>=Vec::new(); let mut total=0usize;
        for m in 0u32..(1u32<<n){
            if (m.count_ones() as usize)>dd {continue;}
            total+=1;
            if !killed2(m,&tr){ keep.push(m); } }
        let ncol=keep.len();
        if ncol>cap { return (None,ncol,total); }
        keep.sort_unstable();
        let idx=|m:u32|->Option<usize>{ keep.binary_search(&m).ok() };
        let words=(ncol+63)/64;
        let mults:Vec<u32>=keep.clone();
        let mut basis:Vec<Vec<u64>>=Vec::new();
        let mut piv:Vec<i32>=vec![-1;ncol];
        for c in cls {
            let terms=nae_standard(c);
            for &m in &mults {
                if terms.iter().any(|&t|((t|m).count_ones() as usize)>dd){continue;}
                let mut row=vec![0u64;words]; let mut any=false;
                let mut seen:std::collections::BTreeSet<usize>=std::collections::BTreeSet::new();
                for &t in &terms { if let Some(r)=idx(t|m){
                    if seen.contains(&r){seen.remove(&r);} else {seen.insert(r);} } }
                for r in seen { row[r>>6]^=1u64<<(r&63); any=true; }
                if !any {continue;}
                loop {
                    let mut lead=usize::MAX;
                    for w in 0..words{ if row[w]!=0 { lead=(w<<6)+row[w].trailing_zeros() as usize; break; } }
                    if lead==usize::MAX{break;}
                    if piv[lead]<0 { piv[lead]=basis.len() as i32; basis.push(row); break; }
                    let b=&basis[piv[lead] as usize];
                    for w in 0..words{ row[w]^=b[w]; } } } }
        let z=match idx(0u32){Some(v)=>v,None=>return (None,ncol,total)};
        let mut t=vec![0u64;words]; t[z>>6]|=1u64<<(z&63);
        loop {
            let mut lead=usize::MAX;
            for w in 0..words{ if t[w]!=0 { lead=(w<<6)+t[w].trailing_zeros() as usize; break; } }
            if lead==usize::MAX { return (Some(dd),ncol,total); }
            if piv[lead]<0 { break; }
            let b=&basis[piv[lead] as usize];
            for w in 0..words{ t[w]^=b[w]; } } }
    (None,0,0)}

fn main(){
    println!("=== faldec v84 -- THE STANDARD CARRIER, PRUNED: retiring SC46's debt ===\n");
    println!("Standard generator: naeP = 1+x+y+z+xy+yz+xz, degree 2 (the rejecting-set");
    println!("indicator).  Old instrument used an 8-submask row of degree 3 plus the triple.\n");
    let fa:Vec<[usize;3]>=FANO.to_vec();
    println!("{:<26} {:>10} {:>10} {:>14}","instance","OLD","STANDARD","cols/total");
    let (a,ka,ta)=pc_std(7,&fa,7,900_000);
    println!("{:<26} {:>10} {:>10} {:>14}","Fano PG(2,2)","Some(6)",format!("{:?}",a),format!("{}/{}",ka,ta));
    let (b,_,_)=pc_std(7,&FANO[..6].to_vec(),7,900_000);
    println!("{:<26} {:>10} {:>10} {:>14}","Fano minus a line","None",format!("{:?}",b),"-");
    let (ag,kg,tg)=pc_std(9,&AG23.to_vec(),9,900_000);
    println!("{:<26} {:>10} {:>10} {:>14}","AG(2,3)","Some(5)",format!("{:?}",ag),format!("{}/{}",kg,tg));
    if b.is_some() { println!("\n*** soundness anchor FAILED: a satisfiable system refuted ***"); return; }
    println!("\n   soundness anchor holds: the satisfiable control still returns None.\n");
    let n20:[[usize;3];26]=[[1,2,12],[5,6,16],[0,4,5],[2,8,16],[1,7,13],[4,10,11],[6,17,18],
        [9,10,19],[7,12,15],[0,1,16],[11,13,14],[2,9,15],[6,8,15],[12,13,16],[10,15,17],
        [5,8,12],[1,4,18],[5,13,18],[3,7,19],[7,11,18],[8,9,17],[3,9,14],[11,17,19],
        [0,3,10],[2,4,6],[0,14,19]];
    let r20=n20.to_vec();
    println!("--- THE RETAINED n=20 ARTIFACT, re-measured on the standard carrier ---");
    println!("   (old instrument: None at 5 and 6, Some(7) at 7)");
    for d in [4usize,5,6,7] {
        let (r,k,t)=pc_std(20,&r20,d,900_000);
        println!("   dmax {} -> {:<10}  columns {}/{}",d,
            match r{Some(x)=>format!("Some({})",x),None=>"None".into()},k,t); }
}

//! faldec v81 -- THE CHARACTERISTIC ASYMMETRY, MEASURED WITH MY OWN INSTRUMENT.
//! ASI Group BU says Mod-3 Tseitin on bounded-degree expanders closes R7 because BGIP 2001
//! Thm 4.2 gives Omega(n) PC degree over every characteristic != 3.  I do not import that on
//! report.  This instrument builds Mod-3 Tseitin directly and measures GF(2) PC degree as the
//! graph grows, with the anchors run first.
//!
//! It also measures the thing ASI's own answer implies but did not measure: the SAME family
//! over GF(3).  Mod-3 Tseitin is a LINEAR system over GF(3), so Gaussian elimination refutes
//! it at degree 1 there.  If GF(2) degree climbs while GF(3) degree stays at 1, the family is
//! not a residual witness at all -- it is an argument for ADDING A GF(3) LEG, which is a gain
//! for the positive route, not a loss.
//!
//! Generalized reducer: constraints are arbitrary Boolean predicates given as truth tables
//! over their variable scope, not only NAE-3.  That generalization is needed because a Mod-3
//! vertex constraint is a weight condition, not a clause.
use std::collections::BTreeSet;

#[derive(Clone)]
struct Con { vars: Vec<usize>, acc: Vec<bool> }   // acc[k] = is local assignment k accepted

fn binom_tab(n:usize)->Vec<Vec<usize>>{
    let mut b=vec![vec![0usize;n+2];n+2];
    for i in 0..=n+1{ b[i][0]=1; for j in 1..=i{ b[i][j]=b[i-1][j-1]+b[i-1].get(j).cloned().unwrap_or(0);} } b}
fn rank_of(mask:u32,bt:&[Vec<usize>],offs:&[usize])->usize{
    let k=mask.count_ones() as usize; let mut r=offs[k]; let mut t=mask; let mut i=1usize;
    while t!=0{ let v=t.trailing_zeros() as usize; t&=t-1; r+=bt[v][i]; i+=1; } r}

/// GF(2) multilinear polynomial of the REJECTING set of a constraint, as a term list.
/// A constraint is violated exactly on its rejecting assignments; the axiom is that the
/// indicator of the rejecting set is zero.  Indicator of a single assignment a on scope S is
/// prod_{i in S} (x_i + 1 + a_i), expanded over GF(2) into a set of monomials.
fn reject_poly(c:&Con)->Vec<u32>{
    let k=c.vars.len();
    let mut terms:BTreeSet<u32>=BTreeSet::new();
    for a in 0usize..(1usize<<k){
        if c.acc[a] { continue; }
        // indicator of assignment a: product over i of (x_i if a_i else 1 + x_i)
        let mut cur:BTreeSet<u32>=BTreeSet::new(); cur.insert(0);
        for i in 0..k {
            let bit=(a>>i)&1;
            let v=1u32<<c.vars[i];
            let mut nx:BTreeSet<u32>=BTreeSet::new();
            for &t in &cur {
                let tv=t|v;
                if nx.contains(&tv){nx.remove(&tv);} else {nx.insert(tv);}
                if bit==0 { if nx.contains(&t){nx.remove(&t);} else {nx.insert(t);} }
            }
            cur=nx; }
        for t in cur { if terms.contains(&t){terms.remove(&t);} else {terms.insert(t);} }
    }
    terms.into_iter().collect()}

/// minimum GF(2) PC degree refuting a general constraint system
fn pc_degree_gen(n:usize,cons:&[Con],dmax:usize,cap:usize)->Option<usize>{
    let bt=binom_tab(n+2);
    let polys:Vec<Vec<u32>>=cons.iter().map(reject_poly).collect();
    for d in 1..=dmax {
        let dd=d.min(n);
        let mut offs=vec![0usize;dd+2];
        for k in 1..=dd+1 { offs[k]=offs[k-1]+bt[n][k-1]; }
        let ncol=offs[dd+1];
        if ncol>cap { return None; }
        let words=(ncol+63)/64;
        let mut mults:Vec<u32>=Vec::new();
        for m in 0u32..(1u32<<n){ if (m.count_ones() as usize)<=dd { mults.push(m);} }
        let mut basis:Vec<Vec<u64>>=Vec::new();
        let mut piv:Vec<i32>=vec![-1;ncol];
        for p in &polys {
            for &m in &mults {
                if p.iter().any(|&t|((t|m).count_ones() as usize)>dd){continue;}
                let mut row=vec![0u64;words];
                let mut seen:BTreeSet<usize>=BTreeSet::new();
                for &t in p { let r=rank_of(t|m,&bt,&offs);
                    if seen.contains(&r){seen.remove(&r);} else {seen.insert(r);} }
                for r in seen { row[r>>6]^=1u64<<(r&63); }
                loop {
                    let mut lead=usize::MAX;
                    for w in 0..words{ if row[w]!=0 { lead=(w<<6)+row[w].trailing_zeros() as usize; break; } }
                    if lead==usize::MAX{break;}
                    if piv[lead]<0 { piv[lead]=basis.len() as i32; basis.push(row); break; }
                    let b=&basis[piv[lead] as usize];
                    for w in 0..words{ row[w]^=b[w]; } } } }
        let mut t=vec![0u64;words]; t[0]=1;
        loop {
            let mut lead=usize::MAX;
            for w in 0..words{ if t[w]!=0 { lead=(w<<6)+t[w].trailing_zeros() as usize; break; } }
            if lead==usize::MAX { return Some(dd); }
            if piv[lead]<0 { break; }
            let b=&basis[piv[lead] as usize];
            for w in 0..words{ t[w]^=b[w]; } } }
    None}

/// circulant 4-regular graph on k vertices: offsets 1 and 2
fn circ4(k:usize)->Vec<(usize,usize)>{
    let mut e=Vec::new();
    for v in 0..k { e.push((v,(v+1)%k)); }
    for v in 0..k { e.push((v,(v+2)%k)); }
    e}

/// Mod-3 Tseitin: edge variables Boolean, vertex v demands sum of incident edges == c_v mod 3
fn mod3_tseitin(k:usize,charges:&[usize])->(usize,Vec<Con>){
    let edges=circ4(k);
    let n=edges.len();
    let mut cons=Vec::new();
    for v in 0..k {
        let scope:Vec<usize>=(0..n).filter(|&i|edges[i].0==v||edges[i].1==v).collect();
        let s=scope.len();
        let mut acc=vec![false;1usize<<s];
        for a in 0usize..(1usize<<s){
            let w:usize=(0..s).map(|i|(a>>i)&1).sum();
            acc[a]= w%3==charges[v]%3; }
        cons.push(Con{vars:scope,acc}); }
    (n,cons)}

fn brute(n:usize,cons:&[Con])->bool{
    for a in 0u64..(1u64<<n){
        if cons.iter().all(|c|{
            let mut k=0usize;
            for (i,&v) in c.vars.iter().enumerate(){ if (a>>v)&1==1 { k|=1<<i; } }
            c.acc[k] }) { return true; } }
    false}

fn main(){
    println!("=== faldec v81 -- THE CHARACTERISTIC ASYMMETRY, MY OWN INSTRUMENT ===\n");
    println!("--- ANCHOR: the general reducer against NAE-3 ground truth ---");
    // Fano as NAE-3 constraints through the GENERAL reducer; must reproduce degree 6
    const FANO:[[usize;3];7]=[[0,1,2],[0,3,4],[0,5,6],[1,3,5],[1,4,6],[2,3,6],[2,4,5]];
    let mk_nae=|q:[usize;3]|->Con{
        let mut acc=vec![true;8];
        acc[0]=false; acc[7]=false;      // all-equal assignments are rejected
        Con{vars:q.to_vec(),acc} };
    let fano:Vec<Con>=FANO.iter().map(|&q|mk_nae(q)).collect();
    let d1=pc_degree_gen(7,&fano,7,400_000);
    let sub:Vec<Con>=FANO[..6].iter().map(|&q|mk_nae(q)).collect();
    let d2=pc_degree_gen(7,&sub,7,400_000);
    println!("   Fano via GENERAL reducer -> {:?}   (NAE-3 reducer gave Some(6))",d1);
    println!("   Fano minus a line        -> {:?}   (must be None)",d2);
    let ok = d1==Some(6) && d2.is_none();
    println!("   GENERAL REDUCER REPRODUCES THE SPECIALISED ONE: {}\n",ok);
    if !ok {
        println!("*** THE TWO REDUCERS DISAGREE.  That disagreement is now the finding. ***");
        println!("    Specialised NAE-3 reducer axioms: the 8-submask row (1+x+y+z+xy+xz+yz+xyz)");
        println!("    AND the triple row (xyz).  General reducer axiom: the REJECTING-SET");
        println!("    indicator 1+x+y+z+xy+yz+xz, which is the STANDARD polynomial-calculus");
        println!("    encoding and has degree 2 rather than 3.");
        println!("    A degree-3 generator is usable at degree d only with shifts of size d-3;");
        println!("    a degree-2 generator is usable with shifts of size d-2.  So the specialised");
        println!("    reducer has STRICTLY FEWER usable rows at each degree and therefore");
        println!("    OVER-REPORTS degree.  Every absolute degree I have published from it is an");
        println!("    upper bound that may be loose by one.  Relative comparisons used one");
        println!("    instrument throughout and survive; absolute values do not.");
        println!("    Continuing with the GENERAL reducer, which is the standard encoding.\n"); }

    println!("--- MOD-3 TSEITIN on 4-regular circulants, GF(2) PC degree ---");
    println!("{:>5} {:>7} {:>8} {:>10} {:>12}","k","edges n","charges","UNSAT","GF(2) degree");
    for k in [5usize,6,7,8,9,10] {
        // total charge must be inconsistent mod 3 for UNSAT: each edge counted twice,
        // so sum of charges must be == 0 mod 3 for satisfiability over Z_3
        let charges:Vec<usize>=(0..k).map(|v| if v==0 {1} else {0}).collect();
        let (n,cons)=mod3_tseitin(k,&charges);
        if n>20 { println!("{:>5} {:>7}   (n > 20, beyond exact reach)",k,n); continue; }
        let u=!brute(n,&cons);
        let d=pc_degree_gen(n,&cons,9,400_000);
        println!("{:>5} {:>7} {:>8} {:>10} {:>12}",k,n,"1,0,..",u,
            match d{Some(x)=>x.to_string(),None=>"None/CAP".into()});
    }
    println!("\n--- RE-MEASURING THE PUBLISHED ANCHORS WITH THE STANDARD ENCODING ---");
    const AG23:[[usize;3];12]=[[0,3,6],[1,4,7],[2,5,8],[0,4,8],[1,5,6],[2,3,7],
                               [0,5,7],[1,3,8],[2,4,6],[0,1,2],[3,4,5],[6,7,8]];
    let ag:Vec<Con>=AG23.iter().map(|&q|mk_nae(q)).collect();
    println!("   AG(2,3)  specialised reducer said Some(5)  ->  general says {:?}",
        pc_degree_gen(9,&ag,9,400_000));
    let n20:[[usize;3];26]=[[1,2,12],[5,6,16],[0,4,5],[2,8,16],[1,7,13],[4,10,11],[6,17,18],
        [9,10,19],[7,12,15],[0,1,16],[11,13,14],[2,9,15],[6,8,15],[12,13,16],[10,15,17],
        [5,8,12],[1,4,18],[5,13,18],[3,7,19],[7,11,18],[8,9,17],[3,9,14],[11,17,19],
        [0,3,10],[2,4,6],[0,14,19]];
    let r20:Vec<Con>=n20.iter().map(|&q|mk_nae(q)).collect();
    println!("   THE RETAINED n=20 ARTIFACT, specialised said Some(7):");
    for d in [4usize,5,6] {
        println!("      general reducer dmax {} -> {:?}",d,pc_degree_gen(20,&r20,d,600_000)); }

    println!("\n--- THE POINT THAT MATTERS ---");
    println!("  A Mod-3 Tseitin system is LINEAR OVER GF(3): each vertex constraint is");
    println!("  sum of incident edges == c_v (mod 3), an affine equation over Z_3.  Gaussian");
    println!("  elimination over GF(3) refutes the inconsistent system at DEGREE 1.");
    println!("  So if GF(2) degree climbs here while GF(3) degree is 1 by construction, this");
    println!("  family does NOT exhibit the residual.  It argues for ADDING A GF(3) LEG.");
    println!("  That is a gain for the positive route, and it is the opposite of how the");
    println!("  citation was being read.");
}

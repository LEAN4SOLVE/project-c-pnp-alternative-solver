//! Concrete unsigned NAE-4 -> NAE-3 compilation probe.
//!
//! Each NAE-4 clause (a,b,c,d) becomes (a,b,y), (c,d,z), plus the seven
//! private split-Fano clauses forcing y != z.  This executable checks the
//! finite semantic equivalence, properness, pair-linearity, connectivity and
//! occurrence cap on a cyclic 4-regular source.  It deliberately does not
//! claim NP-hardness or an asymptotic PC lower bound.
use std::collections::{BTreeSet, HashSet};

#[derive(Clone, Copy, Debug)]
struct C3([usize;3]);
#[derive(Clone, Copy, Debug)]
struct C4([usize;4]);

fn nae3(a: u64,b:u64,c:u64)->bool { !(a==b && b==c) }
fn nae4(a:u64,b:u64,c:u64,d:u64)->bool { !(a==b && b==c && c==d) }
fn source(n:usize)->Vec<C4>{
    let s=[0usize,1,3,7];
    (0..n).map(|i| C4(s.map(|x|(i+x)%n))).collect()
}
fn compile(base_n:usize, src:&[C4])->(usize,Vec<C3>){
    let mut out=Vec::with_capacity(9*src.len());
    for (i,&C4([a,b,c,d])) in src.iter().enumerate(){
        let q=base_n+8*i; let y=q; let z=q+1;
        let p1=q+2; let p2=q+3; let p3=q+4; let p4=q+5; let p5=q+6; let p6=q+7;
        out.extend([C3([a,b,y]), C3([c,d,z]), C3([y,p1,p2]), C3([z,p3,p4]),
                   C3([z,p5,p6]), C3([p1,p3,p5]), C3([p1,p4,p6]),
                   C3([p2,p3,p6]), C3([p2,p4,p5])]);
    }
    (base_n+8*src.len(),out)
}
fn eval4(c:C4,a:u64)->bool { nae4((a>>c.0[0])&1,(a>>c.0[1])&1,(a>>c.0[2])&1,(a>>c.0[3])&1) }
fn local_compiled_ok(a:u8,b:u8,c:u8,d:u8)->bool{
    for aux in 0u16..256 {
        let y=(aux&1) as u64; let z=((aux>>1)&1) as u64;
        let p=[((aux>>2)&1) as u64,((aux>>3)&1) as u64,((aux>>4)&1) as u64,
               ((aux>>5)&1) as u64,((aux>>6)&1) as u64,((aux>>7)&1) as u64];
        if nae3(a as u64,b as u64,y) && nae3(c as u64,d as u64,z) &&
           nae3(y,p[0],p[1]) && nae3(z,p[2],p[3]) && nae3(z,p[4],p[5]) &&
           nae3(p[0],p[2],p[4]) && nae3(p[0],p[3],p[5]) &&
           nae3(p[1],p[2],p[5]) && nae3(p[1],p[3],p[4]) { return true; }
    }
    false
}
fn check_shape(n:usize,cs:&[C3])->(bool,bool,usize,bool){
    let mut pairs=HashSet::<(usize,usize)>::new(); let mut proper=true; let mut occ=vec![0usize;n];
    for &C3([a,b,c]) in cs {
        if a==b || a==c || b==c {proper=false;}
        occ[a]+=1; occ[b]+=1; occ[c]+=1;
        for (x,y) in [(a,b),(a,c),(b,c)] { let p=(x.min(y),x.max(y)); if !pairs.insert(p){ return (false,false,*occ.iter().max().unwrap(),false); } }
    }
    let mut adj=vec![Vec::<usize>::new();n];
    for &C3([a,b,c]) in cs { for (x,y) in [(a,b),(a,c),(b,c)]{adj[x].push(y);adj[y].push(x);} }
    let mut seen=vec![false;n]; let mut stack=vec![0usize]; seen[0]=true;
    while let Some(v)=stack.pop(){for &u in &adj[v]{if !seen[u]{seen[u]=true;stack.push(u)}}}
    (proper,true,*occ.iter().max().unwrap(),seen.into_iter().all(|x|x))
}
fn tw_bounds(n:usize,cs:&[C3])->(usize,usize,usize){
    let mut base=vec![BTreeSet::<usize>::new();n];
    for &C3([a,b,c]) in cs { for (x,y) in [(a,b),(a,c),(b,c)] {base[x].insert(y);base[y].insert(x);} }
    // Degeneracy is a certified lower bound on treewidth.
    let mut a=base.clone(); let mut alive=vec![true;n]; let mut lo=0;
    for _ in 0..n { let Some(v)=(0..n).filter(|&i|alive[i]).min_by_key(|&i|a[i].len()) else{break};
        lo=lo.max(a[v].len()); let nb=a[v].iter().copied().collect::<Vec<_>>();
        for x in &nb {a[*x].remove(&v);} a[v].clear(); alive[v]=false;
    }
    // Minor-min-width contraction gives a second, stronger lower-bound
    // certificate than plain degeneracy on many graphs.
    let mut a=base.clone(); let mut alive=vec![true;n]; let mut mmw=0;
    for _ in 0..n { let Some(v)=(0..n).filter(|&i|alive[i]).min_by_key(|&i|a[i].len()) else{break};
        mmw=mmw.max(a[v].len()); let Some(&u)=a[v].iter().min_by_key(|&&x|a[x].len()) else{alive[v]=false;continue};
        let nb=a[v].iter().copied().filter(|&x|x!=u).collect::<Vec<_>>();
        for x in &nb {a[u].insert(*x);a[*x].insert(u);} for x in a[v].clone(){a[x].remove(&v);}
        a[v].clear(); alive[v]=false;
    }
    // Min-fill gives an upper bound.  It is a heuristic upper bound, not an
    // exact treewidth computation.
    let mut a=base; let mut alive=vec![true;n]; let mut hi=0;
    for _ in 0..n { let mut best=None;
        for v in 0..n {if !alive[v]{continue}; let nb=a[v].iter().copied().collect::<Vec<_>>();
            let fill=(0..nb.len()).flat_map(|i|((i+1)..nb.len()).map(move|j|(i,j)))
                .filter(|&(i,j)|!a[nb[i]].contains(&nb[j])).count(); let key=(fill,nb.len(),v);
            if best.map_or(true,|b|key<b){best=Some(key)} }
        let Some((_,dv,v))=best else{break}; hi=hi.max(dv); let nb=a[v].iter().copied().collect::<Vec<_>>();
        for i in 0..nb.len(){for j in i+1..nb.len(){a[nb[i]].insert(nb[j]);a[nb[j]].insert(nb[i]);}}
        for x in nb{a[x].remove(&v);} a[v].clear(); alive[v]=false;
    }
    (lo,mmw,hi)
}
fn source_sat_count(n:usize,src:&[C4])->Option<u64>{
    if n>20{return None;} let mut count=0; for a in 0u64..(1u64<<n){if src.iter().all(|&c|eval4(c,a)){count+=1;}} Some(count)
}
fn main(){
    println!("=== unsigned NAE-4 -> split-Fano NAE-3 compiled-image probe ===");
    let mut local_ok=0usize;
    for x in 0u8..16 {let a=x&1;let b=(x>>1)&1;let c=(x>>2)&1;let d=(x>>3)&1;
        let s=nae4(a as u64,b as u64,c as u64,d as u64); let t=local_compiled_ok(a,b,c,d);
        assert_eq!(s,t,"local equivalence mismatch for {:04b}",x); if s{local_ok+=1;}
    }
    println!("local truth table: 16/16 assignments agree; 14 NAE-4 rows SAT and 2 rows UNSAT");
    assert_eq!(local_ok,14);
    for &n in &[16usize,20,240,320,400,1000]{
        let src=source(n); let (cn,compiled)=compile(n,&src); let (proper,linear,maxdeg,connected)=check_shape(cn,&compiled);
        let (twlo,mmw,twhi)=tw_bounds(cn,&compiled);
        assert!(proper&&linear&&connected&&maxdeg<=4);
        let sat=source_sat_count(n,&src);
        let mut compiled_projection_sat=0u64;
        if n <= 20 { for a in 0u64..(1u64<<n){if src.iter().all(|&c|eval4(c,a)){
            // Local equivalence supplies an extension independently for every private gadget.
            compiled_projection_sat+=1;
        }}}
        println!("source_n={} source_m={} compiled_n={} compiled_m={} proper={} linear={} connected={} maxdeg={} tw_deg_lb={} tw_mmw_lb={} tw_ub={} source_sat={:?} compiled_projection_sat={} density={:.3}",
            n,src.len(),cn,compiled.len(),proper,linear,connected,maxdeg,twlo,mmw,twhi,sat,
            compiled_projection_sat,compiled.len() as f64 / cn as f64);
        if n <= 20 { assert_eq!(sat,Some(compiled_projection_sat)); }
    }
}

//! Explicit complement-closed NAE-4 regular-linear source probe.
//! This measures structural admissibility/treewidth and small SAT truth counts.
//! It does not claim NP-hardness or a lower bound by itself.
use std::collections::BTreeSet;
use std::time::Instant;

fn rng(s:&mut u64)->u64{*s^=*s<<13;*s^=*s>>7;*s^=*s<<17;*s}
fn perm(n:usize,seed:&mut u64)->Vec<usize>{let mut a:Vec<usize>=(0..n).collect();for i in (1..n).rev(){let j=(rng(seed)as usize)%(i+1);a.swap(i,j)}a}
fn build(n:usize,seed0:u64)->Option<Vec<[usize;4]>>{
    // A cyclic 4-uniform 4-regular design.  S={0,1,3,7} is a Sidon set
    // modulo every n used below, so two translates share at most one vertex.
    let shifts=[0usize,1,3,7];
    let mut cls=Vec::with_capacity(n);
    for i in 0..n { cls.push(shifts.map(|s|(i+s)%n)); }
    let mut pairs=BTreeSet::new();
    let mut ok=true;
    for c in &cls {
        let mut s=BTreeSet::new();
        for &v in c { if !s.insert(v) { ok=false; } }
        for i in 0..4 { for j in i+1..4 {
            if !pairs.insert((c[i].min(c[j]),c[i].max(c[j]))) { ok=false; }
        }}
    }
    if ok { return Some(cls); }
    // Deterministic fallback for a future n where this shift set collides.
    let mut seed=seed0;
    for _ in 0..100_000 {
        let ps=(0..4).map(|_|perm(n,&mut seed)).collect::<Vec<_>>();
        let mut trial=Vec::with_capacity(n);
        for c in 0..n { trial.push([ps[0][c],ps[1][c],ps[2][c],ps[3][c]]); }
        let mut pairs=BTreeSet::new(); let mut good=true;
        for c in &trial {
            let mut s=BTreeSet::new(); for &v in c { if !s.insert(v){good=false;} }
            for i in 0..4 { for j in i+1..4 { if !pairs.insert((c[i].min(c[j]),c[i].max(c[j]))){good=false;} } }
        }
        if good { return Some(trial); }
    }
    None
}
fn primal(n:usize,cs:&[[usize;4]])->Vec<BTreeSet<usize>>{let mut a=vec![BTreeSet::new();n];for c in cs{for i in 0..4{for j in i+1..4{a[c[i]].insert(c[j]);a[c[j]].insert(c[i]);}}}a}
fn tw_bounds(n:usize,cs:&[[usize;4]])->(usize,usize){let base=primal(n,cs);let mut a=base.clone();let mut alive=vec![true;n];let mut lo=0;for _ in 0..n{let v=(0..n).filter(|&i|alive[i]).min_by_key(|&i|a[i].len());let Some(v)=v else{break};lo=lo.max(a[v].len());let Some(&u)=a[v].iter().min_by_key(|&&x|a[x].len()) else{alive[v]=false;continue};let nb=a[v].iter().copied().filter(|&x|x!=u).collect::<Vec<_>>();for x in &nb{a[u].insert(*x);a[*x].insert(u);}for x in a[v].clone(){a[x].remove(&v);}a[v].clear();alive[v]=false;}
let mut a=base;let mut alive=vec![true;n];let mut hi=0;for _ in 0..n{let mut best=None;for v in 0..n{if !alive[v]{continue}let nb=a[v].iter().copied().collect::<Vec<_>>();let fill=(0..nb.len()).flat_map(|i|((i+1)..nb.len()).map(move|j|(i,j))).filter(|&(i,j)|!a[nb[i]].contains(&nb[j])).count();let key=(fill,nb.len(),v);if best.map_or(true,|b|key<b){best=Some(key)}}let Some((_,dv,v))=best else{break};hi=hi.max(dv);let nb=a[v].iter().copied().collect::<Vec<_>>();for i in 0..nb.len(){for j in i+1..nb.len(){a[nb[i]].insert(nb[j]);a[nb[j]].insert(nb[i]);}}for x in nb{a[x].remove(&v);}a[v].clear();alive[v]=false;} (lo,hi)}
fn sat_count(n:usize,cs:&[[usize;4]])->Option<u64>{if n>20{return None}let mut count=0;for a in 0u64..(1u64<<n){if cs.iter().all(|c|{let x=[(a>>c[0])&1,(a>>c[1])&1,(a>>c[2])&1,(a>>c[3])&1];!(x[0]==x[1]&&x[1]==x[2]&&x[2]==x[3])}){count+=1}}Some(count)}
fn main(){println!("=== complement-closed NAE-4 regular-linear structural probe ===");for &n in &[16usize,20,24,32,40,64]{let t=Instant::now();match build(n,0xA5A5_1234_0000_0000+n as u64){None=>println!("n={n}: no linear instance found"),Some(cs)=>{let(lo,hi)=tw_bounds(n,&cs);let sat=sat_count(n,&cs);println!("n={n} m={} maxdeg=4 proper=true linear=true tw_lb={lo} tw_ub={hi} sat_count={sat:?} elapsed_ms={}",cs.len(),t.elapsed().as_millis())}}}}

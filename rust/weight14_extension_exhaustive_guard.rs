//! Independent row-guarded Mechanism-15 probe.
//! This is a derived copy: the original extension probes remain unchanged.
//! Every generated shifted row is checked against direct Boolean evaluation at
//! eight deterministic assignments before sparse elimination.
use std::collections::HashMap;
use std::time::Instant;

fn mons(n:usize,d:usize)->(Vec<u64>,HashMap<u64,usize>){
    let mut o=Vec::new();
    fn rec(n:usize,k:usize,s:usize,m:u64,o:&mut Vec<u64>){
        if k==0{o.push(m);return}
        for i in s..=n-k{rec(n,k-1,i+1,m|(1u64<<i),o)}
    }
    for k in 0..=d { rec(n,k,0,0,&mut o); }
    let m=o.iter().enumerate().map(|(i,&x)|(x,i)).collect(); (o,m)
}
fn merge(a:&[usize],b:&[usize])->Vec<usize>{
    let(mut i,mut j)=(0,0); let mut o=Vec::new();
    while i<a.len()||j<b.len(){match(a.get(i),b.get(j)){
      (Some(&x),Some(&y)) if x>y=>{o.push(x);i+=1},
      (Some(&x),Some(&y)) if y>x=>{o.push(y);j+=1},
      (Some(_),Some(_))=>{i+=1;j+=1},
      (Some(&x),None)=>{o.push(x);i+=1},(None,Some(&y))=>{o.push(y);j+=1},_=>break}}
    o
}
fn eval_poly(p:&[u64],a:u64)->bool{p.iter().fold(false,|z,&m|z^((a&m)==m))}
fn exhaustive_guard(row:&[usize],ms:&[u64],p:&[u64],sh:u64)->bool{
  let support=p.iter().fold(sh,|a,&m|a|m);
  let bits=(0..64).filter(|i|support>>i&1==1).collect::<Vec<_>>();
  for pat in 0u64..(1u64<<bits.len()){
    let mut a=0u64;
    for (j,&b) in bits.iter().enumerate(){if pat>>j&1==1{a|=1u64<<b}}
    let lhs=row.iter().fold(false,|z,&c|z^((a&ms[c])==ms[c]));
    let rhs=((a&sh)==sh)&&eval_poly(p,a);
    if lhs!=rhs{return false}
  }
  true
}
fn build(r:usize)->(usize,Vec<Vec<u64>>){
    let shifts=if r==4{vec![0,1,2,3]}else{vec![0,1,2,r-1]};
    let mut l=vec![Vec::new();r];let mut rr=vec![Vec::new();r];let mut ei=0;
    for u in 0..r{for&s in &shifts{let v=(u+s)%r;l[u].push(ei);rr[v].push(ei);ei+=1}}
    let n=8*r; let mut rows=Vec::new();
    for (vertex,e) in l.iter().enumerate() { let(a,b,c,d)=(1u64<<e[0],1u64<<e[1],1u64<<e[2],1u64<<e[3]);
      let w=1u64<<(4*r+2*vertex); let u=1u64<<(4*r+2*vertex+1);
      let e2=vec![a|b,a|c,a|d,b|c,b|d,c|d]; let mut p=vec![0];p.extend(e2);rows.push(p);
      rows.push(vec![0,a,b,c,d,w|u]); rows.push(vec![w,a|b]);rows.push(vec![w,a|w]);rows.push(vec![w,b|w]);
      rows.push(vec![u,c|d]);rows.push(vec![u,c|u]);rows.push(vec![u,d|u]);
    }
    for (v,e) in rr.iter().enumerate(){let(a,b,c,d)=(1u64<<e[0],1u64<<e[1],1u64<<e[2],1u64<<e[3]);
      if v<2 { rows.push(vec![a,b,c,d]); let mut p=vec![0];p.extend([a|b,a|c,a|d,b|c,b|d,c|d]);rows.push(p); }
      else { let w=1u64<<(4*r+2*(r+v));let u=1u64<<(4*r+2*(r+v)+1);
        let mut p=vec![0];p.extend([a|b,a|c,a|d,b|c,b|d,c|d]);rows.push(p);
        rows.push(vec![0,a,b,c,d,w|u]);rows.push(vec![w,a|b]);rows.push(vec![w,a|w]);rows.push(vec![w,b|w]);
        rows.push(vec![u,c|d]);rows.push(vec![u,c|u]);rows.push(vec![u,d|u]); }
    }
    (n,rows)
}
fn probe(n:usize,rows:&[Vec<u64>],d:usize)->(bool,usize,usize){
    let(ms,ix)=mons(n,d);let mut b:Vec<Option<Vec<usize>>>=vec![None;ms.len()];let mut piv=0;let mut guards=0;
    for p in rows { let pd=p.iter().map(|m|m.count_ones()as usize).max().unwrap_or(0); if pd>d{continue}
      for &sh in &ms { if sh.count_ones()as usize+pd>d{break}
        let mut v=p.iter().map(|&x|ix[&(sh|x)]).collect::<Vec<_>>();v.sort_unstable_by(|a,b|b.cmp(a));
        let mut row=Vec::new();let mut i=0;while i<v.len(){let mut j=i+1;while j<v.len()&&v[j]==v[i]{j+=1}if(j-i)%2==1{row.push(v[i])}i=j}
        assert!(exhaustive_guard(&row,&ms,p,sh),"exhaustive extension row guard mismatch");guards+=1;
        while let Some(&lead)=row.first(){if lead==0{return(true,piv,guards)}if let Some(q)=&b[lead]{row=merge(&row,q)}else{b[lead]=Some(row);piv+=1;break}}
      }
    } (false,piv,guards)
}
fn main(){println!("=== row-guarded Mechanism-15 independent probe ===");for&r in &[4usize,5,6,8]{let(n,rows)=build(r);let t=Instant::now();let(u,p,g)=probe(n,&rows,4);println!("r={r} vars={n} rows={} d=4 refutes={u} pivots={p} guards={g} elapsed_ms={}",rows.len(),t.elapsed().as_millis());}}


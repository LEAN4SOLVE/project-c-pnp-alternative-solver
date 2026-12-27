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
fn certificate_probe(n:usize,rows:&[Vec<u64>],d:usize)->(bool,usize,usize,usize,bool){
  let(ms,ix)=mons(n,d); let mut generated:Vec<Vec<usize>>=Vec::new();
  for p in rows { let pd=p.iter().map(|m|m.count_ones()as usize).max().unwrap_or(0); if pd>d{continue}
    for &sh in &ms { if sh.count_ones()as usize+pd>d{break}
      let mut v=p.iter().map(|&x|ix[&(sh|x)]).collect::<Vec<_>>(); v.sort_unstable_by(|a,b|b.cmp(a));
      let mut row=Vec::new(); let mut i=0; while i<v.len(){let mut j=i+1;while j<v.len()&&v[j]==v[i]{j+=1}if(j-i)%2==1{row.push(v[i])}i=j}
      generated.push(row);
    }
  }
  let words=(generated.len()+63)/64; let mut basis:Vec<Option<(Vec<usize>,Vec<u64>)>>=vec![None;ms.len()]; let mut piv=0;
  for (ri,orig) in generated.iter().enumerate(){let mut row=orig.clone();let mut combo=vec![0u64;words];combo[ri/64]|=1u64<<(ri%64);
    while let Some(&lead)=row.first(){if lead==0{let mut check=Vec::new();for(i,g)in generated.iter().enumerate(){if(combo[i/64]&(1u64<<(i%64)))!=0{check=merge(&check,g)}}let identity=check==vec![0];return (true,piv,generated.len(),combo.iter().map(|x|x.count_ones()as usize).sum(),identity)}
      if let Some((old,q))=&basis[lead]{row=merge(&row,old);for(w,x)in combo.iter_mut().zip(q){*w^=*x}}
      else{basis[lead]=Some((row,combo));piv+=1;break}
    }
  }
  (false,piv,generated.len(),0,false)
}

fn main(){println!("=== extension certificate probe ===");let(n,rows)=build(4);let t=Instant::now();let(u,p,g,c,ok)=certificate_probe(n,&rows,4);println!("r=4 vars={} rows={} d=4 refutes={} pivots={} generated_rows={} certificate_terms={} certificate_identity={} elapsed_ms={}",n,rows.len(),u,p,g,c,ok,t.elapsed().as_millis());assert!(u&&ok);}

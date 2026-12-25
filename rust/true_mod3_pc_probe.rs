//! GF(2) polynomial-calculus probe for the true 1-in-3/2-in-3 source family.
//! Clause polynomials are the exact Boolean ANF indicators:
//! P1 = 1+x+y+z+xyz and P2 = 1+xy+xz+yz+xyz.

use std::collections::HashMap;
fn mons(n:usize,d:usize)->(Vec<u32>,HashMap<u32,usize>){
 let mut out=Vec::new();fn rec(n:usize,k:usize,s:usize,m:u32,o:&mut Vec<u32>){if k==0{o.push(m);return}for i in s..=n-k{rec(n,k-1,i+1,m|(1<<i),o)}}
 for k in 0..=d.min(n){rec(n,k,0,0,&mut out)} let mp=out.iter().enumerate().map(|(i,&m)|(m,i)).collect();(out,mp)
}
fn xor_row(mut v:Vec<u32>,basis:&mut HashMap<usize,Vec<u32>>,idx:&HashMap<u32,usize>)->bool{
 v.sort_unstable();let mut q=Vec::new();for x in v{if q.last()==Some(&x){q.pop();}else{q.push(x)}}
 let mut r=q;loop{if r.is_empty(){return false}let l=idx[r.last().unwrap()];if l==0&&r.len()==1{return true}if let Some(old)=basis.get(&l).cloned(){r=merge_xor(&r,&old)}else{basis.insert(l,r);return false}}
}
fn merge_xor(a:&[u32],b:&[u32])->Vec<u32>{let mut o=Vec::new();let(mut i,mut j)=(0,0);while i<a.len()||j<b.len(){match(a.get(i),b.get(j)){(Some(&x),Some(&y))if x<y=>{o.push(x);i+=1},(Some(&x),Some(&y))if y<x=>{o.push(y);j+=1},(Some(_),Some(_))=>{i+=1;j+=1},(Some(&x),None)=>{o.push(x);i+=1},(None,Some(&y))=>{o.push(y);j+=1},_=>break}}o}
fn probe(n:usize, cls:&[([usize;3],u8)], d:usize)->bool{
 let(m,idx)=mons(n,d);let mut b=HashMap::new();for &(vs,target) in cls{let a=1<<vs[0];let c=1<<vs[1];let e=1<<vs[2];let mut p=vec![0];if target==1{p.extend([a,c,e,a|c|e])}else{p.extend([a|c,a|e,c|e,a|c|e])}
  for &sh in &m{if sh.count_ones() as usize+3>d{continue}let row=p.iter().map(|&x|sh|x).collect();if xor_row(row,&mut b,&idx){return true}}
 }false}
fn graphs()->Vec<(&'static str,Vec<(usize,usize)>,usize)>{
 let mut k=Vec::new();for u in 0..3{for v in 0..3{k.push((u,3+v));}}
 let mut q=Vec::new();for v in 0..8{for b in 0..3{let w=v^(1<<b);if v<w{q.push((v,w));}}}
 let lines=[[0,1,3],[1,2,4],[2,3,5],[3,4,6],[4,5,0],[5,6,1],[6,0,2]];let mut h=Vec::new();for(j,l)in lines.iter().enumerate(){for&p in l{h.push((p,7+j));}}
 vec![("K3,3",k,6),("Q3",q,8),("Heawood",h,14)]
}
fn main(){for(name,e,v)in graphs(){let mut inc=vec![Vec::new();v];for(i,&(a,b))in e.iter().enumerate(){inc[a].push(i);inc[b].push(i)}let cls=inc.iter().enumerate().map(|(i,x)|([x[0],x[1],x[2]],if i+1==v{2}else{1})).collect::<Vec<_>>();let mut first=None;for d in 1..=5{let u=probe(e.len(),&cls,d);println!("{} d={} gf2_refutes={}",name,d,u);if u{first=Some(d);break}}println!("{} first_degree={:?}",name,first);}}

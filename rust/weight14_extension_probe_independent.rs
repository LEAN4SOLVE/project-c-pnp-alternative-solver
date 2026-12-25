//! Independent sparse-set implementation of the two-extension probe.
//! It deliberately uses monomial masks and HashSet parity, rather than the
//! indexed Vec/merge reducer in the primary probe.
use std::collections::{HashMap,HashSet};

fn all_mons(n:usize,d:usize)->Vec<u64>{
 let mut out=Vec::new(); fn go(n:usize,k:usize,s:usize,m:u64,o:&mut Vec<u64>){
  if k==0{o.push(m)}else{for i in s..=n-k{go(n,k-1,i+1,m|(1u64<<i),o)}}}
 for k in 0..=d{go(n,k,0,0,&mut out)} out
}
fn eval(p:&[u64],a:u64)->bool{p.iter().fold(false,|x,&m|x^((a&m)==m))}
fn graph(r:usize)->(usize,Vec<Vec<u64>>){
 let shifts=if r==4{vec![0,1,2,3]}else{vec![0,1,2,r-1]};
 let mut l=vec![Vec::new();r];let mut q=vec![Vec::new();r];let mut e=0;
 for u in 0..r{for&s in &shifts{let v=(u+s)%r;l[u].push(e);q[v].push(e);e+=1}}
 let mut polys=Vec::new();
 let add_ext=|a:&Vec<usize>, out:&mut Vec<Vec<u64>>, r:usize, slot:usize|{
  let (a0,a1,a2,a3)=(1u64<<a[0],1u64<<a[1],1u64<<a[2],1u64<<a[3]);
  let w=1u64<<(4*r+2*slot);let u=1u64<<(4*r+2*slot+1);
  let mut e2=vec![0];e2.extend([a0|a1,a0|a2,a0|a3,a1|a2,a1|a3,a2|a3]);out.push(e2);
  out.push(vec![0,a0,a1,a2,a3,w|u]);out.push(vec![w,a0|a1]);out.push(vec![w,a0|w]);out.push(vec![w,a1|w]);
  out.push(vec![u,a2|a3]);out.push(vec![u,a2|u]);out.push(vec![u,a3|u]);
 };
 for (v,a) in l.iter().enumerate(){add_ext(a,&mut polys,r,v)}
 for (v,a) in q.iter().enumerate(){let(a0,a1,a2,a3)=(1u64<<a[0],1u64<<a[1],1u64<<a[2],1u64<<a[3]);
  if v<2{polys.push(vec![a0,a1,a2,a3]);let mut e2=vec![0];e2.extend([a0|a1,a0|a2,a0|a3,a1|a2,a1|a3,a2|a3]);polys.push(e2)}
  else{add_ext(a,&mut polys,r,r+v)}
 }
 (8*r,polys)
}
fn probe(n:usize,polys:&[Vec<u64>],d:usize)->(bool,usize,usize){
 let mons=all_mons(n,d);let mut piv:HashMap<u64,HashSet<u64>>=HashMap::new();let mut ins=0;let mut guards=0;
 let tests=[0,u64::MAX,0xAAAAAAAAAAAAAAAA,0x5555555555555555,0x0123456789ABCDEF,0xF0F0F0F00F0F0F0F,0x3333333333333333,0xCCCCCCCCCCCCCCCC];
 for p in polys{let deg=p.iter().map(|m|m.count_ones()as usize).max().unwrap_or(0);if deg>d{continue}
  for &s in &mons{if s.count_ones()as usize+deg>d{break}let mut row=HashSet::new();for &m in p{let x=s|m;if x.count_ones()as usize<=d{if !row.insert(x){row.remove(&x);}}}
   for &a in &tests{assert_eq!(row.iter().fold(false,|z,&m|z^((a&m)==m)),((a&s)==s)&&eval(p,a));guards+=1}
   loop{match row.iter().max().copied(){None=>break,Some(0)=>return(true,ins,guards),Some(x)=>if let Some(old)=piv.get(&x){for m in old{if !row.insert(*m){row.remove(m);}}}else{piv.insert(x,row);ins+=1;break}}}
  }
 }
 (false,ins,guards)
}
fn main(){for&r in &[4usize,5,6]{let(n,p)=graph(r);let t=std::time::Instant::now();let(u,ins,g)=probe(n,&p,4);println!("independent r={r} vars={n} rows={} d=4 refutes={u} pivots={ins} guards={g} ms={}",p.len(),t.elapsed().as_millis());}}

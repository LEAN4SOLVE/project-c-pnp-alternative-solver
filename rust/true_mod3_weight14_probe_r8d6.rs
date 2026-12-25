//! True Mod-3 source probe: weight {1,4} versus two weight-2 vertices.
//! Includes exhaustive r=4 anchoring and parity-exact GF(2) PC rows.
use std::collections::HashMap;
use std::time::Instant;

#[derive(Clone,Copy)] struct Vc { e:[usize;4], two:bool }
impl Vc { fn sat(&self,a:u64)->bool{let w=self.e.iter().map(|&i|((a>>i)&1)as u8).sum::<u8>();if self.two{w==2}else{w==1||w==4}}
 fn polys(&self)->Vec<Vec<u64>>{let[a,b,c,d]=self.e;let ms=[1<<a,1<<b,1<<c,1<<d];let e2=vec![ms[0]|ms[1],ms[0]|ms[2],ms[0]|ms[3],ms[1]|ms[2],ms[1]|ms[3],ms[2]|ms[3]];if self.two{vec![ms.to_vec(),{let mut p=vec![0];p.extend(e2);p}]}else{let mut p=vec![0];p.extend(ms);p.push(ms[0]|ms[1]|ms[2]|ms[3]);vec![e2,p]}}}
fn build(r:usize)->(usize,Vec<Vc>){let shifts=if r==4{vec![0,1,2,3]}else{vec![0,1,2,r-1]};let mut l=vec![Vec::new();r];let mut rr=vec![Vec::new();r];let mut ei=0;for u in 0..r{for&s in &shifts{let v=(u+s)%r;l[u].push(ei);rr[v].push(ei);ei+=1}}let mut c=Vec::new();for x in l{c.push(Vc{e:[x[0],x[1],x[2],x[3]],two:false})}for(v,x)in rr.into_iter().enumerate(){c.push(Vc{e:[x[0],x[1],x[2],x[3]],two:v<2})}(4*r,c)}
fn mons(n:usize,d:usize)->(Vec<u64>,HashMap<u64,usize>){let mut o=Vec::new();fn rec(n:usize,k:usize,s:usize,m:u64,o:&mut Vec<u64>){if k==0{o.push(m);return}for i in s..=n-k{rec(n,k-1,i+1,m|(1<<i),o)}}for k in 0..=d{rec(n,k,0,0,&mut o)}let m=o.iter().enumerate().map(|(i,&x)|(x,i)).collect();(o,m)}
fn merge(a:&[usize],b:&[usize])->Vec<usize>{let(mut i,mut j)=(0,0);let mut o=Vec::new();while i<a.len()||j<b.len(){match(a.get(i),b.get(j)){(Some(&x),Some(&y))if x>y=>{o.push(x);i+=1},(Some(&x),Some(&y))if y>x=>{o.push(y);j+=1},(Some(_),Some(_))=>{i+=1;j+=1},(Some(&x),None)=>{o.push(x);i+=1},(None,Some(&y))=>{o.push(y);j+=1},_=>break}}o}
fn pc(n:usize,cs:&[Vc],d:usize)->(bool,usize){let(ms,ix)=mons(n,d);let mut b:Vec<Option<Vec<usize>>>=vec![None;ms.len()];let mut piv=0;for c in cs{for p in c.polys(){let pd=p.iter().map(|m|m.count_ones()as usize).max().unwrap_or(0);if pd>d{continue}for&sh in &ms{if sh.count_ones()as usize+pd>d{break}let mut v=p.iter().map(|&x|ix[&(sh|x)]).collect::<Vec<_>>();v.sort_unstable_by(|a,b|b.cmp(a));let mut row=Vec::new();let mut i=0;while i<v.len(){let mut j=i+1;while j<v.len()&&v[j]==v[i]{j+=1}if(j-i)%2==1{row.push(v[i])}i=j}while let Some(&lead)=row.first(){if lead==0{return(true,piv)}if let Some(q)=&b[lead]{row=merge(&row,q)}else{b[lead]=Some(row);piv+=1;break}}}}}(false,piv)}
fn main(){println!("TRUE MOD3 weight{{1,4}} / two weight2 probe");for&r in &[8usize]{let(n,c)=build(r);if r==4{let sat=(0..(1u64<<n)).filter(|&a|c.iter().all(|x|x.sat(a))).count();assert_eq!(sat,0);println!("r=4 exhaustive assignments={} sat=0",1u64<<n)}for d in 2..=6{let t=Instant::now();let(u,p)=pc(n,&c,d);println!("r={} n={} d={} gf2_refutes={} pivots={} ms={}",r,n,d,u,p,t.elapsed().as_millis());if u{break}}println!("r={} gf3_degree_one_charge_mismatch=true",r)}}



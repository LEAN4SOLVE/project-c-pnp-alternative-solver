//! Normalized strict-DEG4 split: unused original high-degree slots are removed.
use std::collections::{HashMap,HashSet,VecDeque};

fn audit(name:&str,cs:&[[usize;3]],n:usize){
 let mut d=vec![0;n];let mut pairs=HashMap::new();let mut adj=vec![Vec::new();n];
 for (ci,c) in cs.iter().enumerate(){assert!(c[0]!=c[1]&&c[0]!=c[2]&&c[1]!=c[2]);for &v in c{d[v]+=1;adj[v].push(ci)}for i in 0..3{for j in i+1..3{let p=if c[i]<c[j]{(c[i],c[j])}else{(c[j],c[i])};*pairs.entry(p).or_insert(0)+=1}}}
 let mut seen=HashSet::new();let mut q=VecDeque::new();q.push_back(0);seen.insert(0);while let Some(v)=q.pop_front(){for &ci in &adj[v]{for &w in &cs[ci]{if seen.insert(w){q.push_back(w)}}}}
 println!("{}: n={} m={} maxdeg={} linear={} connected={} used={} pairs={}",name,n,cs.len(),d.iter().max().unwrap(),pairs.values().all(|&x|x<=1),seen.len()==n,seen.len(),pairs.len());
}

fn split(name:&str,src:&[[usize;3]],old_n:usize){
 let mut deg=vec![0;old_n];let mut used=HashSet::new();for c in src{for &v in c{deg[v]+=1;used.insert(v);}}
 let high:Vec<_>=(0..old_n).filter(|&v|deg[v]>4).collect();let hs:HashSet<_>=high.iter().copied().collect();
 let mut base=HashMap::new();let mut next=0;for &v in &used{if !hs.contains(&v){base.insert(v,next);next+=1}}
 let base_count=next; let mut term=HashMap::new();for (i,&v) in high.iter().enumerate(){term.insert(v,[base_count+3*i,base_count+3*i+1,base_count+3*i+2]);}
 next += 3*high.len();let mut seen=HashMap::new();let mut out=Vec::new();
 for c in src{let mut cc=[0;3];for j in 0..3{let v=c[j];cc[j]=if let Some(t)=term.get(&v){let k=seen.entry(v).or_insert(0);let z=t[*k/2];*k+=1;z}else{base[&v]};}out.push(cc)}
 for (i,_) in high.iter().enumerate(){let t=[base_count+3*i,base_count+3*i+1,base_count+3*i+2];let p=next;let q=next+1;let r=next+2;let s=next+3;next+=4;out.extend([[t[0],p,q],[t[0],r,s],[t[1],p,r],[t[1],q,s],[t[2],p,s],[t[2],q,r]])}
 println!("{} split high={:?}",name,high);audit(name,&out,next);
}

fn main(){
 let mut sat=0usize;let mut patterns=HashSet::new();
 for z in 0u32..128 { let b=|i:usize| ((z>>i)&1)==1; let t=[b(0),b(1),b(2)];let p=b(3);let q=b(4);let r=b(5);let s=b(6);let cs=[(t[0],p,q),(t[0],r,s),(t[1],p,r),(t[1],q,s),(t[2],p,s),(t[2],q,r)]; if cs.iter().all(|&(a,b,c)| (a!=b)||(b!=c)){sat+=1;patterns.insert((t[0],t[1],t[2]));} }
 println!("punctured_fano_gadget_sat_assignments={} terminal_patterns={:?}",sat,patterns);
 let r42:[[usize;3];35]=[[0,13,24],[10,16,24],[7,20,24],[6,10,18],[0,14,25],[8,14,26],[10,13,23],[1,10,20],[3,15,21],[5,17,18],[2,7,22],[0,20,26],[11,15,18],[6,19,23],[8,17,25],[9,15,20],[3,13,25],[5,7,26],[6,8,15],[1,9,26],[1,12,19],[1,11,21],[17,20,22],[12,18,25],[5,8,24],[6,14,20],[2,9,25],[2,15,24],[3,10,17],[3,11,26],[5,12,13],[3,8,16],[1,24,25],[0,17,23],[2,16,26]];
 let c46:[[usize;3];42]=[[17,20,27],[0,7,15],[2,8,18],[1,20,23],[8,20,25],[1,16,25],[5,18,26],[15,19,21],[3,9,12],[9,10,26],[6,12,13],[5,6,16],[6,22,24],[11,20,24],[11,12,22],[13,19,22],[0,8,13],[11,17,26],[1,4,19],[2,3,27],[1,9,22],[3,10,16],[6,9,18],[2,7,25],[8,19,24],[10,15,24],[12,14,21],[7,10,17],[0,18,23],[0,4,11],[7,13,16],[4,9,23],[3,15,22],[1,5,11],[14,17,24],[3,8,14],[8,15,26],[16,22,27],[3,21,23],[2,5,20],[5,14,19],[11,16,21]];
 split("R42",&r42,27);split("Claude46",&c46,28);
}

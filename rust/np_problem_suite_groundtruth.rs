//! Small exact ground-truth suite across several NP-complete-style encodings.
//! This is an instrumentation harness, not a universal solver claim.

fn nae_sat(n:usize, cs:&[[usize;3]])->bool{(0u64..(1u64<<n)).any(|a|cs.iter().all(|c|{let x=[(a>>c[0])&1,(a>>c[1])&1,(a>>c[2])&1];!(x[0]==x[1]&&x[1]==x[2])}))}
fn sat3(n:usize, cs:&[[usize;3]], neg:&[[bool;3]])->bool{(0u64..(1u64<<n)).any(|a|cs.iter().zip(neg).all(|(c,s)|{(0..3).any(|i|(((a>>c[i])&1)==1)^s[i])}))}
fn exact2in4(n:usize, cs:&[([usize;4],usize)])->bool{(0u64..(1u64<<n)).any(|a|cs.iter().all(|(c,k)|(c.iter().map(|&i|((a>>i)&1)as usize).sum::<usize>()==*k)))}
fn three_color(n:usize, es:&[(usize,usize)])->bool{let mut c=vec![0usize;n];fn go(i:usize,c:&mut[usize],es:&[(usize,usize)])->bool{if i==c.len(){return es.iter().all(|&(u,v)|c[u]!=c[v])}for x in 0..3{c[i]=x;if go(i+1,c,es){return true}}false}go(0,&mut c,es)}
fn main(){
 let nae=[[0,1,2],[0,2,3],[1,2,3]];let nae_bad=[[0,1,2],[0,1,2],[0,1,2]];
 println!("NAE3 sat sample={} repeated-clause sample={}",nae_sat(4,&nae),nae_sat(3,&nae_bad));
 let sat3c=[[0,1,2],[0,1,2]];let neg=[[false,false,false],[true,true,true]];
 println!("3SAT complementary pair sample={}",sat3(3,&sat3c,&neg));
 let e2=[([0,1,2,3],2),([0,1,2,3],1)];
 println!("Exact2in4 plus 1in4 sample={}",exact2in4(4,&e2));
 let k4=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)];
 println!("3-color K4 sample={}",three_color(4,&k4));
}

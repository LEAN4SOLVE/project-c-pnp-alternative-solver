fn sat(c:&([usize;3],[bool;3]),x:usize)->bool{(0..3).any(|k| ((x>>c.0[k])&1==1)==c.1[k])}
fn par(x:usize)->i128{ if (x as u32).count_ones()%2==1 {-1} else {1} }
fn main(){
 let cs:Vec<([usize;3],[bool;3])>=vec![([3,1,0],[false,false,true]),([3,2,1],[true,true,true]),([1,2,3],[true,false,true]),([2,1,0],[true,false,false]),([3,1,0],[false,true,false]),([1,2,0],[false,true,true]),([2,1,0],[false,false,true]),([2,3,1],[true,false,true]),([0,1,2],[false,false,false]),([3,2,0],[false,false,true])];
 let mut g=vec![1i128;16];
 println!("-- clauses");
 for (k,c) in cs.iter().enumerate(){ println!("def c{} : Cl := (({}, {}, {}), ({}, {}, {}))",k+1,c.0[0],c.0[1],c.0[2],c.1[0],c.1[1],c.1[2]); }
 for (k,c) in cs.iter().enumerate(){
   let h:Vec<i128>=(0..16).map(|x| if sat(c,x){g[x]}else{0}).collect();
   let coef:i128=(0..16).map(|y| h[y]*par(y)).sum();
   g=(0..16).map(|x| 16*h[x]-coef*par(x)).collect();
   let s:Vec<String>=g.iter().map(|v| format!("{}",v)).collect();
   println!("def G{} : List ℤ := [{}]",k+1,s.join(", "));
 }
 println!("-- sum G10 = {}", g.iter().sum::<i128>());
 println!("-- unsat: {}", (0..16).all(|x| cs.iter().any(|c| !sat(c,x))));
}

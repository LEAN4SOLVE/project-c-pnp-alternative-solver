// Fable 2026-12-06: minimal PROPER LINEAR NAE gadget forcing a = b (the atom of a
// general -> linear reduction).  Also verify Codex's 7-variable a=b=c gadget.
fn sat(h:&Vec<[usize;3]>, b:&Vec<bool>)->bool{
    h.iter().all(|c| b[c[0]]!=b[c[1]] || b[c[1]]!=b[c[2]]) }
fn linear(h:&Vec<[usize;3]>, n:usize)->bool{
    let mut m=vec![0u8;n*n];
    for c in h { for &(i,j) in [(0,1),(0,2),(1,2)].iter(){
        let (u,v)=(c[i].min(c[j]),c[i].max(c[j])); m[u*n+v]+=1; if m[u*n+v]>1 {return false} } }
    true }
fn proper(h:&Vec<[usize;3]>)->bool{ h.iter().all(|c| c[0]!=c[1] && c[1]!=c[2] && c[0]!=c[2]) }
// does every solution force a==b, and does at least one solution exist?
fn forces(h:&Vec<[usize;3]>, n:usize, a:usize, bb:usize)->(bool,usize){
    let mut sols=0; let mut ok=true;
    for m in 0u32..(1u32<<n){
        let v:Vec<bool>=(0..n).map(|i|(m>>i)&1==1).collect();
        if sat(h,&v){ sols+=1; if v[a]!=v[bb] { ok=false } } }
    (ok && sols>0, sols) }
fn main(){
  // 1. verify Codex's 7-variable gadget
  let g:Vec<[usize;3]>=vec![[0,3,4],[0,5,6],[1,3,5],[1,4,6],[2,3,6],[2,4,5]];
  let (f01,s)=forces(&g,7,0,1); let (f12,_)=forces(&g,7,1,2);
  println!("CODEX 7-VAR GADGET apq,ars,bpr,bqs,cps,cqr");
  println!("  proper={} linear={}  solutions={}  forces a=b:{}  forces b=c:{}",
    proper(&g), linear(&g,7), s, f01, f12);
  // 2. exhaustive search for a SMALLER proper linear gadget forcing a==b (vars 0,1 designated)
  println!("\nSEARCH: minimal proper linear NAE gadget forcing var0 = var1");
  'outer: for n in 3..=8usize {
    let mut trips:Vec<[usize;3]>=Vec::new();
    for i in 0..n { for j in (i+1)..n { for k in (j+1)..n { trips.push([i,j,k]) } } }
    let tn=trips.len();
    for k in 1..=9usize {
      if k>tn { break }
      // iterate over k-subsets via combination index
      let mut idx:Vec<usize>=(0..k).collect();
      loop {
        let h:Vec<[usize;3]>=idx.iter().map(|&i|trips[i]).collect();
        if linear(&h,n) {
          // require every variable used (no dead vars)
          let mut used=vec![false;n]; for c in &h { for &v in c.iter(){used[v]=true} }
          if used.iter().all(|&u|u) {
            let (f,s)=forces(&h,n,0,1);
            if f { println!("  FOUND n={n} k={k} solutions={s} clauses={:?}",h);
                   println!("  (proper={} linear={})",proper(&h),linear(&h,n)); break 'outer } } }
        // next combination
        let mut i=k;
        loop { if i==0 { break }
               i-=1; if idx[i] != i + tn - k { idx[i]+=1; for j in (i+1)..k { idx[j]=idx[j-1]+1 } break } }
        if idx[0] > tn-k { break }
        if i==0 && idx[0]==tn-k && k>0 { /* continue until exhausted */ }
        if idx.iter().enumerate().all(|(j,&x)| x==tn-k+j) { break }
      }
    }
  }
}

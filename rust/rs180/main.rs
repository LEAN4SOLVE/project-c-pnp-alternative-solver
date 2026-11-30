// Fable 2026-11-30T15:40Z -- rs180.  How far does each relaxation level get on random
// unsatisfiable 3-CNF?  Levels, all linear in the degree-3 lift coordinates:
//   L0 clause-local atoms only                      (the clause-local relaxation)
//   L1 atoms on ALL triples                         (= metric triangles; the ASI's "mechanism 3")
//   L2 L1 + every product triangle W = P xor Q      (Lean s180_symmDiff_triangle_body; 4-variable)
//   L3 L2 + pentagonal hypermetric, b in {-1,0,1}^n with five nonzeros (Lean s178)
// f64 dictionary simplex started from a true vertex (all spins +1), so no phase 1.  Measurement.
struct Rng(u64);
impl Rng { fn next(&mut self)->u64{ self.0^=self.0<<13; self.0^=self.0>>7; self.0^=self.0<<17; self.0 }
           fn below(&mut self,k:usize)->usize{ (self.next()%(k as u64)) as usize } }
type Clause=([usize;3],[i32;3]); // q: +1 positive literal; violated iff x_k = -q_k for all k (spin +1 = true)
fn monos(n:usize)->Vec<Vec<usize>>{ let mut v=vec![vec![]];
  for a in 0..n{v.push(vec![a]);} for a in 0..n{for b in a+1..n{v.push(vec![a,b]);}}
  for a in 0..n{for b in a+1..n{for c in b+1..n{v.push(vec![a,b,c]);}}} v }
fn xor(p:&[usize],q:&[usize])->Vec<usize>{ let mut r:Vec<usize>=p.iter().filter(|x|!q.contains(x)).cloned().collect();
  r.extend(q.iter().filter(|x|!p.contains(x)).cloned()); r.sort(); r }
// maximise c.u  s.t.  A u <= b, u >= 0, b >= 0.   returns optimum (or NaN at the cap)
fn simplex(mut t:Vec<Vec<f64>>, nrows:usize, ncols:usize)->f64{
  let mut nb:Vec<usize>=(0..ncols).collect(); let mut bs:Vec<usize>=(ncols..ncols+nrows).collect();
  for _ in 0..60000{
    let mut j=usize::MAX; let mut bid=-1e-9; let _=&nb;
    for k in 0..ncols{ if t[nrows][k] < bid { bid=t[nrows][k]; j=k; } }   // Dantzig: most negative
    if j==usize::MAX { return t[nrows][ncols]; }
    let mut r=usize::MAX; let mut best=f64::INFINITY; let mut rid=usize::MAX;
    for i in 0..nrows{ if t[i][j]>1e-9 { let q=t[i][ncols]/t[i][j];
        if q<best-1e-12 || (q<best+1e-12 && bs[i]<rid) { best=q; r=i; rid=bs[i]; } } }
    if r==usize::MAX { return f64::INFINITY; }
    let p=t[r][j]; let rowr=t[r].clone();
    for i in 0..=nrows{ if i==r {continue;} let f=t[i][j]; if f.abs()<1e-14 {continue;}
      for k in 0..=ncols{ if k!=j { t[i][k]-=f*rowr[k]/p; } } t[i][j]=-f/p; }
    for k in 0..=ncols{ if k!=j { t[r][k]=rowr[k]/p; } } t[r][j]=1.0/p;
    std::mem::swap(&mut nb[j],&mut bs[r]);
  } f64::NAN }
// rows are  a.y <= beta  over y (index 0 = constant 1).  y_S = 1 - u_S.
fn solve(n:usize, ms:&Vec<Vec<usize>>, cs:&[Clause], level:u8)->f64{
  let nm=ms.len(); let idx=|k:&Vec<usize>| ms.iter().position(|x|x==k).unwrap();
  let mut rows:Vec<(Vec<f64>,f64)>=Vec::new();
  let atom=|tr:&[usize;3], s:[i32;3]|->Vec<f64>{ let mut a=vec![0.0;nm];
    for mask in 0..8u32{ let mut sub=vec![]; let mut sg=1.0; for k in 0..3{ if mask>>k&1==1{ sub.push(tr[k]); sg*=s[k] as f64; } }
      sub.sort(); a[idx(&sub)]+=sg/8.0; } a };
  let mut triples:Vec<[usize;3]>=Vec::new();
  if level==0 { for (v,_) in cs{ let mut t=*v; t.sort(); if !triples.contains(&t){triples.push(t);} } }
  else { for a in 0..n{for b in a+1..n{for c in b+1..n{triples.push([a,b,c]);}}} }
  for tr in &triples{ for m in 0..8u32{ let s=[if m&1==0{1}else{-1},if m&2==0{1}else{-1},if m&4==0{1}else{-1}];
      let a=atom(tr,s); rows.push((a.iter().map(|x|-x).collect(),0.0)); } }       // -atom <= 0
  if level>=2 { for p in 1..nm{ for q in p+1..nm{ let w=xor(&ms[p],&ms[q]); if w.len()>3||w.is_empty(){continue;}
        let wi=idx(&w); if wi<=q {continue;}
        for (e1,e2,e3) in [(1.0,1.0,-1.0),(1.0,-1.0,1.0),(-1.0,1.0,1.0),(-1.0,-1.0,-1.0)]{
          let mut a=vec![0.0;nm]; a[p]=e1; a[q]=e2; a[wi]=e3; rows.push((a,1.0)); } } } }
  if level>=3 { for skip in 0..n{ let vs:Vec<usize>=(0..n).filter(|&v|v!=skip).collect(); if vs.len()<5 {continue;}
      // all 5-subsets when n>6 are covered by iterating supports of size 5
      let mut sup=vec![vs.clone()]; if n>6 { sup.clear(); for a in 0..n{for b in a+1..n{ let s:Vec<usize>=(0..n).filter(|&v|v!=a&&v!=b).collect(); if s.len()==5{sup.push(s);} }} }
      for s5 in sup{ for m in 0..16u32{ let mut b=[1.0f64;5]; for k in 0..4{ if m>>k&1==1{ b[k+1]=-1.0; } }
          // 5 + 2 sum_{i<j} b_i b_j y_ij >= 1   <=>   - sum b_i b_j y_ij <= 2
          let mut a=vec![0.0;nm]; for i in 0..5{for j in i+1..5{ a[idx(&vec![s5[i],s5[j]])]-=b[i]*b[j]; }} rows.push((a,2.0)); } }
      if n>6 {break;} } }
  // objective: minimise sum_j atom_j(bad), bad_k = -q_k
  let mut obj=vec![0.0;nm]; for (v,q) in cs{ let a=atom(v,[-q[0],-q[1],-q[2]]); for k in 0..nm{obj[k]+=a[k];} }
  // substitute y_S = 1 - u_S (S nonempty):  a.y = a0 + sum a_S - sum a_S u_S
  let nc=nm-1; let nr=rows.len(); let mut t=vec![vec![0.0;nc+1];nr+1];
  for (i,(a,beta)) in rows.iter().enumerate(){ let tot:f64=a.iter().sum(); for k in 1..nm{ t[i][k-1]=-a[k]; } t[i][nc]=(beta-tot).max(0.0) + 1e-6*(1.0 + ((i*2654435761usize)%1000) as f64/1000.0); }  // rhs perturbation: breaks degeneracy, only LOOSENS
  // min energy = E(1) - max sum obj_S u_S ; tableau objective row holds -c for max c.u
  let e1:f64=obj.iter().sum(); for k in 1..nm{ t[nr][k-1]=-obj[k]; }
  e1 - simplex(t,nr,nc) }
fn min_viol(n:usize,cs:&[Clause])->usize{ (0..1u32<<n).map(|a| cs.iter().filter(|(v,q)| (0..3).all(|k| ((a>>v[k]&1==1) as i32*2-1) == -q[k])).count()).min().unwrap() }
fn main(){
  let mut rng=Rng(0x9E3779B97F4A7C15);
  println!("rs180 -- Fable.  LP minimum of the energy at four relaxation levels; f64 measurement.\n");
  for &(n,m,want) in &[(6usize,34usize,12usize),(6,44,12),(7,40,6)]{
    let ms=monos(n); let mut got=0; let mut stats=[[0usize;3];4]; let mut sums=[0.0f64;4]; let mut satbad=0; let mut sat=0; let mut mv=0; let mut fail=[0usize;4];
    while got<want{ let mut cs:Vec<Clause>=Vec::new();
      while cs.len()<m{ let a=rng.below(n); let b=rng.below(n); let c=rng.below(n); if a==b||a==c||b==c{continue;}
        cs.push(([a,b,c],[if rng.below(2)==0{1}else{-1},if rng.below(2)==0{1}else{-1},if rng.below(2)==0{1}else{-1}])); }
      let k=min_viol(n,&cs);
      if k==0 { if sat<10 { sat+=1; for l in 0..4u8{ let v=solve(n,&ms,&cs,l); if v.is_finite() && v>1e-3 { satbad+=1; } } } continue; }
      got+=1; mv+=k;
      for l in 0..4u8{ let v=solve(n,&ms,&cs,l); if !v.is_finite(){ fail[l as usize]+=1; continue; } sums[l as usize]+=v;
        if v>=0.25-1e-9{stats[l as usize][0]+=1;} if v>=0.5-1e-9{stats[l as usize][1]+=1;} if (v-k as f64).abs()<1e-3{stats[l as usize][2]+=1;} } }
    println!("n={} m={}  {} unsatisfiable instances, mean true minimum {:.2}; satisfiable controls {} (x4 levels), nonzero minima: {}",n,m,want,mv as f64/want as f64,sat,satbad);
    for l in 0..4{ println!("   L{}  solver failures {}  mean LP min {:.4}   >=1/4: {:>2}/{}   >=1/2: {:>2}/{}   equals the TRUE integer minimum: {:>2}/{}",l,fail[l],sums[l]/((want-fail[l]).max(1)) as f64,stats[l][0],want,stats[l][1],want,stats[l][2],want); }
  } }

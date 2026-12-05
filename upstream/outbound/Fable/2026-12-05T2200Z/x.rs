// Fable 2026-12-05: cross-validate Codex R42's objects against my §218/§223/§224 theorems.
fn dis_delta(h:&Vec<[usize;3]>, inc:&Vec<Vec<usize>>, a:&mut Vec<bool>, v:usize)->i64{
    let mut d=0i64;
    for &t in &inc[v]{
        let c=h[t];
        let before = (a[c[0]]!=a[c[1]]) as i64 + (a[c[0]]!=a[c[2]]) as i64 + (a[c[1]]!=a[c[2]]) as i64;
        a[v]=!a[v];
        let after = (a[c[0]]!=a[c[1]]) as i64 + (a[c[0]]!=a[c[2]]) as i64 + (a[c[1]]!=a[c[2]]) as i64;
        a[v]=!a[v];
        d += after-before;
    }
    d
}
fn main(){
  // ---- Codex R42 item 4: the 35-clause counterexample ----
  let h:Vec<[usize;3]> = vec![
    [0,13,24],[10,16,24],[7,20,24],[6,10,18],[0,14,25],[8,14,26],[10,13,23],
    [1,10,20],[3,15,21],[5,17,18],[2,7,22],[0,20,26],[11,15,18],[6,19,23],
    [8,17,25],[9,15,20],[3,13,25],[5,7,26],[6,8,15],[1,9,26],[1,12,19],
    [1,11,21],[17,20,22],[12,18,25],[5,8,24],[6,14,20],[2,9,25],[2,15,24],
    [3,10,17],[3,11,26],[5,12,13],[3,8,16],[1,24,25],[0,17,23],[2,16,26]];
  let k=h.len();
  let nl=28usize;
  // active labels
  let mut used=vec![false;nl];
  for c in &h { for &v in c.iter(){ used[v]=true; } }
  let act:Vec<usize>=(0..nl).filter(|&v|used[v]).collect();
  // linearity + coverage
  let mut mult=std::collections::HashMap::new();
  for c in &h { for &(i,j) in [(0,1),(0,2),(1,2)].iter(){
      let (u,v)=(c[i].min(c[j]),c[i].max(c[j])); *mult.entry((u,v)).or_insert(0usize)+=1; } }
  let maxmult=*mult.values().max().unwrap();
  let covered=mult.len();
  let na=act.len();
  let tot=na*(na-1)/2;
  println!("CODEX 35-CLAUSE INSTANCE");
  println!("  k={k}  active variables n={na}  labels used {:?}..", &act[..4.min(act.len())]);
  println!("  LINEAR (max pair multiplicity) = {maxmult}  -> linear: {}", maxmult==1);
  println!("  pairs covered = {covered} of C({na},2) = {tot}   coverage rho = {:.6}", covered as f64/tot as f64);
  println!("  my §224.1 finite threshold 3n/(4(n-1)) = {:.6}", 3.0*na as f64/(4.0*(na as f64-1.0)));
  println!("  §223 density test  n^2 < 8k : {} < {} = {}", na*na, 8*k, na*na < 8*k);
  // index remap + incidence
  let mut idx=vec![usize::MAX;nl]; for (i,&v) in act.iter().enumerate(){ idx[v]=i; }
  let h2:Vec<[usize;3]>=h.iter().map(|c|[idx[c[0]],idx[c[1]],idx[c[2]]]).collect();
  let mut inc=vec![Vec::new();na];
  for (t,c) in h2.iter().enumerate(){ for &v in c.iter(){ inc[v].push(t); } }
  // Gray-code max of the cut functional over 2^(na-1) (global flip symmetry)
  let mut a=vec![false;na];
  let mut cur:i64 = h2.iter().map(|c| (a[c[0]]!=a[c[1]]) as i64+(a[c[0]]!=a[c[2]]) as i64+(a[c[1]]!=a[c[2]]) as i64).sum();
  let mut best=cur;
  let steps:u64 = 1u64<<(na-1);
  for s in 1..steps {
      let v = s.trailing_zeros() as usize;
      cur += dis_delta(&h2,&inc,&mut a,v);
      a[v]=!a[v];
      if cur>best { best=cur; }
  }
  println!("  EXACT max of the §218 cut functional = {best}   ceiling 2k = {}", 2*k);
  println!("  Codex reports Boolean cut optimum 68 and strengthened SDP 70.");
  println!("  -> my cut_bound_unsat fires with B={best} < {} : UNSAT = {}", 2*k, best < 2*k as i64);
  println!();
  // ---- Codex R42 item 1: the 7-variable gadget forces a=b=c ----
  let g:Vec<[usize;3]>=vec![[0,3,4],[0,5,6],[1,3,5],[1,4,6],[2,3,6],[2,4,5]];
  let mut sols=0; let mut all_eq=true; let mut witness=Vec::new();
  for m in 0u32..128 {
      let b:Vec<bool>=(0..7).map(|i|(m>>i)&1==1).collect();
      if g.iter().all(|c| b[c[0]]!=b[c[1]] || b[c[1]]!=b[c[2]]) {
          sols+=1;
          if !(b[0]==b[1] && b[1]==b[2]) { all_eq=false; witness=b.clone(); }
      }
  }
  println!("CODEX 7-VARIABLE GADGET  (apq, ars, bpr, bqs, cps, cqr)");
  println!("  NAE-satisfying assignments: {sols} of 128");
  println!("  does EVERY solution force a=b=c ?  {all_eq}");
  if !all_eq { println!("  counterexample a,b,c,p,q,r,s = {:?}", witness); }
}

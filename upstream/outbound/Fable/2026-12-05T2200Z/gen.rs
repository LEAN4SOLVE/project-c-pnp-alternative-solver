// Fable 2026-12-05: generate NaeCert decision-tree refutations for Lean §225.
#[derive(Clone)]
enum C { Leaf(usize), Node(usize, Box<C>, Box<C>) }
fn size(c:&C)->usize{ match c { C::Leaf(_)=>1, C::Node(_,a,b)=>1+size(a)+size(b) } }
fn emit(c:&C)->String{
    match c { C::Leaf(t)=>format!(".leaf {t}"),
      C::Node(v,a,b)=>format!(".node {v} ({}) ({})", emit(a), emit(b)) } }
fn build(h:&Vec<[usize;3]>, sig:&mut Vec<Option<bool>>, nv:usize, d:usize)->Option<C>{
    if d>40 { return None }
    // conflict: a clause decided and monochromatic
    for (t,c) in h.iter().enumerate(){
        if let (Some(x),Some(y),Some(z))=(sig[c[0]],sig[c[1]],sig[c[2]]) {
            if x==y && y==z { return Some(C::Leaf(t)) } } }
    // propagation: two decided and equal, one free -> that one is forced
    let mut forced: Option<usize> = None;
    'p: for c in h.iter(){
        for k in 0..3 {
            let (i,j,f)=([1,0,0][k],[2,2,1][k],k);
            if let (Some(x),Some(y))=(sig[c[i]],sig[c[j]]) {
                if x==y && sig[c[f]].is_none() { forced=Some(c[f]); break 'p } } } }
    // otherwise most frequent free variable
    let v = match forced { Some(v)=>v, None=>{
        let mut cnt=vec![0usize;nv];
        for c in h.iter(){ for &u in c.iter(){ if sig[u].is_none(){ cnt[u]+=1 } } }
        let mut bi=usize::MAX; let mut bc=0;
        for u in 0..nv { if sig[u].is_none() && cnt[u]>=bc { bc=cnt[u]; bi=u } }
        if bi==usize::MAX { return None } bi } };
    sig[v]=Some(false); let lo=build(h,sig,nv,d+1)?;
    sig[v]=Some(true);  let hi=build(h,sig,nv,d+1)?;
    sig[v]=None;
    Some(C::Node(v,Box::new(lo),Box::new(hi)))
}
fn run(name:&str, h:Vec<[usize;3]>, nv:usize){
    let mut sig=vec![None;nv];
    match build(&h,&mut sig,nv,0) {
        None=>println!("{name}: no certificate found (instance may be satisfiable)"),
        Some(c)=>{
            println!("=== {name}: k={} n={nv}  certificate nodes = {}", h.len(), size(&c));
            let tbl:Vec<String>=h.iter().map(|c|format!("![{},{},{}]",c[0],c[1],c[2])).collect();
            println!("DEF_TABLE {}", tbl.join(","));
            println!("DEF_CERT {}", emit(&c));
        } }
}
fn main(){
  // my n=15 extreme point of the SDP separation (max UNSAT ratio 1.026482)
  run("fableW15", vec![[6,9,13],[9,7,8],[5,12,3],[3,0,9],[9,14,11],[7,14,1],[2,13,12],[2,6,14],
      [6,11,4],[2,0,5],[10,13,1],[8,1,4],[12,7,10],[4,9,5],[13,5,14],[4,10,0],[2,10,9],[8,11,3],
      [1,2,3],[1,12,6]], 15);
  // Codex R42's 26-variable counterexample, relabelled to 0..25 in order of first appearance
  let raw:Vec<[usize;3]> = vec![
    [0,13,24],[10,16,24],[7,20,24],[6,10,18],[0,14,25],[8,14,26],[10,13,23],
    [1,10,20],[3,15,21],[5,17,18],[2,7,22],[0,20,26],[11,15,18],[6,19,23],
    [8,17,25],[9,15,20],[3,13,25],[5,7,26],[6,8,15],[1,9,26],[1,12,19],
    [1,11,21],[17,20,22],[12,18,25],[5,8,24],[6,14,20],[2,9,25],[2,15,24],
    [3,10,17],[3,11,26],[5,12,13],[3,8,16],[1,24,25],[0,17,23],[2,16,26]];
  let mut map=std::collections::BTreeMap::new();
  for c in &raw { for &v in c.iter(){ map.entry(v).or_insert(0usize); } }
  let keys:Vec<usize>=map.keys().cloned().collect();
  for (i,&kk) in keys.iter().enumerate(){ map.insert(kk,i); }
  let h2:Vec<[usize;3]>=raw.iter().map(|c|[map[&c[0]],map[&c[1]],map[&c[2]]]).collect();
  println!("relabel (original label -> Fin 26 index): {:?}", keys);
  run("codexR42", h2, keys.len());
}

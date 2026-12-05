// Fable 2026-12-05: minimum probing depth WITH learning (a failed literal forces its complement
// and re-propagates) — the standard failed-literal-probing definition.
type Sig = Vec<Option<bool>>;
fn propagate(h:&Vec<[usize;3]>, s:&mut Sig)->bool{
    loop{ let mut ch=false;
        for c in h.iter(){
            let d:[Option<bool>;3]=[s[c[0]],s[c[1]],s[c[2]]];
            let known:Vec<bool>=d.iter().filter_map(|x|*x).collect();
            if known.len()==3 { if known[0]==known[1]&&known[1]==known[2] { return true } }
            else if known.len()==2 && known[0]==known[1] {
                let f=(0..3).find(|&i|d[i].is_none()).unwrap();
                s[c[f]]=Some(!known[0]); ch=true; } }
        if !ch { return false } }
}
fn analyze(h:&Vec<[usize;3]>, s0:&Sig, nv:usize, d:usize)->bool{
    let mut s=s0.clone();
    if propagate(h,&mut s) { return true }
    if d==0 { return false }
    loop{
        let mut progress=false;
        for v in 0..nv {
            if s[v].is_some() { continue }
            let f={ let mut u=s.clone(); u[v]=Some(false); analyze(h,&u,nv,d-1) };
            let t={ let mut u=s.clone(); u[v]=Some(true);  analyze(h,&u,nv,d-1) };
            if f && t { return true }
            if f { s[v]=Some(true);  if propagate(h,&mut s) { return true } progress=true; break }
            if t { s[v]=Some(false); if propagate(h,&mut s) { return true } progress=true; break }
        }
        if !progress { return false }
    }
}
fn mind(name:&str, h:Vec<[usize;3]>, nv:usize, cap:usize){
    let s:Sig=vec![None;nv];
    for d in 0..=cap {
        if analyze(&h,&s,nv,d) { println!("  {name:<10} n={nv:<3} k={:<3} -> REFUTED at probing depth {d}", h.len()); return } }
    println!("  {name:<10} n={nv:<3} k={:<3} -> not refuted at depth <= {cap}", h.len());
}
fn main(){
  println!("MINIMUM FAILED-LITERAL PROBING DEPTH, WITH LEARNING (depth 0 = NAE unit propagation alone)");
  mind("fano", vec![[0,1,2],[0,3,4],[0,5,6],[1,3,5],[1,4,6],[2,3,6],[2,4,5]], 7, 4);
  mind("sts9", vec![[0,1,2],[3,4,5],[6,7,8],[0,3,6],[1,4,7],[2,5,8],[0,4,8],[1,5,6],[2,3,7],
     [0,5,7],[1,3,8],[2,4,6]], 9, 4);
  mind("sdpW", vec![[0,5,10],[6,5,8],[2,1,4],[9,2,7],[4,7,11],[1,0,6],[3,2,0],[3,6,9],
     [7,0,8],[8,11,1],[9,8,4],[3,4,5],[10,7,1],[9,10,11],[5,9,1]], 12, 4);
  mind("fableW15", vec![[6,9,13],[9,7,8],[5,12,3],[3,0,9],[9,14,11],[7,14,1],[2,13,12],[2,6,14],
     [6,11,4],[2,0,5],[10,13,1],[8,1,4],[12,7,10],[4,9,5],[13,5,14],[4,10,0],[2,10,9],[8,11,3],
     [1,2,3],[1,12,6]], 15, 4);
  mind("codexR42", vec![[0,12,23],[9,15,23],[6,19,23],[5,9,17],[0,13,24],[7,13,25],[9,12,22],
     [1,9,19],[3,14,20],[4,16,17],[2,6,21],[0,19,25],[10,14,17],[5,18,22],[7,16,24],[8,14,19],
     [3,12,24],[4,6,25],[5,7,14],[1,8,25],[1,11,18],[1,10,20],[16,19,21],[11,17,24],[4,7,23],
     [5,13,19],[2,8,24],[2,14,23],[3,9,16],[3,10,25],[4,11,12],[3,7,15],[1,23,24],[0,16,22],
     [2,15,25]], 26, 3);
}

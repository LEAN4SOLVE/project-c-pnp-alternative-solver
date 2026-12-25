//! True 1-in-3 / 2-in-3 Tseitin-style source instances.
//! This anchors the source family independently of the NAE compilation.

fn brute(edges: &[(usize,usize)], verts: usize, odd: usize) -> (usize,usize) {
    let mut inc=vec![Vec::new();verts];
    for (i,&(u,v)) in edges.iter().enumerate(){inc[u].push(i);inc[v].push(i);}
    let mut sat=0usize;
    for mask in 0u64..(1u64<<edges.len()) {
        let ok=(0..verts).all(|v| {
            let w=inc[v].iter().map(|&e|((mask>>e)&1) as usize).sum::<usize>();
            w == if v==odd {2} else {1}
        });
        if ok {sat+=1;}
    }
    (sat,edges.len())
}

fn k33()->(Vec<(usize,usize)>,usize){
    let mut e=Vec::new();for u in 0..3{for v in 0..3{e.push((u,3+v));}}(e,6)
}
fn cube()->(Vec<(usize,usize)>,usize){
    let mut e=Vec::new();for v in 0..8{for b in 0..3{let w=v^(1<<b);if v<w{e.push((v,w));}}}(e,8)
}
fn heawood()->(Vec<(usize,usize)>,usize){
    let lines=[[0,1,3],[1,2,4],[2,3,5],[3,4,6],[4,5,0],[5,6,1],[6,0,2]];
    let mut e=Vec::new();for (j,l) in lines.iter().enumerate(){for &p in l{e.push((p,7+j));}}(e,14)
}
fn main(){
    for (name,(e,v)) in [("K3,3",k33()),("Q3",cube()),("Heawood",heawood())] {
        let (sat,vars)=brute(&e,v,v-1);
        println!("{} vertices={} edges={} clauses={} satisfying_assignments={}",name,v,vars,v,sat);
        assert_eq!(sat,0);
    }
}

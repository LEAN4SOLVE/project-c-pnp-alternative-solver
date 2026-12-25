use std::collections::HashMap;

fn main() {
    let cls: [[usize;3];42] = [
        [17,20,27],[0,7,15],[2,8,18],[1,20,23],[8,20,25],[1,16,25],
        [5,18,26],[15,19,21],[3,9,12],[9,10,26],[6,12,13],[5,6,16],
        [6,22,24],[11,20,24],[11,12,22],[13,19,22],[0,8,13],[11,17,26],
        [1,4,19],[2,3,27],[1,9,22],[3,10,16],[6,9,18],[2,7,25],
        [8,19,24],[10,15,24],[12,14,21],[7,10,17],[0,18,23],[0,4,11],
        [7,13,16],[4,9,23],[3,15,22],[1,5,11],[14,17,24],[3,8,14],
        [8,15,26],[16,22,27],[3,21,23],[2,5,20],[5,14,19],[11,16,21],
    ];
    let mut deg = [0usize;28];
    let mut pairs: HashMap<(usize,usize),usize> = HashMap::new();
    for c in cls {
        for &v in &c { deg[v] += 1; }
        for i in 0..3 { for j in (i+1)..3 {
            let p = if c[i] < c[j] {(c[i],c[j])} else {(c[j],c[i])};
            *pairs.entry(p).or_insert(0) += 1;
        }}
    }
    let maxdeg = *deg.iter().max().unwrap();
    let maxpair = *pairs.values().max().unwrap();
    println!("clauses={} variables=28 max_degree={} max_pair_multiplicity={}", cls.len(), maxdeg, maxpair);
    println!("degrees={:?}", deg);
    println!("strict_DEG4={}", maxdeg <= 4);
}

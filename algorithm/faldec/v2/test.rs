include!("pcext.rs");
fn main() {
    // K5^3: 10 clauses, all triples on 5 vars
    let mut cl = Vec::new();
    for i in 0..5 { for j in (i + 1)..5 { for k in (j + 1)..5 { cl.push(vec![(i, 0u8), (j, 0u8), (k, 0u8)]); }}}
    println!("K5^3 dynamic PC degree 3: {}", pc_refutes(5, &cl, 3));
    println!("K5^3 dynamic PC degree 2: {}", pc_refutes(5, &cl, 2));
    // Fano
    let fano: Vec<Vec<(usize, u8)>> = [[0,1,2],[0,3,4],[0,5,6],[1,3,5],[1,4,6],[2,3,6],[2,4,5]].iter()
        .map(|c| c.iter().map(|&v| (v as usize, 0u8)).collect()).collect();
    println!("Fano dynamic PC degree 3: {}", pc_refutes(7, &fano, 3));
    println!("Fano dynamic PC degree 4: {}", pc_refutes(7, &fano, 4));
    // K7^(4): 35 clauses, arity 4
    let mut k74 = Vec::new();
    for i in 0..7 { for j in (i+1)..7 { for k in (j+1)..7 { for l in (k+1)..7 { k74.push(vec![(i,0u8),(j,0u8),(k,0u8),(l,0u8)]); }}}}
    println!("K7^4 dynamic PC degree 3: {}", pc_refutes(7, &k74, 3));
}

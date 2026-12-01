// Replays two exact orders and samples permutations of the same strict 3-CNF.
// An edge (a,b) of the four-cube is the forbidden set of one three-literal clause.
type Edge = (usize, usize);
const WITNESS: [Edge; 14] = [
    (2,3),(12,13),(3,7),(8,10),(10,11),(10,14),(1,5),
    (4,5),(5,13),(5,7),(9,11),(2,6),(8,9),(14,15),
];
fn parity(x: usize) -> i128 { if x.count_ones() % 2 == 0 {1} else {-1} }
fn projected(rows: &[Edge]) -> i128 {
    let mut point = [1i128; 16];
    for &(a,b) in rows {
        point[a] = 0;
        point[b] = 0;
        let coefficient: i128 = (0..16).map(|x| parity(x)*point[x]).sum();
        for (x,v) in point.iter_mut().enumerate() { *v = 16 * *v - coefficient*parity(x); }
    }
    point.into_iter().sum()
}
fn main() {
    let mut word = WITNESS;
    let mut canonical = word;
    canonical.sort();
    assert!(canonical.windows(2).all(|a| a[0] != a[1]));
    assert!(word.iter().all(|&(a,b)| (a^b).count_ones()==1));
    let solutions: Vec<_> = (0..16).filter(|&x| word.iter().all(|&(a,b)| x!=a && x!=b)).collect();
    assert_eq!(solutions, vec![0]);
    assert_eq!(projected(&word), -30350386397184);
    assert_eq!(projected(&canonical), 65519369349758976);
    let mut seed = 0x31D69u64;
    let mut counts = [0u32;3];
    for _ in 0..65536 {
        for i in (1..word.len()).rev() {
            seed ^= seed<<13; seed ^= seed>>7; seed ^= seed<<17;
            word.swap(i, (seed % (i+1) as u64) as usize);
        }
        counts[(projected(&word).signum()+1) as usize] += 1;
    }
    println!("4 variables, 14 distinct strict clauses, unique model 0; input and sorted masses {}/{} and {}/{}.",
      projected(&WITNESS),16i128.pow(15),projected(&canonical),16i128.pow(15));
    println!("65,536 seeded permutations: {} negative, {} zero, {} positive.", counts[0],counts[1],counts[2]);
}

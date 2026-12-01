// Construct an optimal orientation and a subset certifying its global cost.
// Vertices demand two incoming edges. The CNF contains, at each vertex, a
// disjunction of incoming literals for each possible omitted incident edge.
use std::collections::VecDeque;

type Edge = (usize, usize);

fn augment(
    slot: usize,
    incident: &[Vec<usize>],
    used: &mut [Option<usize>],
    visited: &mut [bool],
) -> bool {
    for &edge in &incident[slot / 2] {
        if visited[edge] {
            continue;
        }
        visited[edge] = true;
        if used[edge].is_none() || augment(used[edge].unwrap(), incident, used, visited) {
            used[edge] = Some(slot);
            return true;
        }
    }
    false
}

fn clause_cost(degrees: &[usize], incoming: &[usize]) -> usize {
    degrees
        .iter()
        .zip(incoming)
        .map(|(&d, &k)| match k {
            0 => d,
            1 => 1,
            _ => 0,
        })
        .sum()
}

fn optimize(n: usize, edges: &[Edge], incident: &[Vec<usize>]) -> usize {
    let mut used = vec![None; edges.len()];
    let mut failed = Vec::new();
    for pass in 0..2 {
        for vertex in 0..n {
            let slot = 2 * vertex + pass;
            if !augment(slot, incident, &mut used, &mut vec![false; edges.len()]) {
                assert_eq!(
                    pass, 1,
                    "a primary slot failed on a minimum-degree-two graph"
                );
                failed.push(slot);
            }
        }
    }
    let mut incoming = vec![0; n];
    for (i, &(a, b)) in edges.iter().enumerate() {
        let owner = used[i].map_or(a, |s| s / 2);
        assert!(owner == a || owner == b);
        incoming[owner] += 1;
    }
    let degrees: Vec<_> = incident.iter().map(Vec::len).collect();
    let cost = clause_cost(&degrees, &incoming);
    assert_eq!(cost, failed.len());

    // Expose the Hall set by alternating reachability from unmatched slots.
    let mut pending = VecDeque::from(failed);
    let mut reached = vec![false; n];
    while let Some(slot) = pending.pop_front() {
        let v = slot / 2;
        if reached[v] {
            continue;
        }
        reached[v] = true;
        for &e in &incident[v] {
            pending.push_back(used[e].expect("augmenting path left unused"));
        }
    }
    let demand = 2 * reached.iter().filter(|&&x| x).count();
    let supply = edges
        .iter()
        .filter(|&&(a, b)| reached[a] || reached[b])
        .count();
    assert_eq!(
        demand,
        supply + cost,
        "subset deficit must match the constructed orientation"
    );
    cost
}

fn brute_minimum(n: usize, edges: &[Edge], incident: &[Vec<usize>]) -> usize {
    // Evaluate the clauses themselves, independently of the matching algorithm.
    let mut clauses = Vec::new();
    for v in 0..n {
        for &omit in &incident[v] {
            let mut positive = 0usize;
            let mut negative = 0usize;
            for &e in &incident[v] {
                if e == omit {
                    continue;
                }
                if edges[e].1 == v {
                    positive |= 1 << e;
                } else {
                    negative |= 1 << e;
                }
            }
            clauses.push((positive, negative));
        }
    }
    let mut best = clauses.len();
    for x in 0..1usize << edges.len() {
        let score = clauses
            .iter()
            .filter(|&&(p, q)| p & x == 0 && q & !x == 0)
            .count();
        best = best.min(score);
        if best == 0 {
            break;
        }
    }
    best
}

// Visit every full assignment, including the padding bit. Evaluate the actual
// DIMACS clauses, updating just the occurrences of the Gray-code flip.
fn histogram(path: &str) {
    let source = std::fs::read_to_string(path).unwrap();
    let mut lines = source
        .lines()
        .filter(|l| !l.is_empty() && !l.starts_with('c'));
    let head: Vec<_> = lines.next().unwrap().split_whitespace().collect();
    assert_eq!(&head[..2], &["p", "cnf"]);
    let n: usize = head[2].parse().unwrap();
    let m: usize = head[3].parse().unwrap();
    assert!(n <= 24);
    let mut occurrences = vec![Vec::new(); n];
    let mut satisfied = vec![0i32; m];
    let mut clause = 0;
    for token in lines.flat_map(str::split_whitespace) {
        let lit: i32 = token.parse().unwrap();
        if lit == 0 {
            clause += 1;
            continue;
        }
        let v = lit.unsigned_abs() as usize - 1;
        occurrences[v].push((clause, lit > 0));
        if lit < 0 {
            satisfied[clause] += 1;
        }
    }
    assert_eq!(clause, m);
    let mut false_count = satisfied.iter().filter(|&&k| k == 0).count();
    let mut counts = vec![0u64; m + 1];
    counts[false_count] = 1;
    let mut assignment = 0;
    for time in 1usize..(1usize << n) {
        let v = time.trailing_zeros() as usize;
        assignment ^= 1usize << v;
        let value = assignment & (1usize << v) != 0;
        for &(c, positive) in &occurrences[v] {
            let old = satisfied[c];
            satisfied[c] += if value == positive { 1 } else { -1 };
            if old == 0 {
                false_count -= 1;
            }
            if satisfied[c] == 0 {
                false_count += 1;
            }
        }
        counts[false_count] += 1;
    }
    assert_eq!(counts.iter().sum::<u64>(), 1u64 << n);
    println!("violated\tassignments");
    for (k, num) in counts.iter().enumerate() {
        if *num != 0 {
            println!("{k}\t{num}");
        }
    }
}

fn main() {
    if let Some(path) = std::env::args().nth(1) {
        histogram(&path);
        return;
    }
    for n in 3..=6 {
        let universe: Vec<Edge> = (0..n).flat_map(|a| (0..a).map(move |b| (a, b))).collect();
        let mut graph_count = 0;
        let mut positive = 0;
        let mut max_gap = 0;
        for selected in 0..1usize << universe.len() {
            let edges: Vec<Edge> = universe
                .iter()
                .enumerate()
                .filter_map(|(i, &e)| (selected & (1 << i) != 0).then_some(e))
                .collect();
            let mut incident = vec![Vec::new(); n];
            for (i, &(a, b)) in edges.iter().enumerate() {
                incident[a].push(i);
                incident[b].push(i);
            }
            if !incident.iter().all(|s| (2..=4).contains(&s.len())) {
                continue;
            }
            let optimum = optimize(n, &edges, &incident);
            assert_eq!(brute_minimum(n, &edges, &incident), optimum);
            graph_count += 1;
            positive += (optimum > 0) as usize;
            max_gap = max_gap.max(optimum);
        }
        println!("n={n}: graphs={graph_count}, positive_optima={positive}, maximum={max_gap}");
    }
}

//! Export a provenance-tracked GF(2) degree-5 certificate for the BJ relation
//! q = 1 + y + z.  Every generated row receives an origin bit; Gaussian XOR
//! reduction propagates origins, so reducing q to zero yields an explicit list
//! of source rows whose XOR is q.

use std::collections::HashMap;
use std::fs;

fn xor_rows(a: &[u32], b: &[u32]) -> Vec<u32> {
    let mut i=0; let mut j=0; let mut o=Vec::with_capacity(a.len()+b.len());
    while i<a.len() || j<b.len() { match (a.get(i),b.get(j)) {
        (Some(&x),Some(&y)) if x<y => {o.push(x);i+=1;}
        (Some(&x),Some(&y)) if y<x => {o.push(y);j+=1;}
        (Some(_),Some(_)) => {i+=1;j+=1;}
        (Some(&x),None) => {o.push(x);i+=1;}
        (None,Some(&y)) => {o.push(y);j+=1;}
        (None,None)=>{}
    }} o
}

fn xor_bits(a: &mut [u64], b: &[u64]) { for (x,y) in a.iter_mut().zip(b) { *x ^= *y; } }

fn monomials(n: usize, d: usize) -> (Vec<u32>, HashMap<u32,usize>) {
    let mut o=Vec::new();
    fn rec(n:usize,left:usize,start:usize,mask:u32,o:&mut Vec<u32>){
        if left==0 {o.push(mask);return;}
        for v in start..=n-left {rec(n,left-1,v+1,mask|(1u32<<v),o)}
    }
    for k in 0..=d {rec(n,k,0,0,&mut o)}
    let h=o.iter().enumerate().map(|(i,&m)|(m,i)).collect(); (o,h)
}

fn clauses()->Vec<[usize;3]>{vec![
    [0,3,4],[0,5,6],[1,3,5],[1,4,6],[2,3,6],[2,4,5],
    [7,10,11],[7,12,13],[8,10,12],[8,11,13],[9,10,13],[9,11,12],
    [14,0,1],[15,7,8],[2,16,17],[9,18,19],[9,20,21],
    [16,18,20],[16,19,21],[17,18,21],[17,19,20]]}

fn terms(c:[usize;3])->Vec<u32>{let a=1u32<<c[0];let b=1u32<<c[1];let d=1u32<<c[2];vec![0,a,b,d,a|b,b|d,a|d]}

struct Rec { generator:usize, shift:u32, row:Vec<u32> }
struct Entry { row:Vec<u32>, origin:Vec<u64> }

fn main(){
    let n=22usize; let degree=5usize;
    let (mons,index)=monomials(n,degree);
    let max_shift=degree-2;
    let mut records=Vec::<Rec>::new();
    for (gi,g) in clauses().into_iter().map(terms).enumerate(){
        for &shift in mons.iter().filter(|m|m.count_ones() as usize<=max_shift){
            let mut row=g.iter().map(|&t|shift|t).collect::<Vec<_>>(); row.sort_unstable();
            let mut parity=Vec::new();
            for m in row {if parity.last()==Some(&m){parity.pop();}else{parity.push(m)}}
            records.push(Rec{generator:gi,shift,row:parity});
        }
    }
    let origin_words=(records.len()+63)/64;
    let mut basis=HashMap::<usize,Entry>::new();
    for (rid,rec) in records.iter().enumerate(){
        let mut row=rec.row.clone(); let mut origin=vec![0u64;origin_words]; origin[rid/64]|=1u64<<(rid%64);
        loop {
            let Some(&mask)=row.last() else {break}; let lead=index[&mask];
            let Some(old)=basis.get(&lead) else {break};
            row=xor_rows(&row,&old.row); xor_bits(&mut origin,&old.origin);
        }
        if row.is_empty(){continue}
        let lead=index[row.last().unwrap()]; basis.insert(lead,Entry{row,origin});
    }
    let target=vec![0u32,1u32<<14,1u32<<15];
    let mut row=target.clone(); let mut origin=vec![0u64;origin_words];
    loop {
        let Some(&mask)=row.last() else {break}; let lead=index[&mask];
        let Some(old)=basis.get(&lead) else {break};
        row=xor_rows(&row,&old.row); xor_bits(&mut origin,&old.origin);
    }
    assert!(row.is_empty(),"target did not reduce to zero");
    let mut selected=Vec::<usize>::new();
    for (w,&bits) in origin.iter().enumerate(){let mut x=bits;while x!=0{let b=x.trailing_zeros() as usize;selected.push(w*64+b);x&=x-1;}}
    selected.sort_unstable(); selected.retain(|&i|i<records.len());
    let mut check=Vec::new(); for &i in &selected {check=xor_rows(&check,&records[i].row);}
    assert_eq!(check,target);
    let mut out=String::new(); out.push_str("{\"degree\":5,\"variable_count\":22,\"target\":[0,16384,32768],\"generated_rows\":"); out.push_str(&records.len().to_string()); out.push_str(",\"selected_rows\":[");
    for (i,id) in selected.iter().enumerate(){if i>0{out.push(',')}let r=&records[*id];out.push_str(&format!("{{\"id\":{},\"generator\":{},\"shift\":{}}}",id,r.generator,r.shift));} out.push_str("]}\n");
    fs::write("coordination/bj_deg5_certificate.json",out).expect("write certificate");
    println!("degree=5 generated_rows={} pivots={} selected_rows={} target_verified=true output=coordination/bj_deg5_certificate.json",records.len(),basis.len(),selected.len());
}

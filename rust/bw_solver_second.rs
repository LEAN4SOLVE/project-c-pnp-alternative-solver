//! Measured Wiedemann/Berlekamp--Massey toy solver over GF(2).
//! The certificate verifier is exact; the solver is deliberately tested on a
//! small nonsingular toy matrix before any asymptotic claim is made.

struct SparseGF2 { rows: usize, cols: usize, ptr: Vec<usize>, idx: Vec<u32> }

impl SparseGF2 {
    fn mul(&self, x: &[u8], y: &mut [u8]) {
        for r in 0..self.rows {
            y[r] = self.ptr[r..=r+1].windows(2).next().map(|_| 0).unwrap_or(0);
            let mut a = 0;
            for p in self.ptr[r]..self.ptr[r+1] { a ^= x[self.idx[p] as usize]; }
            y[r] = a;
        }
    }
    fn mul_t(&self, y: &[u8], z: &mut [u8]) {
        z.fill(0);
        for r in 0..self.rows { if y[r] != 0 {
            for p in self.ptr[r]..self.ptr[r+1] { z[self.idx[p] as usize] ^= 1; }
        }}
    }
    fn verify(&self, y: &[u8]) -> bool {
        let mut z = vec![0; self.cols]; self.mul_t(y, &mut z);
        z[0] == 1 && z[1..].iter().all(|&x| x == 0)
    }
}

fn bm(s: &[u8]) -> Vec<u8> {
    let n=s.len(); let mut c=vec![0;n+1]; let mut b=vec![0;n+1];
    c[0]=1; b[0]=1; let (mut l,mut m)=(0usize,1usize);
    for k in 0..n {
        let mut d=s[k]; for i in 1..=l { d ^= c[i] & s[k-i]; }
        if d != 0 { let t=c.clone(); for i in 0..n+1-m { c[i+m]^=b[i]; }
            if 2*l <= k { l=k+1-l; b=t; m=1; } else { m+=1; }
        } else { m+=1; }
    }
    c.truncate(l+1); c
}

fn solve(mat: &SparseGF2) -> Option<Vec<u8>> {
    let mut e=vec![0;mat.cols];e[0]=1; let mut b=vec![0;mat.rows];mat.mul(&e,&mut b);
    let r=mat.rows; let mut state=b.clone(); let mut seq=vec![0;r*2+2];
    for k in 0..seq.len() { seq[k]=state.iter().fold(0,|a,&x|a^x); let mut t=vec![0;mat.cols];mat.mul_t(&state,&mut t);mat.mul(&t,&mut state); }
    let p=bm(&seq); let l=p.len().saturating_sub(1); if l==0{return None}
    let mut y=vec![0;r]; let mut cur=b; for j in 0..l { if p[l-1-j]!=0 { for i in 0..r{y[i]^=cur[i];} }
        let mut t=vec![0;mat.cols];mat.mul_t(&cur,&mut t);mat.mul(&t,&mut cur);
    }
    mat.verify(&y).then_some(y)
}

fn main(){
    let m=SparseGF2{rows:4,cols:4,ptr:vec![0,2,4,6,7],idx:vec![0,1,1,2,2,3,3]};
    let y=solve(&m).expect("verified dual certificate"); assert!(m.verify(&y));
    println!("verified y={:?} rows={} cols={} nnz={}",y,m.rows,m.cols,m.idx.len());
}


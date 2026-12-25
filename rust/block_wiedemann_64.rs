//! 64-lane sparse GF(2) matrix-vector and deterministic certificate core.
//! This is a measured matrix core, not by itself a complete Wiedemann solver.

#[derive(Clone, Copy, Default, Debug)]
struct BwResources { word_xors: u64, word_touches: u64, matvec_passes: u64 }

struct SparseGF2Matrix { rows: usize, cols: usize, ptr: Vec<usize>, idx: Vec<u32> }

impl SparseGF2Matrix {
    fn mul64(&self, x: &[u64], y: &mut [u64], r: &mut BwResources) {
        for row in 0..self.rows {
            let mut acc = 0u64;
            for p in self.ptr[row]..self.ptr[row + 1] {
                acc ^= x[self.idx[p] as usize];
                r.word_xors += 1; r.word_touches += 2;
            }
            y[row] = acc; r.word_touches += 1;
        }
        r.matvec_passes += 1;
    }

    fn mul_t64(&self, y: &[u64], z: &mut [u64], r: &mut BwResources) {
        z.fill(0);
        for row in 0..self.rows {
            if y[row] == 0 { continue; }
            r.word_touches += 1;
            for p in self.ptr[row]..self.ptr[row + 1] {
                z[self.idx[p] as usize] ^= y[row];
                r.word_xors += 1; r.word_touches += 2;
            }
        }
        r.matvec_passes += 1;
    }

    fn mul_mmt64(&self, v: &[u64], scratch: &mut [u64], out: &mut [u64], r: &mut BwResources) {
        self.mul_t64(v, scratch, r);
        self.mul64(scratch, out, r);
    }

    fn verify_refutation(&self, y: &[bool]) -> bool {
        let mut parity = vec![false; self.cols];
        for row in 0..self.rows {
            if y[row] {
                for p in self.ptr[row]..self.ptr[row + 1] {
                    parity[self.idx[p] as usize] = !parity[self.idx[p] as usize];
                }
            }
        }
        parity[0] && parity[1..].iter().all(|&b| !b)
    }
}

fn main() {
    let m = SparseGF2Matrix {
        rows: 3, cols: 3, ptr: vec![0, 2, 4, 5], idx: vec![0, 1, 1, 2, 2],
    };
    assert!(m.verify_refutation(&[true, true, true]));
    assert!(!m.verify_refutation(&[true, false, true]));
    let x = vec![u64::MAX, 0xAAAA_AAAA_AAAA_AAAAu64, 0x5555_5555_5555_5555u64];
    let mut scratch = vec![0u64; m.cols];
    let mut out = vec![0u64; m.rows];
    let mut r = BwResources::default();
    m.mul_mmt64(&x, &mut scratch, &mut out, &mut r);
    println!("rows={} cols={} nnz={} resources={:?} output={:?}",
      m.rows, m.cols, m.idx.len(), r, out);
}

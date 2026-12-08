// Fable 2026-12-08.  The unikernel direction: the SAME bit-sliced NAE kernel with no operating
// system under it at all.  `no_std`, no allocator, no panic machinery, no main.  Compiled to a
// freestanding object it is the entire decision procedure, so every bit in the image is either
// instance data or evaluation state - nothing is runtime.
#![no_std]
#![no_main]

#[panic_handler]
fn ph(_: &core::panic::PanicInfo) -> ! { loop {} }

const STRIPE: [u64; 6] = [
    0xAAAA_AAAA_AAAA_AAAA, 0xCCCC_CCCC_CCCC_CCCC, 0xF0F0_F0F0_F0F0_F0F0,
    0xFF00_FF00_FF00_FF00, 0xFFFF_0000_FFFF_0000, 0xFFFF_FFFF_0000_0000,
];

#[inline(always)]
fn var_mask(j: usize, block: u64) -> u64 {
    if j < 6 { STRIPE[j] } else if (block >> (j - 6)) & 1 == 1 { u64::MAX } else { 0 }
}

/// Decide, with no OS: is there an assignment on `n` bits with no three consecutive equal?
/// 64 assignment contexts per word; returns the solution count of the first nonempty block.
#[no_mangle]
pub extern "C" fn nae_consecutive_count(n: usize, blocks: u64) -> u64 {
    let mut total: u64 = 0;
    let mut block: u64 = 0;
    while block < blocks {
        let mut live: u64 = u64::MAX;
        let mut a = var_mask(0, block);
        let mut b = var_mask(1, block);
        let mut j: usize = 2;
        while j < n {
            let c = var_mask(j, block);
            live &= !((a & b & c) | (!a & !b & !c));
            a = b; b = c; j += 1;
            if live == 0 { break; }
        }
        total += live.count_ones() as u64;
        block += 1;
    }
    total
}

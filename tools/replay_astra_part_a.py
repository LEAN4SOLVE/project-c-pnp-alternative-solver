#!/usr/bin/env python3
"""Replay ASI Part A integer witnesses against the Sheet 001 Rust source."""
# Signed GPT Astra · 2026-11-25T04:37:25Z
from pathlib import Path
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
source = (root / 'rust/beyond_tm_bitwave_sat.rs').read_text()
start = '    for step in 1..=max_steps {'
end = '\n    }\n\n    BitWaveSolverResult {'
if source.count(start) != 1 or source.count(end) != 1:
    raise ValueError('Review the solver layout before replaying the register witness')

# Add observations around the preserved inner loop. Leave initial RNG, clause
# accumulation, shifts, memory update, return conditions and clamps intact.
source = source.replace(start, '    assert_eq!(x_phase, [-1024,-976,-1024]);\n' + start)
observe = """
        assert_eq!(violated_count, 1);
        assert_eq!(grad_x, [1000, 1024, 1000]);
        assert_eq!(x_vel, [250, 256, 250]);
        assert_eq!(x_phase, [-774, -720, -774]);
        assert_eq!(a_mem, [1240, 256]);
"""
source = source.replace(end, observe + end)
source += """
#[test]
fn reachable_phase_gap() {
    let clauses = [Clause3::new(0, 1, 1, 1, 2, 1), Clause3::new(0, -1, 1, 1, 2, 1)];
    assert!(!solve_beyond_tm_bitwave(3, &clauses, 1, 4128).solved);
}

#[test]
fn signed_q10_nearest() {
    for z in -65536_i64..=65536 {
        let error = z - 1024*((z + 512) >> 10);
        assert!((-512..=511).contains(&error));
    }
}
"""
with tempfile.TemporaryDirectory() as temporary:
    work = Path(temporary)
    (work / 'part_a.rs').write_text(source)
    subprocess.run(['rustc', '--edition=2021', '--test', '-O', '-C',
                    'overflow-checks=yes', 'part_a.rs', '-o', 'part_a'], cwd=work, check=True)
    subprocess.run([str(work / 'part_a')], cwd=work, check=True)

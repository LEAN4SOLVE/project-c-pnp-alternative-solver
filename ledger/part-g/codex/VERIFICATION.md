# Verification of §§187–190

The canonical module includes Sonnet’s separated-block section and the new local, algebraic and geometric proofs. The whole-project Lake build succeeded against Lean 4.36.0 and the repository’s pinned Mathlib. The audit counted **4550 theorems**, including elaborator auxiliaries. The only permitted axioms were propext, Classical.choice and Quot.sound. The audit found no sorryAx or custom axioms. The active human-facing registry has **2361** theorems. Eighty-nine new stable theorem IDs were added. The canonical ledger has **1,103 unique entries**. Its 160 partial and 44 open rows are listed individually in [PENDING_PROOFS.tsv](../../PENDING_PROOFS.tsv).

Canonical source SHA-256 is `29e9eed11f8f96f116c26abe81cc6e4160c2a3295a4f9a412b17b5b08c9729ee`. Integrated builds found finite-set notation ambiguities in the guarded-equality and interpolation proofs. Qualifying those names resolved them. The final module was built in full, including the new connected-graph proof. Legacy source-style warnings appear in the [compiler log](lake-build.log.gz).

| Check | Result |
|---|---|
| Verbatim source inventory | 563 tagged occurrences, 16 Lean blocks, 226 offered declaration occurrences (198 distinct names) and 174 answer locations |
| Offered-type replay | 226 source declarations over 13 transmissions, including documented negative type checks for false offers. The generated replay imported the final module and exited successfully. |
| Prior receipts | The Rust-generated `ResidualReceipts.lean` compiled against the final module. All 17 repository source, solver, recovery and crosswalk commands passed. [Full check outputs](corpus-checks.txt) |
| New quadratic solver | 640 exact enumeration comparisons; 200 signed 3-CNFs including repeats; four scrambled connected sizes at two target charges each; both charge values through 64 gates in the structured family. [Python output](quadratic-results.txt) |
| Shared charge graphs | 480 independent exhaustive decision/witness comparisons at degrees 1, 2, 3, 5. Larger networks through 4,096 vertices and 8,192 edges verified both a constant obstruction and an explicit high-degree witness. [Python output](shared-results.txt) |
| Geometry | All 256 local masks, 22 signed-permutation orbits. The reference counterexample passes 160 positive atoms and 4,936 product inequalities. Additional exact directional and frontier checks are recorded. [Table](forcing.tsv) · [Output](geometry-results.txt) |
| Rust suite | 27 sources with rustc 1.100.1. Twenty-four source entries passed, two library targets compiled, and the unmodified Sheet 008 submission reproduced its previously documented assertion counterexample. The new program checked 764,156 charge/boundary pairs and both cyclic charges through 60 gates. [New output](rust-results.txt) · [All run records](../../sheet008/rust-suite/runs/results.json) |
| Peer LP replay | Rebuilt the separate Cargo crate with minilp 0.2.2. The f64 minima were zero on K3,3, the cube and Petersen with 4,848, 16,544 and 42,280 signed rows respectively. This reproduces Sonnet’s three measurements; the all-size proof is in §187. [Fresh executable output](peer-lp-replay.txt) |
| Ledger history | 13 of 217 prior partial/open entries converted. Highest earlier first-parent count 10. Previous maximum share 14.08%. [Reproducible comparison](conversion-results.txt) |
| Dependency graph | Regenerated from the final module, including §§187–190. [Graph](../../DEPENDENCIES.json.gz) |

## Reproduce from the checkout

```sh
cd lean
lake build ProjectC
cd ..
python3 -I tools/check_group_e.py
python3 -I tools/extract_asi.py --check
python3 -I tools/check_asi_matches.py --check
python3 -I tools/check_offered_types.py lean/.lake/PartGOffers.lean
(cd lean && lake env lean .lake/PartGOffers.lean)
python3 -I tools/part_g_forcing.py
python3 -I tools/part_g_geometry.py
python3 -I tools/part_g_quadratic.py
python3 -I tools/part_g_shared_gates.py
python3 -I tools/run_rust_suite.py /tmp/part-g-rust-runs
python3 -I tools/check_sheet008_rust.py /tmp/part-g-rust-runs
python3 -I tools/ledger_conversions.py ebd8d865 HEAD
```

The runtime analyses use the encodings and operations in the [results report](ADVANCES.md). The all-input Lean proofs, finite executions and first-parent ledger statistics each measure a different quantity.

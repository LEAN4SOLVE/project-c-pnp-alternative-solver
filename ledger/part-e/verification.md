# Part E verification

The canonical input was GitLab main at `a268305`. The full pinned Lake build completed successfully through 18,252 jobs. The canonical audit printed **3,784** theorems using only `propext`, `Classical.choice` and `Quot.sound`. Fable’s **3,725** was a different, prefix-only audit. Canonical source, registry and ledger counts are unchanged by this report. The Part E companion compiled against the built canonical module. Its **29** theorem declarations all have individual axiom checks, with zero warnings or errors in that run. The general triangle theorem quantifies over all exponent-two abelian groups. Its concrete spin-moment specialization quantifies over every n and every finite signed dependency.

The regenerated [canonical dependency archive](../DEPENDENCIES.json.gz) matches the SHA-256 of the exact canonical Lean file. Traversal of its [2,086 active registry entries](theorem-roots.tsv.gz) includes 9 independently traced declarations used to check the component traversal. The 200 IDs and statuses in `PENDING_PROOFS.tsv` also match the canonical open and partly proved entries. The earlier prefix receipt remains preserved at Git revision `a268305`.

The four forbidden-pattern coefficients use the sign of the forbidden spin atom. The explicit row-reindexing hypothesis in the canonical block theorem requires a complete and consistently ordered four-clause block for each target. The signed inequality is the checked input on the relaxation. The new theorem obtains its quantitative energy consequence. The weighted graph optimum in the report is a separate written deduction. [Lean companion](ParityChecks.lean) · [Declaration-to-ledger index](proof-index.tsv)

The Rust harness checks all eight Fourier coefficient positions for each parity target. It checks the signed triangle inequality on every pair of states for 3 through 10 variables, totaling 5,592,320 checks, and compares direct clause violations with the pair-moment identity on all 16,376 assignments of the complete NAE families for 3 through 13 variables. A second Rust runner compared exact cover with signed dependency separation on 1,485 inputs, including 1,171 negative and 314 positive cases. Both runners passed with compiler warnings treated as errors. [Triple separator](../../rust/part_e_triples.rs) · [Comparison results](triple-results.txt) [Runner](../../rust/part_e_cuts.rs) · [Exact output](rust-results.txt)

The corpus check matched 514 tag occurrences, 211 Lean offer occurrences and 100 answers. The existing Sheet 003, 004, 006, 007, 008, Group B and Layer 45 checks passed. The existing Sheet 008 witness replay independently checked 30 rebuilt inputs, 14,598 original CNF clauses and 351 parity rows. Coverage indexes the three Rust-embedded templates separately because the global source matcher indexes Lean-fence declarations.

From the repository root, using the pinned Lean toolchain and Rust 1.96.0:

```sh
(cd lean && lake build ProjectC && lake env lean ../ledger/part-e/ParityChecks.lean)
rustc --edition 2021 -D warnings -O rust/part_e_cuts.rs -o /tmp/part-e-cuts
/tmp/part-e-cuts | diff - ledger/part-e/rust-results.txt
rustc --edition 2021 -D warnings -O rust/part_e_triples.rs -o /tmp/part-e-triples
/tmp/part-e-triples | diff - ledger/part-e/triple-results.txt
python3 -I tools/check_asi_matches.py --check
python3 -I tools/check_sheet003.py
python3 -I tools/check_sheet004.py
python3 -I tools/check_sheet006.py
python3 -I tools/check_sheet007.py
python3 -I tools/check_sheet008.py
python3 -I tools/check_group_b.py
python3 -I tools/check_layer45.py
python3 -I tools/replay_sheet008.py
```

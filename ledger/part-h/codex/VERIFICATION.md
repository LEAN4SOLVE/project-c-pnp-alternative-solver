# Verification of Sections 193–197

The incoming GitLab commit was 08525f3f. Before integrating anything, I rebuilt that canonical module with Lean 4.36.0 and the pinned Mathlib. Its whole-file audit counted 4,616 theorems. I then built the integrated canonical file locally, with the registry and ledger checks included. The initial merged proof passed with 4,718 audited theorems. The final build also includes the two completion-rank theorems. The six-bit numerical check uses exact intermediate coefficient vectors, each rechecked by the kernel before use. Sonnet’s original unmodified source is preserved.

**AXIOM AUDIT PASSED: 4726 theorems in this file use only propext/Classical.choice/Quot.sound. No sorryAx or custom axioms.**

The count includes elaborator-generated auxiliary theorems. The active named registry contains 2,472 theorems, with 65 new stable IDs (including the coefficient-replay lemma). The canonical ledger contains 1,126 distinct rows, including 159 partly proved and 46 open. Part E has 12 proved, 21 proved in corrected form, six partial, two open, and one receipt. Original source, corrected statements and new theorem names are recorded separately. Two preexisting Part E claims reached corrected proof status, B-150 and B-182.

| Verification | Result |
|---|---|
| Whole-module source hash | `3f0a8335bd5cf16c20b1ccf51c4e0e321bbfb7f2164bdf35d7bf617e6eaa6b98` |
| Dependency graph | Regenerated from this exact source with 72,568 declarations. All eight new claim rows have resolved theorem references. |
| Original ASI source replay | 590 indexed occurrences, 17 Lean blocks, 246 offered theorem occurrences, 218 distinct names. Replayed the 246 source-type checks, including documented negative type checks, using the final compiled module. |
| Sheet 009 | 51,612 original bytes, 27 tagged occurrences, 20 offered theorem types. The canonical proof of offer 5 includes Fable's documented repair. |
| Peer Rust | Rebuilt the original checker with optimized code and integer overflow checks. Matched all five supplied rows covering 85,000 seeded formulas. |
| New order witness | Kernel computation on four variables, fourteen distinct clauses and one Boolean model. Point-value Rust and coefficient convolution reproduce both opposite signs exactly. |
| Exact interface and determinant | 420 arbitrary signed instances checked against complete point evaluation and unrestricted convolution. 120 additionally checked using fraction-free determinants. Six strict adversarial dimensions and three large scrambled chains reproduced. |
| Model-support experiment | 160 strict formulas reconstructed from their true local supports against full enumeration. |
| Rust inventory | 28 targets. 25 passed, two libraries compiled, and the archived unmodified Sheet 008 assertion reproduced its documented counterexample. Existing Rust-generated Lean receipts compiled against the final module. |
| Corpus regressions | All 19 source, generator, solver, recovery and coverage checks passed. [Exact outputs](corpus-checks.txt) |
| Compiler evidence | [Complete compressed Lake log](lake-build.log.gz). Style warnings remain in the canonical module. |

## Reproduce

```sh
(cd lean && lake build ProjectC)
python3 -I tools/extract_asi.py --check
python3 -I tools/check_asi_matches.py --check
python3 -I tools/check_offered_types.py lean/.lake/HOffers.lean
(cd lean && lake env lean .lake/HOffers.lean)
python3 -I tools/check_sheet009.py
python3 -I tools/part_h_transfer.py
rustc -O -C overflow-checks=yes rust/part_h_clause_order.rs -o /tmp/order-h
/tmp/order-h
rustc -O -C overflow-checks=yes ledger/part-h/pnp9check/src/main.rs -o /tmp/pnp9-h
/tmp/pnp9-h 6 20 20000
python3 -I tools/run_rust_suite.py /tmp/sheet-h-suite
python3 -I tools/check_sheet008_rust.py /tmp/sheet-h-suite
```

The all-size Lean identities, exact finite computations, complexity analysis of the explicit algorithm and subjective forecasts have different scopes. [Results](RESULTS.md) · [Route judgments](PATHS.md)

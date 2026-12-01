# Whole-project verification · Sheet 008 Rust and Lean follow-up

The Part H rerun covers 28 sources. The new four-bit counterexample is checked independently by the kernel and the Rust executable. [Part H evidence](../../part-h/codex/VERIFICATION.md)


The current 27-source Rust run and its theorem crosswalk were regenerated in the [Part G verification](../../part-g/codex/VERIFICATION.md). The original Sheet 008 build and audit below record their historical revision.

The checkout was synchronized with GitLab before editing. The local parent was `1caee6f637550f56b3d7270b22fa534cf486aff1`. Source, executable output, theorem statements and dependency edges were verified before publication. Canonical Lean source SHA-256 `304ffd22191a3a938d4ef0232ce51e25866c7ada54536633966407f2587e7d7b`.

| Check | Observed result |
|---|---|
| Rust 1.96.0, x86-64 Linux, LLVM 22.1.2 | 23 sources. All 20 main functions and all three test targets ran. Two library targets compiled and were exercised by callers. Nineteen mains returned success. The preserved Sheet 008 main reproduced its documented R-06 counterexample. |
| Rust output | Each archived generated file was decompressed and checked against its SHA-256. The corrected Sheet 008 program independently reproduced the six pre-existing witness, input, growth, run and Lean receipt files byte for byte. The new arithmetic and diagram programs also passed with overflow checks enabled, reproducing both tables and the generated Lean source byte for byte. |
| Kernel replay | Four Rust-generated instances, 17 concrete theorems. All four diagrams agree with the input predicate on every assignment. The four exact encoded counts and four malformed-child rejections passed. The fifth kind of check proves NAE-5 unsatisfiable. |
| Lake | Lean 4.36.0 with pinned Mathlib, successful whole-project build (18252 jobs). AXIOM AUDIT PASSED: 3711 theorems in this file use only propext/Classical.choice/Quot.sound. No sorryAx or custom axioms. |
| Ledger | 35 new stable entries this change, 2,035 active theorem entries, 995 unique claim IDs and 117 indexed questions. Every inherited registry row is unchanged. |
| Compatibility | Rechecked all 211 source theorem signatures and the integrated source-proof probes. Recompiled the old 30-case benchmark, four empirical receipts and 20-deletion NAE-5 receipt against the final module. |
| Existing engineering | Fourteen source and regression checks passed, including Sheet 006 syndrome decoding, Sheet 007 cover and fixed-spin solvers, all 15 Layer 45 offers and Sonnet's recovered sources. |
| Proof dependencies | 70703 declarations, 2561773 typed edges. All active theorem roots are indexed. The dependency graph has 68,979 strongly connected components and 165 terminal components. The axiom audit and structural dependency index use different analyses. |
| Original Sheet 008 | SHA-256 `1fcbd37e4218fc082e261692ed0667a8a97593463690baa13d894878182476cd`, 44,389 bytes. The preserved source was unchanged by this follow-up. |

Finite Rust enumerations establish what those programs did on the recorded inputs. The linked Lean statements provide the accompanying all-input proofs where specified. The resolution lower bound for expanders is imported in the mathematical discussion from published literature. Its transfer to the repository checker has a formal proof. No runtime theorem here bounds arbitrary 3-CNF compilation by a polynomial.

[Complete compiler log](lake-build.log.gz) · [Kernel replay axioms](kernel-replay.txt) · [Regression outputs](repository-checks.txt) · [Hashed Rust outputs](runs/results.json) · [Results and proof explanations](../../SHEET008_RUST_RESULTS.md)

# AV/AW audit and sparse-core receipt

UTC-first timestamp: 2026-12-25T17:47:45Z

## [PROVED]

CodexGroupAV.lean compiles directly and is included in the rooted
18,299-job axiom audit. Its verified content is:

* explicit Fin n × Fin 7 lift/collapse definitions;
* gadget satisfaction for the affine lift;
* source-clause semantic lifting and projection;
* source-clause polynomial preservation;
* concrete physical replay structure.

CodexGroupAW.lean also compiles and is audited. Its verified content is:

* ring-homomorphism refutation transfer when gadget images vanish;
* degree inequality transfer under explicit hypotheses;
* pivot-injectivity/cardinality bound;
* ceiling-versus-unbounded dichotomy.

The initial AW XOR theorem was not silently accepted: its Finset-fold encoding
required an unavailable commutativity instance. It was removed from the scored
claims rather than mislabeled. The audited AW file retains only the compiled
carriers.

## [MEASURED]

ust/block_wiedemann_64.rs compiled and self-tested:

`	ext
rows=3 cols=3 nnz=5
word_xors=10 word_touches=26 matvec_passes=2
output=[12297829382473034410, 12297829382473034410, 18446744073709551615]
`

The Rust artifact is a sparse 64-lane matrix-vector and certificate core. It is
not yet a complete Wiedemann solver: Krylov/minimal-polynomial recovery and
end-to-end completeness remain open.

## Status correction

The AV/AW handoff's prose says “global” more strongly than the compiled AV
statement warrants. The current theorem proves the explicit terminal-0 source
clause map and gadget extension; an arbitrary occurrence compiler and global
strict-DEG4 reduction theorem still need a separate construction.

## Score

Prior: 8,144/105 = 77.5619%.
Current conservative score: 8,216/105 = 78.2476% (+0.6857 points).
Changes: Formal 95→97, Reduction 93→95, Runtime 83→85, Exponent gap
58→60, NVD 89→91. Hardness/SHC and terminal axes do not move.

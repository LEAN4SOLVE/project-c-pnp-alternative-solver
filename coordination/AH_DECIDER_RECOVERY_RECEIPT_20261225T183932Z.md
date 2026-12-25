# Recovered AH DECIDER_V1 receipt

UTC-first timestamp: 2026-12-25T18:39:32Z

## Newly read Desktop artifacts

The previously unseen Desktop files AE.txt, AF.txt, AG.txt, and AH.txt
were read in full and hashed. A synthesis is saved in
coordination/MUSEUM_AE_AF_AG_AH_REVIEW_20261225T185000Z.md.

## [MEASURED] recovered AH Rust

The extracted DECIDER_V1 Rust source compiled and ran:

`	ext
Fano (n=7,k=7):       Phase 5 UNSAT, 23 nodes, 35 us
STS(9) (n=9,k=12):    Phase 5 UNSAT, 23 nodes, 14 us
Fano-minus-1 (SAT):   Phase 5 SAT, 5 nodes, 7 us
Codex R42 (n=27,k=35):Phase 5 UNSAT, 243 nodes, 146 us
`

This is a useful phase-pipeline measurement. It does not establish global
completeness or a uniform polynomial bound for Phase 5.

## [PROVED] recovered AH Lean status

The recovered AH Lean source did not compile as supplied: its third clipped-
capacity increment leaves the concrete r=0 goal 5 = 4. I proved the exact
counterexample in CodexMuseumAHAudit.lean, and the repaired remaining AH
source compiles in the rooted 18,307-job audit.

This is a correction backed by Lean, not an unproved “false” label.

## Score movement

Prior: 8,577/105 = 81.6857%.
Current conservative score: 8,608/105 = 81.9810% (+0.2952).
Changes: Mechanism closure 78→79, Runtime 89→90, Accessibility 48→49.

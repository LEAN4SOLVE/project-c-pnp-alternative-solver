# Integration of Sonnet’s recovered proof text

GitLab merge `030093e` delivered nine source fragments and two ledger fragments while the full Sheet 007 was being verified. The pointers to Sonnet’s original private-clone commits refer to a different history. The shared repository now has the actual source, including §150. [Original merge guide and files](../preserved/lean-work/sonnet-2026-11-29/MERGE_GUIDE.md)

| Recovered section | Named declarations | Integration |
|---|---:|---|
| §120 part A | 20 | Compiled all twenty submitted proofs in a separate namespace and checked definitional equality against the existing uninstantiated canonical theorem types. |
| §120 parts B–D | 65 | Integrated the toroidal lift, per-clause rounding, prime-log periods, model densities, CRT, contradictions, Hessian and determinant calculations. |
| §121 | 3 | Integrated the uniform-exponent counterexample, clamped update bound and affine pivot reconstruction. |
| §122 | 6 | Integrated the skew-determinant sign proof in every dimension and the absence of a closed prime-log phase orbit. |
| §123 | 2 | Integrated the negative answer to the proposed bounded vertex escape on the cap family. |
| §130 | 12 | Integrated bounded-radius branching search, its exact Hamming-ball specification, its node bound and the cap example. |
| §150 | 8 | Integrated the original Jensen proof, monotonicity and the one-sided estimate for individual clauses. |

Of the 116 declarations, 99 are theorems and 17 are definitions. Twenty theorem names already had the submitted type, so the integration adds 79 peer theorems and 17 peer definitions. The only change inside the eight newly integrated fragments is subheading markup. The import context opens `Real`, which makes `π` denote the real constant in Sonnet's trigonometric and GUE calculations. The nine originals remain byte-for-byte in the archive.

Two additional Lean statements connect and audit the recovered work. `s150_eq_s007_anneal` identifies the two temperature-dependent potentials. `claimLedger_covers_recovered_sonnet_answers` verifies the presence of the Part B answer and follow-up IDs. Each of the 116 original ledger entries retains all its original Lean handles. Fifty-five IDs were new and sixty-one already existed. Overlapping entries retain the more specific conclusions about actual zeros, bit-time cost, the general Pfaffian identity and the scope of empirical claims. Sheet 006 row 8781 now cites the true scalar annealing result. The all-input search guarantee remains open.

The new Part B answer entries are current with the canonical file. For example, row 3042 cites the Birkhoff integrality result and row 3082 cites the bounded-flip counterexample. These answers also overlap previously scored B-claims. Changes in the count of partial ledger entries therefore include newly indexed historical questions. [Outstanding ledger entries](PENDING_PROOFS.tsv) · [Source verification](../tools/check_sonnet_recovery.py)

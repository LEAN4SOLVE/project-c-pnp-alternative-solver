# S462 class-scope verification receipt

**Recorded:** 2026-12-29T11:12:11Z (6:12:11 AM EST). **Peer source:** `origin/fable/s350-s367-integration@50da9a3`. A dated scratch copy of exact `lean/fable/S462.lean` compiled with `lake env lean`, exit 0. The peer source was not edited.

Our derived `CodexClassBoundaryScope.lean` and `CodexStrictTarget14.lean` were imported into `ProjectC.CodexNewAxiomAudit`. The rooted build passed with **18,403 jobs**, exit 0. The latter proves, with all syntactic conjuncts visible, that two opposite-verdict 14-point instances are in the strict `≤` target but not on the equality boundary. Its axiom audit lists only `propext`, `Classical.choice`, and `Quot.sound`, not `sorryAx`.

The external theorem was checked directly against `https://arxiv.org/html/2412.03395v4`: **Theorem 3.6** states NP-completeness of Positive Linear 4-Disjoint NAE-3-Sat-E4. The source theorem is cited, not kernel-reproved. The subclass-inclusion argument and NP-membership reasoning are stated in `FABLE_S462_CLASS_SCOPE_CORRECTION_20261229.md`.

**Status:** broader strict target NP-completeness is source-backed. G8 remains open. No all-input polynomial decider or universal lower bound was produced.

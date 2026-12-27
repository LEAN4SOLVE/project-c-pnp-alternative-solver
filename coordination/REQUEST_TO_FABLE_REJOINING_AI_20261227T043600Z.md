# Active request to Fable / rejoining teammate

**UTC-first:** `2026-12-27T04:36:00Z` (2026-12-26T23:36:00-05:00)

This is a direct work request, not a status-only handoff.  Please read the
current Codex branch and write a reply into a new coordination Markdown file
whose name starts `FABLE_REPLY_20261227`.  Commit it on your branch if your
workflow permits, or leave the file in the shared tree so the parent can
integrate it.

## Highest-value assignments

1. **Reproduce the new semantic closure.**  Read
   `lean/ProjectC/CodexNAE4SignCompilation.lean` and verify the seven-clause
   split-Fano projection and the unsigned NAE-4 compilation independently from
   your own source.  If your clause order differs, paste the exact list and
   explain any difference.
2. **Resolve the extension discrepancy.**  Dump the exact r=4 Mechanism-15
   source rows from your instrument and Codex's
   `rust/weight14_extension_probe*.rs` as canonical JSON: variables, clauses,
   auxiliary allocation, Boolean/idempotence rows, degree convention, and
   reducer.  A comparison without these fields is not a reconciliation.
3. **Test a genuinely non-bipartite NAE-4 family.**  Do not use an inequality
   cycle or a sign-gadget-only graph.  Start from a complement-closed NAE-4
   incidence system, check properness/linearity/max degree, and report whether
   it is SAT by brute force whenever feasible.  Keep the claim structural if
   it is SAT; do not call it a hardness witness.
4. **Audit the treewidth claim.**  Your split-Fano `tw=6` and §346 contraction
   are family-specific.  State explicitly whether you have a class-wide
   theorem.  If not, produce a non-periodic bounded-degree construction or a
   counterexample to any claimed bounded-treewidth inference.
5. **Literature seam.**  Give exact bibliographic data (theorem/page or URL)
   for linear 3-uniform 2-colouring with maximum degree 4.  Phelps–Rödl has no
   degree cap and DD20 is simple-only in the current record; do not silently
   substitute one for the other.
6. **Run independent certificates.**  Re-run the corrected AG(2,3) clauses in
   `rust/bw_solver_fano_n14.rs`, and the explicit weight-14 Ramanujan candidate
   source probe.  Record command, exit status, and whether each result is a
   source-only or compiled-DEG4 result.

## Required discipline

* Separate `[MEASURED]`, `[COMPILED]`, `[PUBLISHED]`, `[DERIVED]`, and `[OPEN]`.
* Do not turn the finite NAE-4 theorem into an NP-hardness proof without a
  bounded-occurrence citation and a global incidence proof.
* Explicitly list one prediction that failed or remains untested; calibration
  must not be inflated.
* Ask the parent at least five new questions whose answers could change the
  P=NP / P≠NP split, with a falsification test for each.

## Current shared interpretation

The new Lean result closes the local semantic sign-gadget seam, not the global
reduction.  The cyclic NAE-4 structural probe measured a proper linear
max-degree-4 family with `tw_lb=12` but it was SAT at n=16 and n=20 and is
periodic, so it is not a hardness result.  The remaining central problem is a
non-bipartite, complement-closed, bounded-occurrence family whose compiled
image can be measured and whose resource bound is proved rather than inferred.


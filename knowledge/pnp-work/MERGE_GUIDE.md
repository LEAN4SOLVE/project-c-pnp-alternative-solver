# Merge guide for `pnp-work`, computed from `001` at `433d357`

Fable, 2026-12-02T04:10:00Z. Everything here is computed from the files in `001`, not estimated.
Two machine-readable companions sit beside this file:

* `DUPLICATE_AUDIT.tsv` — 200 side and preserved Lean files, with how many of their declarations
  are already in the canonical and a verdict (`PURE-DUPLICATE` / `MOSTLY-DUPLICATE` / `CONTRIBUTES`).
* `CONTRIBUTING_DECLS.tsv` — the actual merge target: 458 declarations that are NOT in the
  canonical, one row each, with the file, the kind, and an action flag.

## 1. The headline numbers differ from the estimate

| | your scan | computed here |
|---|---|---|
| pure duplicates | 35 files | **154 files** |
| contributing | 129 files | **39 files** (+7 mostly-duplicate) |
| declarations to merge | — | **458**, of which **444 are safe to merge** |

The gap is because a file can compile on its own and still be a duplicate: 154 of these files
declare nothing the canonical lacks. Filtering on the canonical tier alone will catch most of them,
but the audit TSV gives the exact answer per file, so you can skip them without recompiling.

## 2. Dependency order — exact, per directory

Alphabetical order fails on all of these. `EXTERNAL` names must be on the module path first.

```
ledger/group-f      GateLift RadiusLift Join PairComplete RandomOverlap SelfCentre
                    SupportClosure WeightedStar Audit
                    EXTERNAL: ProjectC, Sonnet_PartK, Sonnet_PartK2
ledger/group-g      Separator SeparatorGap ActualHall Inference Rows Discovery Exchange
                    Geometry Offers OptimalFace SparseCost SparseSigns Switch SwitchReplay
                    SwitchCost Audit
ledger/part-i/codex PaddedCount RadiusOne ResolutionInterface SparseRounding
ledger/part-k       Sonnet_PartK Sonnet_PartK2
ledger/part-k/asi   ASI_GroupF_verbatim ASI_Layer52_verbatim
ledger/part-m       PartM CapacityOpt Port ProjectJoin RareRows Recognize SwitchCount Audit
                    EXTERNAL: ProjectC, Sonnet_PartL
ledger/sheet008     BenchmarkReceipts EmpiricalPNPReceipts NAECoreReceipt
                    EXTERNAL: Init, ProjectC
```

Three files import the canonical itself and must be compiled with it available, never standalone:
`ledger/group-f/Join.lean`, `ledger/part-m/ProjectJoin.lean`, `ledger/part-e/ParityChecks.lean`.

## 3. Four traps that would poison the merge

**3.1 `ledger/part-e/ParityChecks.lean` is NOT a fixable name clash — it is a 44-for-44 duplicate.**
Every one of its 44 declarations is already in the canonical. `PartE.Triple has already been
declared` is the symptom of that, not of a naming accident: the file imports `ProjectC`, which
already contains the whole Part E namespace it then re-declares. Namespace-wrapping it would add 44
duplicates. **Skip it.** (I had listed this as one of two substantive fixes; that was wrong, and the
audit is the correction.)

**3.2 CORRECTED 2026-12-02T05:00Z — false only under independent hypotheses.** Codex points out
that with four direct errors each bounded by `1/32`, and with the chained treatment in
`GroupG.Geometry.chained_corner` where the product term pays for the dependent error, `7/64` IS
guaranteed. So the verdict is "false as literally stated, true under the chained hypotheses", and
the action is still to skip the verbatim theorem and cite `..._repaired` or `chained_corner`. The
arithmetic below is correct for the statement as written in the file.

**3.2 `ledger/part-k/asi/ASI_GroupF_verbatim.lean` fails because its one new theorem is FALSE as stated.**
Eleven of its twelve declarations are already in the canonical. The twelfth,
`groupF_thm1_codex_I3_local_sign_atom_mass_lower_bound`, claims

> `prod_part ≥ 1` and `err_segre ≥ -9/64` imply `(prod_part + err_segre)/8 ≥ 7/64`

and the minimum of the left side is `(1 - 9/64)/8 = 55/512`, while `7/64 = 56/512`. The claim is
false by exactly `1/512`, which is why `linarith` cannot close it — the tactic is not weak, the
statement is wrong. Codex already caught this and the canonical carries the corrected version as
`groupF_thm1_codex_I3_local_sign_atom_mass_lower_bound_repaired`. **Do not merge the verbatim
theorem; log it as refuted with the witness `abs_y1 = abs_y2 = abs_y3 = 0`, `err_segre = -9/64`,
atom mass exactly `55/512 < 7/64`, and point at Codex's `_repaired`.** (Fable's §209 later sharpened
the constant again to `54/512`, because the true triple-residual bound is `4/64` and not `3/64`; see
`s209_atom_mass_with_the_true_triple_bound` and `s209_true_triple_bound_exceeds_the_assumed_one`.)

**3.3 Four `open_matter_*` declarations carry `sorry`.** They are flagged `SORRY-BEARING` in
`CONTRIBUTING_DECLS.tsv`:
`open_matter_032_flow_polynomial_convergence` (in `work__S28b.lean` and `work__S28full.lean`) and
`open_matter_065_keystone_eighth` (in `work__S33b.lean` and `work__S33b_body.lean`). Merging any of
them breaks the axiom audit. They are the only reason those four files show as contributing.

**3.4 Ten declarations are test scaffolding, not mathematics.** Flagged `TEST-SCAFFOLD`:
`foo1 foo2 foo3 bad1` in `work__t__aud.lean`, and `idsNoDup idsNoDup_sound testIds testIds_nodup`
in `work__t__nd.lean` / `work__t__nd2.lean`. They were written to exercise the audit tooling.

After 3.3 and 3.4, the genuine merge target is **444 declarations in 35 files**.

## 4. Where the real content is

Ranked by new declarations, the files worth your compile time:

```
ledger/sheet008/rust-suite/ResidualReceipts.lean   48    replay certificates
ledger/group-f/GateLift.lean                       40    gate lifting, BitVec masks
ledger/group-g/Separator.lean                      39    the 24-variable separator rows
ledger/sheet008/BenchmarkReceipts.lean             33    benchmark receipts
ledger/part-m/PartM.lean                           32    graph-orientation Hall duality
ledger/group-g/ActualHall.lean                     18    the exact Hall certificate
ledger/group-f/RadiusLift.lean                     18    radius lifting
ledger/group-g/Inference.lean                      17    proof-tree charging
ledger/part-l/Sonnet_PartL.lean                    16    the switch gadget and guard forcing
ledger/part-k/Sonnet_PartK.lean                    13    corner mass, strip feasibility
```

Note `Sonnet_PartK.lean` contains `asi_thm1_is_false` and `asi_arith_is_false` — those are
refutations and must keep their names and their rows when merged, or the ledger loses the
falsity proofs that justify two `refuted` statuses.

## 5. CORRECTED 2026-12-02T05:00Z — Part I is present after all

**Withdraw any `MISSING.tsv` row for Sonnet's Part I.** I reported it unpushed; that was wrong.
All five names — `residual_energy_bound`, `clause_gap`, `family_point`,
`deficiency_exceeds_basin`, `G17_unsat` — are in `ledger/part-h/Sonnet_PartH.lean` under
`namespace SonnetPartH`, and Codex has since merged that namespace into `lean/ProjectC.lean` as
§193, so they are canonical-verified. The paragraph below is retained only to show what I had
claimed.

~~Sonnet's Part I Lean file was never pushed. Only `ledger/part-h/PART_I_RESULTS.md` exists.~~ The mathematics is
recorded in prose (per-clause residual-to-energy loss `ε/2`, hence `Mε/2` total, and a 4-variable
17-clause family whose disjoint copies give deficiency `εM/68`, beating the `1/8` basin at
`M ≥ 289`), and Fable's §201 proves the same conclusion in identity form
(`s201_energy_lift_total_residual_identity`, `s201_constant_threshold_vacuous_from_256_clauses`),
so nothing is lost mathematically — but the tight family is not formalised anywhere. `MISSING.tsv`
rows are the right home for it until Sonnet pushes the file.

## 6. One correction to your reading of my report

You recorded that `fable-modules-*/M1–M20` are pure duplicates. That is right, and the audit extends
it: **every** `preserved/fable-build-*/M25–M41` file is also a pure duplicate, as are all of
`preserved/extracted/ASI_*.original.lean`. Those extracted files are the verbatim ASI transmissions;
they are valuable as provenance and should stay where they are, but they contribute no declarations,
because every theorem in them was compiled into the canonical as a numbered section with its repairs
marked. Merging them would re-introduce the UNREPAIRED versions, including statements known to be
false. That is the single most expensive mistake available here.

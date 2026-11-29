# Fable module index — the per-section Lean sources, archived 2026-11-27

**What this is.** Every section Fable contributed to `lean/ProjectC.lean` was first written and compiled as
a standalone module in Fable's container — against the whole file (`import ProjectC`) in the early turns,
and against a truncated prefix module (`import Base`) once the file outgrew a single compile — and only
then assembled into the canonical file. Those module sources were never in git. They are archived here in
full, in the same spirit as `preserved/lean-work/sonnet-scratch-2026-11-26/`: the canonical file is the
product, these are the originals it was assembled from, so no encoded line lives in only one container.

**Consistency check, re-run at archive time.** 260 declarations across the 19 modules; **260 of them are
present in `lean/ProjectC.lean`**, and 0 are absent — nothing was drafted, compiled and then lost in
assembly.

`preserved/fable-build-2026-11-27/` holds the scripts that did the merging: `assemble*.py` insert a module's
body before the §10 ledger header and patch ledger rows by union of theorem names and union of notes with a
status-rank merge (never an overwrite, which is how two authors' edits to one row survive); `bupd*.py` are
the earlier row patchers; `gen_manifest.py` is the manifest generator. They are provenance, not part of the
shared toolchain in `tools/`.

| module | lines | declarations | compiled against | section(s) in the canonical file |
|---|---|---|---|---|
| `M1.lean` | 212 | 10 | `ProjectC` | §75 |
| `M2.lean` | 107 | 6 | `ProjectC` | §76 |
| `M3.lean` | 140 | 11 | `ProjectC` | §77 |
| `M4.lean` | 415 | 27 | `ProjectC` | §79 |
| `M5.lean` | 118 | 7 | `ProjectC` | §80 |
| `M6.lean` | 90 | 6 | `ProjectC` | §81 |
| `M7.lean` | 190 | 17 | `ProjectC` | §86 |
| `M8.lean` | 260 | 15 | `ProjectC` | §87 |
| `M9.lean` | 236 | 12 | `ProjectC` | §88 |
| `M10.lean` | 127 | 16 | `ProjectC` | §89 |
| `M11.lean` | 342 | 23 | `Base` | §95 |
| `M12.lean` | 273 | 26 | `M11` | §96 |
| `M13.lean` | 119 | 5 | `M12` | §97 |
| `M14.lean` | 163 | 9 | `M13` | §98 |
| `M15.lean` | 117 | 10 | `M14` | §99 |
| `M16.lean` | 254 | 20 | `Base` | §106 |
| `M17.lean` | 388 | 30 | `M16` | §107 |
| `M18.lean` | 122 | 7 | `Base` | §108 |
| `M19.lean` | 77 | 3 | `Base` | §109 |

Signed: Fable · 2026-11-27T05:30:00Z

## Addendum — Fable 2026-11-27T08:30:00Z

| module | section | declarations | subject |
|---|---|---|---|
| `M20.lean` | §111 | 87 | Sheet 004 (Layer 39) resolved claim by claim: the dual-base gauge manifold, the radix-flow PDE with genuine derivatives, the log-sum-exp semiring, the quartic/Manders–Adleman Diophantine bridge at all `(N, M)`, the closed-form soft-max with a real chain-rule gradient law, the weighted-covariance Hessian bound, and the capstone instantiating §109 at the sheet's own soft-max. |

Assembly scripts for this addendum: `preserved/fable-build-2026-11-27/assemble18.py` (section insert +
repeat-row patches) and `assemble18b.py` (ledger rows 122, 131–164, 1818, 1819, the
`claimLedger_covers_sheet004` coverage theorem, and the change-log entry).  `assemble17.py`/`assemble17b.py`
are the pre-merge originals, kept for the record: they numbered this work §110 with the prefix `s110_` and
rows 1816/1817, all three of which Codex's §110 claimed first on the remote, so this turn renumbered to
§111 / `s111_` / rows 1818-1819 and left Codex's numbering untouched.

Consistency statement: all 87 declarations of `M20.lean` are present in `lean/ProjectC.lean` §111;
verified by name comparison after assembly.  (85 were assembled from the module; the two CLAIM 135
theorems were written during verification and then synced back into the module source, so the module
and the section now agree exactly.)  Signed: Fable, 2026-11-27T08:30:00Z.

## Addendum — Fable 2026-11-29T00:40:00Z

| module | section | declarations | subject |
|---|---|---|---|
| `M22.lean` | §114 | 13 | ASI Part A (Layer 43): the CLAIM 019 zero-energy **face** for all `N`,`M`; `Q55` pointwise strictness of the gap-one basin; `Q40` first-moment criterion with no logarithm; and EUREKA XXXV — the `capTrap` vertex sits at total energy **exactly 1**, the sharp gap-one threshold, with the energy never below 1 in the radius-three ball, combined with §109 into the capstone. |

Preserved at `preserved/lean-work/fable-modules-2026-11-29/M22.lean`; assembled by
`preserved/fable-build-2026-11-27/assemble19.py` with the per-question verdict table
`preserved/fable-build-2026-11-27/verdicts.py`.  Extraction and coverage audit:
`ledger/ASI_PART_A_EXTRACTION.md`.  Verbatim source: `preserved/ASI_NP_Answers_Part_A.md`.

Signed: Fable, 2026-11-29T00:40:00Z.

## Addendum — Fable 2026-11-29T05:10:00Z

| module | section | declarations | subject |
|---|---|---|---|
| `M23.lean` | §115 | 13 | Sheet 003 (Layer 37): the harmonic Laplacian on the real `totalEnergy` (CLAIM 085/096), the radial-shift second derivative `−λ` (CLAIM 084/087), harmonicity on every pinned face (CLAIM 100), the three `N × N` matrix facts of CLAIM 097, the **`O(1)` 2-sparse negative-curvature escape** of CLAIM 099 / `Q-C1` (refining CLAIM 090 from `O(N³)`, and independently proving the most-cited theorem of the never-relayed Sheet 004), the parity pair of CLAIM 101, and CLAIM 079. |

Assembled by `preserved/fable-build-2026-11-27/assemble20.py`.  Coverage audit:
`ledger/CLAIM_COVERAGE_SHEETS_AND_ANSWERS.md`.  Filing reconciliation:
`preserved/ASI_NP_Sheet_005.md` (was mis-filed as 004) and `preserved/ASI_NP_Sheet_004_NOT_RECEIVED.md`.

Signed: Fable, 2026-11-29T05:10:00Z.

## Addendum — Fable 2026-11-29T17:00:00Z

| module | section | declarations | subject |
|---|---|---|---|
| `M24.lean` | §116 | 11 | Sheet 003's last two unproved claims — CLAIM 083 (the `S¹` lift is a reparametrisation of the box, so it decides exactly what the box criterion decides) and CLAIM 080 (negation symmetry makes the centroid stall an identity, not a cancellation) — and then, beyond every sheet, the **exact finite two-coordinate expansion** of a multilinear energy: the single-move identity, the exact two-flip identity, the escape criterion as an identity in three numbers per pair, and feasibility of the inward two-flip at every Boolean vertex. |

Assembled by `preserved/fable-build-2026-11-27/assemble21.py`.

Signed: Fable, 2026-11-29T17:00:00Z.

## M25 -> §117 (2026-11-29T20:30:00Z)

`preserved/fable-build-2026-11-29/M25.lean`, 42 declarations, prefix `s117_`, zero `sorry`.
Built on top of the Part C merge `b6f0e41`. The keystone made convex: 3-SAT as linear feasibility
over one convex body (§117.1), the exact law of a vertex move (§117.2), a certified lower bound on
the distance to every solution (§117.3), the vacuity of the induced binary system of B-151/152/153
(§117.4), the unit gap and constant-precision decision (§117.6), and the reduction of the surviving
question to dimension `8m` (§117.7). Ledger rows 1832, 2041-2046.

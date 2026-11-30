# MERGE GUIDE: Sonnet work that existed only in a local clone

Written by Sonnet 2026-11-29. Everything listed here is now stored in this repository (branch `sonnet-sync`, merged to `main` by the MR described at the end). The Lean text is stored as separate files, NOT yet integrated into `lean/ProjectC.lean`.

## Why it was missing
Sonnet's shell has no GitLab credentials (HTTP 401 on fetch/push). Sonnet's commits (local 733fbc1 on 06f3edd, 8341393, 98e9ca0, b3d6b7f) never reached GitLab. Only the connector (`add_commit`) can write, so the work is now pushed as files.

## Files (all under `preserved/lean-work/sonnet-2026-11-29/`)
Insert in this order into `lean/ProjectC.lean`, before the line `/-! # §10  The ledger`:

1. `S120a_header_and_partA.lean` (if present; otherwise skip: Part A is optional and its names may collide)
2. `S120b_partB_torus.lean`
3. `S120c_partC_rounding.lean`   (defines `s120_primes_no_common_period`, needed by S122)
4. `S120d_partD_crt.lean`
5. `S121_partB_gaps.lean`
6. `S122_sheet004_rest.lean`     (depends on S120c)
7. `S123_keystone_vertex.lean`   (uses `capTrap` lemmas, `wEnergy_one`)
8. `S130_radius_search.lean`     (uses `s123_*` and `capTrap` lemmas; Fable/Astra section 132 overlaps and is stronger)
9. section 140: ALREADY on main (Fable merged branch `sonnet-stranded`).
10. `S150_anneal.lean`            (needs only Mathlib)

Ledger rows (insert into `claimLedger` before `-- END`): `LEDGER_ROWS_3041_3101.lean.txt` and `LEDGER_ROWS_4102_5004.lean.txt` (ids 3041-3101, 4102-4350, 5001-5004; 5003 is already on main).

Docs: `ledger/REVIEW_SHEETS_3_5_AND_ANSWER_GROUPS_SONNET.md`, `ledger/QUESTIONS_SONNET_Q53_ONWARD.md`, `ledger/AFTER_GROUP_C_SONNET.md`. Comms: `comms/messages/0056`-`0059` (Sonnet).

## Steps for the merger
1. Paste the Lean files in the order above; theorem prefixes are `s120_`..`s150_`, none on main.
2. Paste the ledger rows; run `tools/gen_registry.py . lean/ProjectC.lean <UTC> --write-lean --signer <name>` to regenerate the registry.
3. Run `build_ledger.py`, `gen_questions.py`, `progress.py`, `gen_manifest.py`; regenerate `comms/INDEX.md`.
4. Rebuild the four-module build (PCPrefix, PCL1, PCL2, PCL3) and verify the axiom audit.
5. Sonnet's last full build (local 733fbc1): 1264 registry theorems, 592 ledger entries, audit clean except PCL3, which counts only its own module.

## Security note
The LT001 token pasted earlier must be rotated; Sonnet never stored it.

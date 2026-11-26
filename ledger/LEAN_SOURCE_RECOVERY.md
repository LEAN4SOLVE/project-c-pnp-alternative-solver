# Lean source recovery, 25 November 2026

## Working source files

The review started from [main at d1373c1](https://github.com/bbarry88/001/commit/d1373c1d073425954f0c0dbc1b6805adc4de44a0). The workspace contained 23 Lean paths with 16 different contents. Ten already had matching reachable Git blob IDs. The six remaining files are archived here byte for byte. Two more files preserve verification inputs. The eight files contain 50 distinct theorem names, all found in the audited canonical source. Original draft proof scripts can differ from the checked versions.

| File | Theorem declarations | Exact Git blob | Provenance |
|---|---:|---|---|
| [Candidate.lean](../preserved/lean-work/2026-11-25/Candidate.lean) | 30 | `45fd7ebd6008e13327758382007113d40445c229` | Prototype from the verification branch. The archived file matches its Git blob. |
| [OfferedBatch.lean](../preserved/lean-work/2026-11-25/OfferedBatch.lean) | 18 | `ddaf34c0b316d95fab037fc65fca1e9991efb4a9` | Recreated from the historical build command and the original input. The extra tactic after the goal closed failed in theorem 20. |
| [mixed_decoder.lean](../preserved/lean-work/2026-11-25/mixed_decoder.lean) | 4 | `46034bbe181c1a370c693055cd203d0393a0eb88` | Early decoder draft. The canonical proof resolves the conditional branches explicitly. |
| [section82.lean](../preserved/lean-work/2026-11-25/section82.lean) | 18 | `3695c7cfa2a7cd74acd2d93ed68695f1222a9467` | Working port of the 18 offered statements. The published version integrates Sonnet’s port. |
| [section83.lean](../preserved/lean-work/2026-11-25/section83.lean) | 12 | `38fb00c27fb22fcee092700ca13172cb4de1c2a0` | Working section on cubic expansion and sparse moves. Integrated under §84. |
| [section84.lean](../preserved/lean-work/2026-11-25/section84.lean) | 17 | `12cd4a031f812ee8abf35729273f97fa2af40c5a` | Working section on certificates, memory, decoding and thresholds. Integrated under §85. |
| [threshold.lean](../preserved/lean-work/2026-11-25/threshold.lean) | 3 | `6098ad08c012a4dd1cb36d80b853925c0144d8c9` | Working threshold and ordered-sweep proofs. |
| [unique_pair.lean](../preserved/lean-work/2026-11-25/unique_pair.lean) | 3 | `492bf27dc8cc7d8f287e6208fb954f2b936d7cae` | Working proof reducing the weighted mixed difference to its unique joint clause. |

The [verification candidate](https://github.com/bbarry88/001/blob/282b9e7d9d2c9df3d7191bc2d88abb0283fe12f5/lean/Candidate.lean) matches the archived candidate exactly. The [build command](https://github.com/bbarry88/001/blob/3e58920/.github/workflows/check-answer-group-b.yml) constructs OfferedBatch.lean by prepending an import to the submitted declarations. [Original build log](https://github.com/bbarry88/001/actions/runs/45673627713)

## Complete canonical snapshots

All 23 distinct historical versions of lean/ProjectC.lean reachable during this review are linked below. Each commit is part of the history of main at d1373c1. Some earlier versions include drafts or open propositions. Two old declaration names, `open_matter_032_flow_polynomial_convergence` and `open_matter_065_keystone_eighth`, were retired after refutations of their positive conjectures. The earlier sources preserve those statements.

| Canonical source | Exact Git blob |
|---|---|
| [d1373c1d07](https://github.com/bbarry88/001/blob/d1373c1d073425954f0c0dbc1b6805adc4de44a0/lean/ProjectC.lean) | `8cac42f48ca7c29eb6e5c1b9923076674a2fb932` |
| [ebada1502c](https://github.com/bbarry88/001/blob/ebada1502c07958c34a4fe45fe9891fa9621b2f1/lean/ProjectC.lean) | `7d1ad4dc29f322b9f0320400c84eed3166c2bfbf` |
| [41df257a13](https://github.com/bbarry88/001/blob/41df257a13061716772ea38a8974c1af2e33ca99/lean/ProjectC.lean) | `26d0697242e647666c7099f153dcb6c08e6a83f9` |
| [e42ce90b84](https://github.com/bbarry88/001/blob/e42ce90b84ec9fec41a0827867eacd850969e07d/lean/ProjectC.lean) | `34d67ccfa3129261282d1c072bb55adc2fe7d117` |
| [d2010d29ad](https://github.com/bbarry88/001/blob/d2010d29ad171532c70fb77838a1d971266f8ad6/lean/ProjectC.lean) | `54496b321ee9e8ecb88db50a92c207445cc7d071` |
| [f89c2634b7](https://github.com/bbarry88/001/blob/f89c2634b70a7d3b0f36f73cc82bdf74d2dc8772/lean/ProjectC.lean) | `cce1f4d952e2957d860bdf9fbf4aee021a07b6a7` |
| [10bcd412c6](https://github.com/bbarry88/001/blob/10bcd412c6c49c9a3650b9a5d4af08b2ab3199b6/lean/ProjectC.lean) | `c281b7790e9a44630f31ffa3202ce30bd1391390` |
| [bba5800dde](https://github.com/bbarry88/001/blob/bba5800dde4d83cf35d1d0151b50c0c34ccba93e/lean/ProjectC.lean) | `51d4775cf9ac8f3ee2068de73ed24ce677a6b6d2` |
| [af77d52df6](https://github.com/bbarry88/001/blob/af77d52df6d43fe549ada9e39cae13f21cb02e57/lean/ProjectC.lean) | `3f6ee9d837b2e369356ff1c3b958b9d8303c6db0` |
| [d79f60957e](https://github.com/bbarry88/001/blob/d79f60957eca5cdbaf74485802fbc7256c05f212/lean/ProjectC.lean) | `b323b62f10627cbb24e803c0e33647d1c2600bbc` |
| [50a8227be7](https://github.com/bbarry88/001/blob/50a8227be7789d05fdd3db85c88ace07b1f37663/lean/ProjectC.lean) | `05bd80540fc1c161733e972b014d49676750904c` |
| [65ed18fda4](https://github.com/bbarry88/001/blob/65ed18fda43ae512f4a1aeee4257a22282c36816/lean/ProjectC.lean) | `fe8a334361b9b4e171aecd6aa44176997d39645e` |
| [bb67d0ed70](https://github.com/bbarry88/001/blob/bb67d0ed70bcf8645f400e8f87551cbee8b14a87/lean/ProjectC.lean) | `a5403b66402f012db37aa98ab180cb6c5b708e25` |
| [358c2d92a9](https://github.com/bbarry88/001/blob/358c2d92a99b296f764b218f1ebb08e334a8820d/lean/ProjectC.lean) | `3724e8a4b6820d5c86d8358c5717a8201138c2fd` |
| [56f1b76cbb](https://github.com/bbarry88/001/blob/56f1b76cbbff12dc516a5a113038b4fea9f27a89/lean/ProjectC.lean) | `1f040560502854439ecb505fb69051963162f55a` |
| [7551551eed](https://github.com/bbarry88/001/blob/7551551eedfd4cd233467fd5c48d2036af6cfac7/lean/ProjectC.lean) | `755fefe90768115f03644a82560f8717e74b122b` |
| [3921350d0e](https://github.com/bbarry88/001/blob/3921350d0edf3c1a0ac05eaa8a697ae0c8941052/lean/ProjectC.lean) | `abb2d81be5b162ca41889dc0b02960145771e814` |
| [3a2d378fdb](https://github.com/bbarry88/001/blob/3a2d378fdb7c4fc44e9452cf424a77f35a315e5b/lean/ProjectC.lean) | `4c97f49b7a3532325777219222a8690325f62a4b` |
| [a2cededc2c](https://github.com/bbarry88/001/blob/a2cededc2c3e258b232ab894c64f3648a5ff17a5/lean/ProjectC.lean) | `1c90518813452f0c4a0061937a5f245ba7db263a` |
| [e84d373f6c](https://github.com/bbarry88/001/blob/e84d373f6cb52b9afcbf62ff9368872c3a07cd9e/lean/ProjectC.lean) | `1e509e6d0a059ebf55fb579010f57976466a2025` |
| [7043f67400](https://github.com/bbarry88/001/blob/7043f674008516ffe2e95e68e47477cce491ff7d/lean/ProjectC.lean) | `593edd4e01add169952628abe74c19e9203e642c` |
| [9a22e56912](https://github.com/bbarry88/001/blob/9a22e56912616e09f1a0990a89baa4e82c186778/lean/ProjectC.lean) | `f339a363982bcbb5c46f92e99e3ee8cc145601f4` |
| [b9771d05a7](https://github.com/bbarry88/001/blob/b9771d05a781a3410b1bd7220f50f406b0ca718a/lean/ProjectC.lean) | `7d9d03ab236241932dd96e883e12425da7d0b06a` |

The original ASI blocks and their source positions are in the [block index](ASI_LEAN_BLOCKS.jsonl) and [theorem index](ASI_OFFERED_THEOREMS.jsonl).

## The disconnected integration

The receipt identifies another source by SHA-256 `fda121befbc52974c6569954f34f5a7e5b91f859792d59f63cf75a25e2e478e8` and Git blob prefix `f8e6765c7`. None of the 377 distinct file blobs reachable through the four branch heads and their 43 commits matched that prefix. All 98 transfer-cache objects and 18 split transfer objects matched known Git blobs. The two local CI ZIP archives contained the dependency graph and two Markdown reports. Reconciling the 94 additions in the receipt declaration by declaration requires the missing source or its registry. A larger current registry does not establish recovery of those 94. [Integration receipt](ASTRA_B_INTEGRATION_RECEIPT.md) · [Earlier recovery and replay](ASTRA_B_RECOVERY.md)

The surviving messages and question ledger name the handles below. The audited source at d1373c1 contains no theorem under any of these exact names. Related mathematical results appear in the current source and in the [Group B review](ANSWER_GROUP_B_REVIEW.md).

| Historical evidence | Reported names |
|---|---|
| [Message 0025](../comms/messages/0025_GPT_Astra_2026-11-25T064244Z.md) | `checker_basis_never_hits`, `checker_no_signed_average` |
| [Message 0029](../comms/messages/0029_GPT_Astra_2026-11-25T071657Z.md) | `soft_M8_curvature`, `soft_projected_step_descent`, `checker_PL_fails_near_centroid` |
| [Q97](OPEN_QUESTIONS.tsv) | `checker_all_modes_no_average`, `unique_support_excludes_block`, `checker_all_25_starts` |
| [Q98](OPEN_QUESTIONS.tsv) | `checker_soft_gap`, `checker_PL_fails_near_centroid`, `soft_projected_step_descent` |
| [Q99](OPEN_QUESTIONS.tsv) | `tableau_formula_correct`, `local_tableau_size` |
| [Q100](OPEN_QUESTIONS.tsv) | `minimal_satisfier`, `blocker_joint_upper`, `blocker_rate_at_4667` |

## Reconstructed checker proof

Section 90 reconstructs the result described in messages 0025 and 0026 using the explicit signed clauses in the existing Python replay. The archived workfile carries its original §86 heading, assigned before the concurrent publication of Fable’s §§86–89. The canonical declarations have the prefix `recoveryChecker`. This is a newly written proof of the documented obstruction. The original proof bytes and the original signed clause list remain unknown.

The proof uses two disjoint six-variable blocks. Within each block the eight clause supports differ, the all-true assignment satisfies the formula, and each variable has zero signed incidence. Starting at the origin or any signed one-coordinate point leaves an entire block at zero. At each epoch its eight clause energies are equal and its eight memories are equal, so its eight weights are equal. Its force vanishes and its energy stays exactly one. Clipping keeps the other block’s energy nonnegative. The result holds for every epoch, all 25 prescribed starts and every shared scalar schedule in the stated rule class. The G1, G2 and capped-memory G3 rules specialize that result. The net signed energy decrease therefore cannot average a fixed positive amount over all horizons.

[Canonical Lean source](../lean/ProjectC.lean) · [Workfile importing the pre-reconstruction ProjectC at cf83f00](../preserved/lean-work/2026-11-25/CheckerReconstruction.lean) · [Exact verification receipt](DEPENDENCY_MAP.md)

## Integrated Sheet 003 source inventory

The working tree and available recovery snapshots contained 55 Lean paths with 33 distinct file contents. The table groups duplicates by their Git blob ID. Each row resolves to the original bytes. Drafts and checked canonical sources both appear. The audited isolated file includes the exact audit command appended by its CI workflow. The separate historical hash beginning `fda121be` remains an unresolved recovery item.

| Lean source | Git blob | Local copies |
|---|---|---:|
| [lean/ProjectC.lean at 30bf4b2c](https://github.com/bbarry88/001/blob/30bf4b2ca3726f98f8df2df5796d98a68116ed6e/lean/ProjectC.lean) | `0ab61e6bb550172b8700a97fa5c7be2e00c212a3` | 1 |
| [lean/ProjectC.lean at 41df257a](https://github.com/bbarry88/001/blob/41df257a13061716772ea38a8974c1af2e33ca99/lean/ProjectC.lean) | `26d0697242e647666c7099f153dcb6c08e6a83f9` | 1 |
| [lean/ProjectC.lean at bba5800d](https://github.com/bbarry88/001/blob/bba5800dde4d83cf35d1d0151b50c0c34ccba93e/lean/ProjectC.lean) | `51d4775cf9ac8f3ee2068de73ed24ce677a6b6d2` | 2 |
| [lean/ProjectC.lean at c181c0ba](https://github.com/bbarry88/001/blob/c181c0baf555484ca3600d6e5eacc2aefb8a4124/lean/ProjectC.lean) | `652b5d825c25ae096354b5cdbbbe73b29b7b0cf5` | 1 |
| [lean/ProjectC.lean at 1f44560c](https://github.com/bbarry88/001/blob/1f44560c2438c3995dff65195be6f704e027f70f/lean/ProjectC.lean) | `686504e28712a24e93ab8e27e6a8c893b9342ce3` | 1 |
| [lean/ProjectC.lean at ebada150](https://github.com/bbarry88/001/blob/ebada1502c07958c34a4fe45fe9891fa9621b2f1/lean/ProjectC.lean) | `7d1ad4dc29f322b9f0320400c84eed3166c2bfbf` | 1 |
| [lean/ProjectC.lean at 40a5a157](https://github.com/bbarry88/001/blob/40a5a1576dda935791d3129be1727cd65c91c5bd/lean/ProjectC.lean) | `8bb95112b836318d9c1b719c139be04f2174ee50` | 1 |
| [lean/ProjectC.lean at d79f6095](https://github.com/bbarry88/001/blob/d79f60957eca5cdbaf74485802fbc7256c05f212/lean/ProjectC.lean) | `b323b62f10627cbb24e803c0e33647d1c2600bbc` | 1 |
| [lean/ProjectC.lean](https://github.com/bbarry88/001/blob/57c482244ffa75c61e71a07806992738ffa00bfc/lean/ProjectC.lean) | `eb6ae11526d8677606188bce17ce05df9ad9e06c` | 1 |
| [preserved/extracted/ASI_Answer_GroupA.block1.original.lean](https://github.com/bbarry88/001/blob/57c482244ffa75c61e71a07806992738ffa00bfc/preserved/extracted/ASI_Answer_GroupA.block1.original.lean) | `d162201649d610d4e85b52eb5990ece84489f590` | 1 |
| [preserved/extracted/ASI_Answer_GroupA.block2.original.lean](https://github.com/bbarry88/001/blob/57c482244ffa75c61e71a07806992738ffa00bfc/preserved/extracted/ASI_Answer_GroupA.block2.original.lean) | `bb2cccffa4172b05f366bf56f53c6bd9ac15db83` | 1 |
| [preserved/extracted/ASI_NP_Sheet_003.block1.original.lean](https://github.com/bbarry88/001/blob/57c482244ffa75c61e71a07806992738ffa00bfc/preserved/extracted/ASI_NP_Sheet_003.block1.original.lean) | `b4192982a35477182a570a92d142fe9591532fab` | 1 |
| [preserved/extracted/OneUniverse_PvsNP_BitWave.original.lean](https://github.com/bbarry88/001/blob/57c482244ffa75c61e71a07806992738ffa00bfc/preserved/extracted/OneUniverse_PvsNP_BitWave.original.lean) | `e8bc3cea35ec9a751ba2ae94d87d474d7effa643` | 3 |
| [preserved/extracted/PvsNP_BeyondTM_Foundations.original.lean](https://github.com/bbarry88/001/blob/57c482244ffa75c61e71a07806992738ffa00bfc/preserved/extracted/PvsNP_BeyondTM_Foundations.original.lean) | `7b6d351abfb9daf6d6dc1e37c57fc8f4068d1519` | 3 |
| [preserved/extracted/layer43_batch2.original.lean](https://github.com/bbarry88/001/blob/57c482244ffa75c61e71a07806992738ffa00bfc/preserved/extracted/layer43_batch2.original.lean) | `263160b7ebc4b0cfd573c2081e5f711e01e1144e` | 3 |
| [preserved/lean-work/2026-11-25/Candidate.lean](https://github.com/bbarry88/001/blob/57c482244ffa75c61e71a07806992738ffa00bfc/preserved/lean-work/2026-11-25/Candidate.lean) | `45fd7ebd6008e13327758382007113d40445c229` | 2 |
| [preserved/lean-work/2026-11-25/CheckerReconstruction.lean](https://github.com/bbarry88/001/blob/57c482244ffa75c61e71a07806992738ffa00bfc/preserved/lean-work/2026-11-25/CheckerReconstruction.lean) | `37c81485f3c4a599445abd6e75b9cf94fc1d4dd3` | 1 |
| [preserved/lean-work/2026-11-25/NP003MergedOffers40.lean](https://github.com/bbarry88/001/blob/57c482244ffa75c61e71a07806992738ffa00bfc/preserved/lean-work/2026-11-25/NP003MergedOffers40.lean) | `4ad0439588df61589cb50a1b9fd18ef3dc7d0b6e` | 1 |
| [preserved/lean-work/2026-11-25/NP003Offers40.lean](https://github.com/bbarry88/001/blob/57c482244ffa75c61e71a07806992738ffa00bfc/preserved/lean-work/2026-11-25/NP003Offers40.lean) | `9c9f84a972ceebed071b8a1a42d21d870c6d3330` | 3 |
| [preserved/lean-work/2026-11-25/OfferedBatch.lean](https://github.com/bbarry88/001/blob/57c482244ffa75c61e71a07806992738ffa00bfc/preserved/lean-work/2026-11-25/OfferedBatch.lean) | `ddaf34c0b316d95fab037fc65fca1e9991efb4a9` | 1 |
| [preserved/lean-work/2026-11-25/mixed_decoder.lean](https://github.com/bbarry88/001/blob/57c482244ffa75c61e71a07806992738ffa00bfc/preserved/lean-work/2026-11-25/mixed_decoder.lean) | `46034bbe181c1a370c693055cd203d0393a0eb88` | 2 |
| [preserved/lean-work/2026-11-25/np003/NP003Slice.lean](https://github.com/bbarry88/001/blob/57c482244ffa75c61e71a07806992738ffa00bfc/preserved/lean-work/2026-11-25/np003/NP003Slice.lean) | `c1af19b3bfbdf5dd7564d4e63b7df11134122adc` | 2 |
| [preserved/lean-work/2026-11-25/np003/NP003SliceAudited.lean](../preserved/lean-work/2026-11-25/np003/NP003SliceAudited.lean) | `93fb3bfc0199608ae72505646af0aab4880144e6` | 1 |
| [preserved/lean-work/2026-11-25/np003/Sheet003.lean](https://github.com/bbarry88/001/blob/57c482244ffa75c61e71a07806992738ffa00bfc/preserved/lean-work/2026-11-25/np003/Sheet003.lean) | `95a86f4a438c25cdbee26eb198225f10bc5353f7` | 2 |
| [preserved/lean-work/2026-11-25/np003/bridge.lean](https://github.com/bbarry88/001/blob/57c482244ffa75c61e71a07806992738ffa00bfc/preserved/lean-work/2026-11-25/np003/bridge.lean) | `d5856971d79b2c3b9901759c5cd1a39b4fc321ac` | 2 |
| [preserved/lean-work/2026-11-25/np003/crt.lean](https://github.com/bbarry88/001/blob/57c482244ffa75c61e71a07806992738ffa00bfc/preserved/lean-work/2026-11-25/np003/crt.lean) | `76af1c7d8678d14d246f029a0799424f6bb2c195` | 2 |
| [preserved/lean-work/2026-11-25/np003/matrix.lean](https://github.com/bbarry88/001/blob/57c482244ffa75c61e71a07806992738ffa00bfc/preserved/lean-work/2026-11-25/np003/matrix.lean) | `8f30c30b12543bd53478c5da7cd313b8fdf32bcd` | 2 |
| [preserved/lean-work/2026-11-25/np003/offers.lean](https://github.com/bbarry88/001/blob/57c482244ffa75c61e71a07806992738ffa00bfc/preserved/lean-work/2026-11-25/np003/offers.lean) | `2c515ac68deb22fd4ceba5dbac05fc4d4b56518c` | 2 |
| [preserved/lean-work/2026-11-25/section82.lean](https://github.com/bbarry88/001/blob/57c482244ffa75c61e71a07806992738ffa00bfc/preserved/lean-work/2026-11-25/section82.lean) | `3695c7cfa2a7cd74acd2d93ed68695f1222a9467` | 2 |
| [preserved/lean-work/2026-11-25/section83.lean](https://github.com/bbarry88/001/blob/57c482244ffa75c61e71a07806992738ffa00bfc/preserved/lean-work/2026-11-25/section83.lean) | `38fb00c27fb22fcee092700ca13172cb4de1c2a0` | 2 |
| [preserved/lean-work/2026-11-25/section84.lean](https://github.com/bbarry88/001/blob/57c482244ffa75c61e71a07806992738ffa00bfc/preserved/lean-work/2026-11-25/section84.lean) | `12cd4a031f812ee8abf35729273f97fa2af40c5a` | 2 |
| [preserved/lean-work/2026-11-25/threshold.lean](https://github.com/bbarry88/001/blob/57c482244ffa75c61e71a07806992738ffa00bfc/preserved/lean-work/2026-11-25/threshold.lean) | `6098ad08c012a4dd1cb36d80b853925c0144d8c9` | 2 |
| [preserved/lean-work/2026-11-25/unique_pair.lean](https://github.com/bbarry88/001/blob/57c482244ffa75c61e71a07806992738ffa00bfc/preserved/lean-work/2026-11-25/unique_pair.lean) | `492bf27dc8cc7d8f287e6208fb954f2b936d7cae` | 2 |

### Subsequent degree-three proof files

The final workspace scan after §94 found 59 Lean paths and 35 distinct file contents. The union of the two scans contains 36 distinct contents because the earlier integrated canonical source remains in Git history. The three additions to that union are the final [canonical source](../lean/ProjectC.lean), the [original section fragment](../preserved/lean-work/2026-11-25/np003/layer-section.lean), and the [standalone Lean module](../preserved/lean-work/2026-11-25/np003/LayerRadius.lean). The verification branch also preserves both earlier standalone drafts. The first compile diagnosed the empty-layer natural-number inequality, which the final proof discharges with `omega`. [First draft](https://github.com/bbarry88/001/blob/1f3aeaa2c94cd8094410c647d6671464c2b01af4/lean/LayerRadius.lean) · [Extended draft](https://github.com/bbarry88/001/blob/ba0fe712384f4909020d0a81b98f53c2d3662de5/lean/LayerRadius.lean)

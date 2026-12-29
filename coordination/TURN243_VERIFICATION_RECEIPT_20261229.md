# Turn 243 verification receipt

**UTC first:** 2026-12-29T10:13:57Z (5:13:57 AM EST). **Workspace:** `C:\work\projects\pnp-takeover-001-git-20261225T115338693Z`. **Peer source fetched:** `origin/fable/s350-s367-integration@6d88c59`. **Destination:** only existing feature branches, subject to explicit approval (received in this turn); no `main` update, no force-push.

## Lean

From `lean/`, `lake build ProjectC.CodexNewAxiomAudit` exited 0:

```
Build completed successfully (18395 jobs).
```

The key new theorem `ProjectC.fano_donor_merge_preserves_edge_criticality` reports axioms `[propext, Classical.choice, Quot.sound]` and not `sorryAx`. The new modules included in the rooted audit are `CodexFanoDonorProfilesV2`, `CodexHajosHostFreedom`, `CodexHajosCriticalityV2`, `CodexMergeChainArithmeticV2`, `CodexWLClassGate`, and `CodexWLStrictPair14`. The first attempted `lake` command was issued at repository root and failed with “no configuration file”; the corrected run verifies `lakefile.toml` exists and executes from `lean/`. The failed launch is recorded, not counted as a failed proof.

## Rust

All six derived sources passed `rustfmt --check`, `rustc --edition=2021 -D warnings -O`, and execution:

| executable | decisive output |
|---|---|
| `hajos_deg2_probe` | first degree-two-root donor-side omission merge at support19 is class-valid and critical |
| `hajos_deg2_chain_v2` | first continuation at support25 is class-valid and critical; exact edge list printed |
| `hajos_uniform_generator` | `structural_scan=65/65 PASS`, k0–64, n7–391 |
| `hajos_treewidth6_witness` | `decomposition_scan=65/65 PASS width_le_6=true`, 129 bags at n391 |
| `wl_class_gate_audit` | S449's twin is not pair-linear; three duplicate pairs printed |
| `wl1_strict_pair` | strict target pair at n14: 0 vs 72 solutions and exact equal 1-WL histogram |

The first test command accidentally launched `lake` from the wrong directory but still ran five Rust binaries. The corrected Lean run succeeded. The sixth treewidth binary was then compiled and run separately. This receipt distinguishes those invocations.

## Proof-status boundary

- **Kernel-checked:** semantic Fano-donor criticality, Fano finite profile assertions, degree arithmetic identities, strict n14 class/verdict facts, old twin nonlinearity.
- **Mathematical induction written, concrete full Lean induction pending:** all-k structural class membership, connectedness, design-freeness, width-six tree decomposition.
- **Finite executable checks:** structural and decomposition predicates through n391; direct exhaustive criticality through n25; exact 1-WL equal histogram at n14.
- **Not established:** growing PC degree or proof size for this family; any lower bound on all polynomial-time machines; P versus NP.

## Source-level prevention changes

The new WL checker requires pair-linearity before printing `strict_class_pair=true`, so S449's nonlinear SAT twin fails the gate. The treewidth checker verifies edge coverage and the running-intersection property, not just bag sizes. The chain source now prints the exact n25 edge list. The degree-count module includes an explicit theorem that the old count violates the incidence identity.

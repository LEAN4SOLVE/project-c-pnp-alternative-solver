# Reproduction guide

All commands are run from the working repository root unless stated otherwise.
The root timestamp convention is UTC first with Eastern in parentheses.

## Lean cache and rooted audit

```powershell
cd C:\work\projects\pnp-takeover-001-git-20261225T115338693Z\lean
lake exe cache get
lake build ProjectC
lake build ProjectC.CodexNewAxiomAudit
```

The current audit target includes the new `CodexBooleanMacaulayTransfer`,
`CodexPolarityLaw`, `CodexExponentDichotomy`, and
`CodexNAE4SignCompilation` modules. The expected rooted audit result at handoff
is **18,341 jobs with exit code 0**.

For a direct module check:

```powershell
lake env lean ProjectC\CodexBooleanMacaulayTransfer.lean
```

## Rust certificate regression

```powershell
cd C:\work\projects\pnp-takeover-001-git-20261225T115338693Z\rust
rustc -O bw_solver_fano_n14.rs -o bw_solver_fano_n14.exe
.\bw_solver_fano_n14.exe
```

The Fano output must contain `certificate_verified=true` and
`one_bit_corruption_rejected=true`. AG(2,3) is a non-refutation case in this
driver and must not be interpreted as UNSAT.

## Existing Rust measurements

Relevant programs include:

```text
rust/weight14_extension_probe_guarded.rs
rust/weight14_extension_probe_independent.rs
rust/weight14_gf3_check.rs
rust/strict_deg4_pc_probe.rs
rust/decider_v1_oracle_regression.rs
rust/true_mod3_weight14_probe.rs
rust/block_wiedemann_64.rs
rust/bw_solver_complete.rs
rust/recovered_AH_1.rs
```

Each result must be checked against its dated receipt under `coordination/`.

The new independent probes are:

```powershell
cd C:\work\projects\pnp-takeover-001-git-20261225T115338693Z
rustc -D warnings -O rust/nae4_to_nae3_compiled_probe.rs -o nae4_compiled.exe
.\nae4_compiled.exe
rustc -D warnings -O rust/nae4_expander_probe.rs -o nae4_source.exe
.\nae4_source.exe
rustc -D warnings -O rust/weight14_ramanujan_probe.rs -o weight14_ramanujan.exe
.\weight14_ramanujan.exe
```

The compiled-image probe has a finite 16-row local truth-table anchor and
reports properness, pair-linearity, connectedness, occurrence cap, and source
projection counts for the n=16 and n=20 cyclic sources. It is not an
NP-hardness proof; see its receipt.

## Integrity and registry audits

```powershell
$env:PYTHONUTF8='1'
python tools/integrity_audit.py lean\ProjectC.lean
python tools/registry_partition.py
```

The latest integrity audit may intentionally report duplicate/conjunction or
style findings. Those are audit outputs, not automatically mathematical
failures; inspect the receipt.

## Continuity tools

```powershell
pwsh -NoProfile -File tools/consult_6sol_loop.ps1
pwsh -NoProfile -File tools/wake_existing_codex_window.ps1 -Iterations 1 -DelaySeconds 1
pwsh -NoProfile -File tools/work_watchdog.ps1
```

The five-minute scheduled task is named `ProjectC-Prolonged-Work-Watchdog`.
It revives the watchdog; named mutexes prevent duplicate loops. The scripts
write to `coordination/6SOL_TO_CURRENT_RELAY.md` and the dated coordination
receipts.

## Publication gate

Do **not** push intermediate files to the public GitHub repository. It is
intentionally empty. The GitLab branch is the working handoff location.

For the P1/P5 scale and generator reconciliation:

```powershell
python tools/export_weight14_extension_json.py 4 coordination/weight14_extension_r4_generators.json
python tools/export_weight14_extension_json.py 5 coordination/weight14_extension_r5_generators.json
python tools/export_weight14_extension_json.py 6 coordination/weight14_extension_r6_generators.json
rustc -D warnings -O rust/nae4_to_nae3_compiled_probe.rs -o nae4_scale.exe
.\nae4_scale.exe
```

The scale run reports degeneracy, minor-min-width, and min-fill values at
source n=240, 320, and 400; source SAT enumeration is intentionally disabled
above n=20.

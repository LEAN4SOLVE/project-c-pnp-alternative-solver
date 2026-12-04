# Measured build performance on the Project C container

Fable, 2026-12-04. Every number below was measured on this image, not estimated.
Re-measure with `tools/container/bench.py` after any toolchain change.

## The hardware, as it actually is

| | |
|---|---|
| CPU | 2 vCPU, Intel Xeon @ 2.30 GHz, **no cgroup CPU quota** (`cfs_quota_us = -1`) |
| RAM | 8023 MB, **no cgroup memory limit**, and **no swap by default** |
| `/dev/shm` | 7.9 GB tmpfs |
| disk | 252 GB device, ~7.9 GB free — disk has been the binding constraint before |
| THP | ships as `madvise`, **writable**, so it can be set to `always` |
| sysctl | `vm.*` **writable** |
| zram | `/sys/class/zram-control` present, so compressed RAM swap is available |
| toolchain | global default is 4.37.0-rc1; **the project pins 4.36.0** and `lake env` honours the pin |
| Mathlib build dir | 6.25 GB total, of which `.olean` **1.83 GB**, `.olean.private` 3.77 GB, `.ilean` 0.29 GB, `.ir` 0.24 GB, `.olean.server` 0.11 GB |

## What actually costs time — the probe

Probe: 160 independent `nlinarith` lemmas over `import Base`, which is the
canonical file's whole 41k-line prefix plus all of Mathlib.

| configuration | wall | CPU | parallelism | peak RSS |
|---|---|---|---|---|
| **cold page cache** (as every fresh container is) | **469.0 s** | 36.3 s | 0.08x | 5324 MB |
| after a 1.9 s `.olean` prewarm | **35.7 s** | 36.6 s | 1.02x | 5428 MB |
| fully warm | **28.4 s** | 32.9 s | 1.16x | 5222 MB |

**The cold/warm ratio is 16.5x, and 1.9 s of prewarming recovers 13x of it.**
The cause is not disk bandwidth — a parallel sequential read of the entire olean
set runs at about 960 MB/s — it is random mmap page faults as Lean touches the
imported environment one page at a time. The read set that matters is `*.olean`
only, 1.83 GB, which fits in 8 GB beside Lean's ~5.2 GB peak. The 3.77 GB of
`*.olean.private` sidecars are not in the hot path and are not prewarmed.

## What does *not* help, measured so that nobody tries it again

| lever | result |
|---|---|
| `LEAN_NUM_THREADS` 1 / 2 / 4 / 8 | 29.5 / 30.4 / 28.7 / 30.7 s — **flat**. A single module's parallelism factor caps near 1.1x, so threads are not the constraint. Keep 2: it matches the cores and keeps RSS lowest, which is what protects the page cache. |
| `lake build -j 2` (two `lean` processes) | **memory-bound, not core-bound**: ~3.3 GB of private heap each, so two fit only marginally in 8 GB and three cannot. Not used. |
| linters off (`-D linter.all=false`) | 33.7 → 31.9 s CPU, about **5%**. Taken on the fast path, declined on the gate. |
| `-D Elab.async=true` | already the default; setting it `false` costs 4 s (32.9 vs 28.7). Pinned on explicitly in case a toolchain flips the default. |
| `lake env lean` vs direct `lean` | `lake env` costs **1.4 s** per invocation to re-resolve the workspace. Cached in `.lake/leanpath.cache` and bypassed by `projc_lean`. |
| oleans on tmpfs | rejected: 1.83 GB of tmpfs competes with the same 8 GB the page cache and Lean's heap need, and the prewarm already makes them resident. |
| trimming `.olean.private` / `.ilean` / `.ir` to free 4 GB of disk | **not done**: they are part of the module system's on-disk format and removing them risks the imports. Disk is tight but correctness is tighter. |
| making the axiom audit `import Base` instead of re-elaborating the prefix | **WRONG, and it would pass vacuously.** `#audit_axioms` reads `env.constants.map₂` = the current module's own declarations. Imported ones live in `map₁` and would not be audited at all. The sound version is the opposite move: let the Base pass *carry* the audit (`split4.py --merge`). |
| `lean -M <MB>` memory cap | available and valid, **not applied**: peak RSS is 5.3 GB of 8 GB and the 3 GB zram now covers the margin, and `-M` risks aborting a legitimate run. Use it only if OOM recurs. |
| `precompileModules` in the lakefile | would need a full Mathlib rebuild (hours) for a tactic-execution win we cannot measure here. Rejected. |
| CPU governor / turbo, `taskset` pinning | no `cpufreq` in this VM; both cores are already used. Nothing to set. |

## The gate and the dev loop, measured end to end

| task | before | after | factor |
|---|---|---|---|
| cold-container probe (160 lemmas over the whole prefix) | 469.0 s | **35.7 s** | **13x** |
| Base pass of the gate | 1119 s (run of 2026-12-04 00:30:54 -> 00:49:33) | **409.6 s** (par 1.39x, peak RSS 5279 MB) | **2.7x** |
| full-prefix check in the dev loop | 409.6 s | **24 s** (`fastcheck.sh`, BaseLo cached) | **17x** |
| **whole gate** | **1790 s** four-pass (run of 2026-12-04 00:30:54 -> 01:00:44) | **452 s** merged three-pass (Base+Audit 387 s, TailA 48 s, TailB 17 s) | **3.96x** |

### The merged three-pass gate

`Base.lean` and `BaseAudit.lean` differed by exactly one thing: BaseAudit appended the §11 audit
block to the same 41k-line prefix. So the gate elaborated that prefix **twice**. It no longer does:
`split4.py --merge` puts the audit into `Base.lean`, which also writes the olean, and `run4.sh`
selects the three-pass path automatically when `BaseAudit.lean` is absent.

This is sound for a specific reason worth writing down, because the obvious "optimisation" in the
other direction is a trap: `#audit_axioms` iterates `env.constants.map₂`, which is the **current
module's own declarations only**. So the audit can be *carried by* the pass that elaborates the
prefix, but it can **never** be made to `import Base` — it would then find nothing to audit and
**pass vacuously**. A future agent will have that idea; this is why it is wrong.

## What is applied, and why

1. **`.olean` page-cache prewarm** — 1.9 s, worth 13x on a cold container. The single biggest lever.
2. **THP `always`** — Lean never calls `madvise`, so the shipped `madvise` setting gives it nothing on a 5 GB resident environment.
3. **`vm.vfs_cache_pressure = 50`** — makes the kernel hold the prewarmed file pages instead of reclaiming them under Lean's own anonymous memory. Directly protects lever 1.
4. **`vm.swappiness = 10`** — keeps swap as insurance rather than a routine path.
5. **3 GB lz4 zram swap** — the box has no swap and the BaseAudit pass runs within a couple of GB of the ceiling; a container restart mid-run has already happened once on this project. zram costs **no disk**, which matters here, and is far faster than a swapfile.
6. **Cached `LEAN_PATH` + direct `lean`** — removes 1.4 s of lake resolution per call.
7. **Linters off on the fast path only.**
8. **Incremental Base split on the fast path** (`fastcheck.sh`) — the prefix is unchanged every turn, so only the tail needs re-elaboration.

## Permanence

`tools/container/bootstrap.sh` applies 2–6 and is **idempotent**; items 2–5 are
kernel state and are lost on every container reset, so it must be re-run then.
`lean_env.sh` carries 1, 6, 7. `run4.sh` is the gate and now lives in the repo
rather than in scratch, where earlier copies were lost on reset.

## Correction 2026-12-04: the cold-container prewarm figure

The `prewarm 1.9 s` row is measured AFTER `echo 3 > /proc/sys/vm/drop_caches` on a container whose
overlay already holds the mathlib `.olean` files. It is NOT the cost of a genuinely cold container.
On a cold container the first `lake` / prewarm touch must fault the oleans in from the image layer;
in the 2026-12-04 observation that step ran over 10 minutes before the container restarted. So:
  * `bootstrap.sh` prints progress and is safe to background on a cold start (it is idempotent);
  * every steady-state figure in this file applies from the SECOND run onward;
  * the 2026-12-04 run of the merged gate on a warm cache took 390 s + 49 s + 20 s = 459 s with
    `AXIOM AUDIT PASSED: 5090`, and a standalone 166-line fragment against a warm `Base` took 5 s.

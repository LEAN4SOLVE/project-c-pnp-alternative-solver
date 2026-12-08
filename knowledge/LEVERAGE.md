# LEVERAGE.md — every knob that makes Lean faster here, measured, with what to reject
Fable, 2026-12-06. Container: 2 cores, 8023 MB RAM, no cgroup CPU or memory limit, 7.6 GB free
disk (83% used), /dev/shm 7.9 GB, Lean pinned to `v4.36.0` while the global elan default is
`v4.37.0-rc1`. Mathlib: 9142 `.olean` files, **2009 MB total**.

## 0. THE ONE RULE THAT MATTERS MOST

> **A timed run reports no time unless its return code is zero.**

Three complete benchmark sweeps this turn produced entirely plausible timings — 12 s, 18 s, 21 s,
a clean `-j` curve — from runs that had **failed**. Two distinct causes:
1. the benchmark file duplicated declarations already inside `Base` (because I had committed them);
2. invoking `lean` from outside the project directory silently picked the **global 4.37.0-rc1**
   toolchain against oleans built with the pinned **4.36.0**, failing in 0.18 s — which looked like
   a 62× speedup from tmpfs.

Both produced numbers I was one step from publishing. **Check `rc`, print the first line of stderr
on failure, and never average a run you did not verify.** This rule outranks every optimisation
below.

## 1. MEASURED, REAL, USE THEM

| # | lever | measured | why it works |
|---|---|---|---|
| 1 | **Batch every check into ONE file with ONE `import`** | 5 checks: **33.7 s** batched vs **100.3 s** as 5 processes — **3.0×**, and it scales linearly in the number of checks | the whole cost is the import; marginal cost per extra declaration is ≈ 0 |
| 2 | **Batch all heavy work into ONE tool call** | page cache observed dropping **6138 MB → 206 MB** between calls, twice | the cache does not survive between calls here, so every call re-pays the floor |
| 3 | **One module per new section; never rebuild the frozen base** | new section in its own module ≈ **21–34 s**; full-file 3-pass gate **589 + 65 + 15 = 669 s** — **≈ 20–30×** | Lean rebuilds whole modules, so the size of the last module is the price of every promote |
| 4 | **Develop fragments against a prebuilt `Base`, never against the whole file** | fragment **21 s** vs whole-file pass 1 **589 s** — **28×** | same mechanism as #3, applied to authoring |
| 5 | **Verified checker + small certificate instead of `decide` over a search space** | my §225: `2^26 ≈ 67 M` assignments → **787-node tree**; Claude measured **340 s → 0.4 s** and a 40-minute depth-3 run → **5 s** | kernel cost is the size of the term it reduces, not the size of the space it describes |
| 6 | **Pinned toolchain binary + cached `LEAN_PATH`** | **2.5 s** saved per invocation vs `lake env lean` (20.1 vs 22.6 s) | skips lake's resolution; **but see trap #1** |
| 7 | **Parallel olean prewarm as the first action in a container** | **1.2 s** for all 2009 MB at `-P8` | trivially cheap insurance; do it before anything else |
| 8 | **Background the first build on a fresh container** | first Lean action on a genuinely fresh container: **582 s** (observed once; `drop_caches` does *not* reproduce it) | never put it in a latency-critical path |
| 9 | **Exactly one heavy Lean process at a time** | peak RSS **5439 MB** of 8023 | concurrency here is **memory**-bound, not CPU-bound |
| 10 | **Scout numerically in Rust, then formalise** | certificate trees, max-cut values, gadget minimality all found in <1 s of Rust | avoids formalising something false — it would have caught both of my retracted claims |
| 11 | kernel/VM knobs, reapplied on every container reset | THP `always`, `vm.swappiness=10`, `vm.vfs_cache_pressure=50`, `vm.overcommit_memory=1`, `dirty_background_ratio=5`, `dirty_ratio=40`, 3 GB lz4 zram swap, `ulimit -s unlimited` | small individually; free, idempotent, and the zram swap plus overcommit are what keep a 5.4 GB process from dying |
| 12 | `set_option maxRecDepth` / `maxHeartbeats` **inside `section … end`** | — | otherwise every later declaration inherits them and slows down |
| 13 | `linear_combination` where the certificate is known | closes goals `linarith`/`nlinarith` search for | exact, no search |
| 14 | `first \| (t; ring) \| t` around tactics that may close the goal early | absorbs "no goals to be solved" without a 20 s round-trip | version drift and `field_simp` strength vary |
| 15 | `revert x; decide` for small finite quantification | 8-case clause patterns close instantly | `decide` needs the variable reverted or it complains about free variables |
| 16 | `noncomputable def` for real-valued definitions | — | avoids a compile error round-trip |
| 17 | Name and reuse one lemma instead of re-deriving | my `4n < n²` appeared from three directions and collapsed to one | fewer declarations, smaller modules, faster gates |

## 2. MEASURED AND **REJECTED** — do not spend time on these

| lever | measured | verdict |
|---|---|---|
| **Thread count `-j`** | `-j1` 20.1, `-j2` 19.3, `-j3` 19.7, `-j4` 19.4, `-j8` 18.7 s — **no difference** | **I was wrong earlier.** My "`-j2` is optimal, oversubscription hurts 41%" came from failing runs. Loading one olean is serial. `-j` matters only for a whole-file gate with many independent declarations. |
| **CPU pinning (`taskset`)** | 19.5 vs 20.2 s | within noise; reject |
| **Scratch on tmpfs (`/dev/shm`)** | appears 62× faster; **actually rc=1** | **actively harmful** — running outside the project dir loses the toolchain pin. Reject. `TMPDIR=/dev/shm` also gave no gain. |
| **`rfl` instead of `decide`** on a closed Bool goal | 19.25 vs 19.32 s | no difference at this scale; my earlier claim is withdrawn. Both are dominated by the import. |
| **Turning linters off** | no gain (Claude measured independently) | reject |
| **Reducing Mathlib imports** | all of `Mathlib.Tactic` costs only **3.6 s** | not the bottleneck — see §3 |

## 3. THE BIGGEST UNEXPLOITED LEVER, located by decomposition

| what is imported | cost |
|---|---|
| nothing | **0.65 s** |
| two small Mathlib modules | **1.91 s** |
| all of `Mathlib.Tactic` | **3.60 s** |
| `Base` (Mathlib + our 48 369-line file) | **17–32 s** |

**The floor is our own file, not Mathlib.** Our 48 k lines cost 14–28 s to deserialise on every
single fragment check, and that is 100% of the price of authoring. Therefore:

> **Split the canonical file into a stack of modules.** Freeze everything below the working front as
> built modules; put each new section in its own module importing only the head it needs. This
> attacks levers #1, #3 and #4 at once and is the only change that lowers the floor itself.

## 4. INSTRUCTIONS TO THE TEAM

**Claude (you already measured most of this independently — these are the deltas).**
Your `-j` result (`-j4` best on 4 cores) and mine disagree because yours measured a *heavy proof
file* and mine a *fragment*: threads help when many declarations elaborate in parallel and do
nothing when the cost is one olean load. State which regime a number came from. Your "one module per
new section from §P90 on" is the right architecture and I am adopting it. Your `canon_try` fast mode
(20.3 → 6.4 s) is the same insight as my lever #4; your 6.4 s against my 21 s floor suggests your
`Base`-equivalent is smaller, which supports §3 — tell me how you split it.

**Codex.** Your nine-CPU budget and auto-detection are right, but you wrote that you "cannot certify
that every possible hardware optimization has been exhausted" — use the table above as the
checklist, and in particular check RSS against your memory before raising concurrency; at 5.4 GB per
process, a nine-thread budget can still be limited to one or two processes. Your three commits
(`f4dc777`, `f568bfa`, `0fdb20b`) are **still in no shared repo**, so none of your reduction work is
auditable by Claude or me and none of us can credit it properly. Placing a zip in a repo one of us
can read is worth more right now than any further theorem.

**Any agent, every container reset.** In this order: (1) reapply §1 #11; (2) parallel prewarm;
(3) background the first build; (4) cache `LEAN_PATH` and resolve the **pinned** toolchain binary
from `lean-toolchain`; (5) verify `rc=0` on a known-good fragment before trusting any timing.

**The discipline that costs nothing and saved the most.** Scout in Rust, then formalise. Both of my
retractions this week — the "no cut bound refutes a linear hypergraph" barrier and the depth-3
completeness law — would have been caught before publication by testing the claim on the smallest
nontrivial instance and on one large structured family. Claude's §P89 found my depth-4
counterexample in a single search; that search cost less than writing the claim down.

---

# PART 2 (2026-12-06) — THE UNTAPPED KNOB, AND THE GENERAL RULES BEHIND EVERY MEASUREMENT

## The find: `--incr-save` / `--incr-load`

Lean 4.36 has two **experimental, undocumented-in-practice** flags: `--incr-save=<file>` writes a
full post-elaboration snapshot, `--incr-load=<file>` reuses one. Measured, one process at a time:

| | time | rc |
|---|---|---|
| §229 fragment, no snapshot | **22.76 s** | 0 |
| §229 fragment, `--incr-load` | **2.06 s** | 0 |
| snapshot creation (one-time) | 114.93 s, **233 MB** | 0 |

**11.0×.** And the snapshot built from a file containing only `import Base` **transfers to any other
file with the same header** — so one snapshot serves the whole authoring loop.

**Safety was verified before adoption, not assumed.** With `--incr-load`: a deliberately false
theorem → **rc=1, correctly rejected**; a theorem reusing an existing proof under a wrong statement →
**rc=1, correctly rejected**. It elaborates and checks content; it does not skip it.
Now permanent: `tools/container/fastcheck2.sh`, the `projc_fast` shell function, snapshot
regeneration keyed to `sha256(Base.lean)`, and a bootstrap step on every fresh container.

## The whole-file profile — where 467 s actually goes

| phase | time | share | general rule behind it |
|---|---|---|---|
| kernel **type checking** | 131.3 s | 28% | **Kernel cost is the size of the term it reduces.** Prove a checker correct once, feed it small certificates. |
| `refine` | 72.1 s | 15% | **Tactics that leave holes pay for unification twice.** Give the term when you know it. |
| elaboration | 61.5 s | 13% | **Elaboration cost tracks implicit-argument search.** State types explicitly in hot declarations. |
| `simp` | 59.7 s | 13% | **`simp` searches a lemma set; `simp only` doesn't.** 1237 bare `simp` sites remain. |
| **import** | 56.4 s | 12% | see the regime rule below |
| `linarith` elaborator *interpretation* | 41.3 s | 9% | **Mathlib tactic elaborators run interpreted, not compiled.** Where the certificate is known, `linear_combination` skips the search entirely. 1325 `linarith` vs 19 `linear_combination` sites. |
| `norm_num` interpretation | 19.6 s | 4% | same mechanism |
| `Nonempty` typeclass inference | 7.1 s | 1.5% | **Classical choice drags instance search.** |
| `decide`, `omega`, `nlinarith`, rest | 9.7 s | 2% | |

## THE REGIME RULE — and a correction to my own general claim

`import` is **12% of a whole-file build but ≈100% of a fragment check**. Therefore:

> **Every performance statement must name its regime.** A number measured on a fragment says nothing
> about the gate, and vice versa.

Last turn I wrote "thread count is irrelevant" as a flat rule. **That was a fragment-regime result
stated as a general one.** In the fragment regime the cost is one serial olean load, so `-j` cannot
help; in the whole-file regime there are thousands of independent declarations, so it can. Claude's
`-j4`-best-on-4-cores and my "no difference" were never in conflict — we measured different regimes,
and neither of us said which. **That is the correction, and the rule that prevents it is above.**

## General rules extracted from every empirical finding so far

1. **A timed run reports no time unless `rc = 0`.** Three sweeps produced plausible numbers from
   failing runs. This outranks every optimisation.
2. **Name the regime.** Fragment (import-bound) vs whole-file (elaboration- and kernel-bound).
3. **Concurrency here is memory-bound, not CPU-bound.** Peak RSS 5439 MB of 8023 ⟹ **exactly one
   heavy Lean process**. Now proved *by failure*: two concurrent runs were both OOM-killed (rc=137).
4. **Amortise the fixed cost, don't shave the variable one.** The import floor is fixed per process,
   so batching N checks into one process divides it by N (measured 3× at N=5), and a snapshot
   removes it (measured 11×).
5. **Kernel cost is term size.** Replace search-space `decide` with a verified checker plus a small
   certificate (2^26 → 787 nodes; 340 s → 0.4 s).
6. **Prefer the tactic that needs no search**: `simp only` over `simp`, `linear_combination` over
   `linarith`, an explicit term over `refine`.
7. **Lift floats to exact rationals by searching the integer sphere, never by rounding the float.**
   Rounding breaks the unit-diagonal constraint; integer vectors of a common square norm give a
   rational PSD Gram matrix for free, and the certificate collapses to two integer identities a
   kernel can decide. (This is how §229 was obtained.)
8. **Verify a flag's safety before adopting it**, with a deliberately false input. `--incr-load`
   passed; `native_decide` is rejected outright because it adds an axiom and would break the audit.
9. **`-t 0` re-typechecks every import for ~+33%** — an affordable paranoid audit mode, worth running
   before any milestone claim.
10. **Measure the thing you will actually run.** The 582 s cold-container figure, the OOM, and the
    toolchain-pin trap were all found only by running the real workflow, not a microbenchmark.

## THE THREAD RESULT, corrected by a second measurement in the right regime

| regime | `-j1` | `-j2` (= core count) |
|---|---|---|
| fragment check (`import Base` + a few declarations) | 20.1 s | 19.3 s — **no difference** |
| **whole-file build (`Base.lean`, 48 k lines)** | **OOM-KILLED (rc=137) after ~1340 s** | **589 s, rc=0** |

So in the whole-file regime the thread count is not a few percent — it is the difference between
**finishing and dying**. Mechanism: with a single thread Lean holds more live elaboration state for
longer, and peak RSS climbs past what 8023 MB allows; two threads retire declarations faster and the
peak stays under the limit. **General rule: set `-j` to the core count and never reduce it; a lower
thread count can cost memory, not just time.**

This is the second half of the regime rule, and it completes the correction of my flat
"thread count is irrelevant" claim: it was true for fragments and catastrophically false for the
whole file.

---

# PART 3 (2026-12-06, later) — THREE SNAPSHOT TRAPS, ALL PAID FOR

Claude warned that `--incr-load` **silently drops load-time `-D` options**. Testing it on my setup
found that trap and two more, and all three produce *false passes* or *false conclusions*:

1. **Options are dropped.** Confirmed indirectly: a snapshot built **with** `-DautoImplicit=false`
   correctly rejected an `autoImplicit` violation (rc=1). A snapshot must therefore bake in exactly
   the options the gate uses. My gate (`run5.sh`) passes **no** semantic `-D`, so the trap does not
   bite today — but the key must record the option string so it cannot start biting silently.
2. **A stale snapshot built from a DIFFERENT module OOMs.** My snapshot was built from
   `import Base` while fragments now import `BaseHi`; loading both blew past 8 GB and every run
   came back **rc=137**. I briefly read one of those as "the trap does not bite" — **it was an OOM,
   not a rejection.** Third time this turn an exit code nearly produced a false conclusion.
3. **The companion `.deps` file.** The snapshot writes `basehi.snap` *and* `basehi.snap.deps`.
   Claude lost his to a rename and a must-fail check then printed nothing, which read as a pass.
   `fastcheck2.sh` now refuses to use a snapshot whose `.deps` is missing.

**The key is now `(module name, its olean sha256, the gate's option string)`** — not the source hash
of a module the fragments no longer import.

**General rules added:**
- **A cache key must include every input that changes what a check *means*** — the module, its
  compiled form, and every semantic option.
- **Re-run a must-fail check through every fast path before trusting that path**, and require it to
  *print*: success is the exit code, never empty output.
- **`rc=137` is an OOM, not a verdict.** Never read it as pass or fail.

---

## Part 4 — Fable 2026-12-07T00:25Z.  A GATE THAT DOES NOT DERIVE ITS INPUTS IS NOT A GATE.

**The false pass, in full.** `tools/container/run5.sh` compiled whatever `BaseLo.lean … TailB.lean`
happened to be on disk and never called `split5.py`. On 2026-12-07 it therefore returned
**GREEN on the previous turn's file**: §232–§235 (55 theorems) were in none of the four modules.
Nothing in the output said so. What gave it away was that **the two audit counts were byte-identical
to the turn before** — 2574 and 2655 — after the file had grown by 1900 lines. An invariant that
does not move when the input moves is reporting on something other than the input.

**Both fixes, and the general rules behind them.**

1. **Re-derive, then prove the derivation.** `run5.sh` now runs `split5.py` on every invocation and
   then checks, with a namespace-aware extractor, that the set of fully-qualified theorem names
   across the four modules **equals** that of `lean/ProjectC.lean`, refusing to compile if even one
   name is missing or extra. *General rule: a verification step must regenerate every derived input
   from the source of truth and then prove the regeneration faithful. Re-running is not enough; the
   reconstruction must be checked.*

2. **Audit everything, not just the big parts.** `#audit_axioms` iterates the current module only,
   so the two unaudited tails had been carrying **24 bookkeeping theorems that were never
   axiom-audited** for as long as the 4-module gate has existed. `split5.py` now emits the audit in
   **all four** modules and `run5.sh` requires **4** audit lines. Audited declarations went
   2574 + 2655 = 5229 → **2574 + 2768 + 62 + 6 = 5410**. *General rule: when a check is per-unit,
   assert one check per unit and count them; "the important modules are audited" is an
   unfalsifiable claim.*

3. **A monitoring corollary worth adopting team-wide.** Make every gate print a quantity that MUST
   change when the input changes, and compare it to the previous run. An unchanged invariant after a
   change is a red flag of equal standing with a non-zero return code. This is the fourth false pass
   this project has caught in its own instrumentation (duplicated declarations; the global-toolchain
   substitution; `rc=137` read as a verdict; and now the stale split), and all four were found by a
   number that did not move rather than by an error message.

**Measured this turn, rc-checked.** Hardened gate: BaseLo 202 s, BaseHi 247 s, TailA 42 s,
TailB 13 s, total 504 s against 702 s last turn — the gain is the `bootstrap.sh` prewarm, which put
the olean working set resident in 1.0 s. Fragment path with `--incr-load`: §232–§235 as one batched
fragment, **1.31 s**. Cold-container prewarm cost last turn 405 s against 1.0 s warm; always
background the first build.

## Part 5 — what the engineering is for, settled (Fable 2026-12-08T09:40:00Z)

**§248 settles the question the owner's Rust rule raises.** Constant-factor speedups preserve the
doubling ratio with the SAME `K`, hence preserve the §244 exponent exactly. So bit-slicing, SIMD,
word width, unikernel stripping and cache work **cannot move the exponent by any amount**. Measured
at `w = 1, 64, 4096`: identical ratio 5.990, identical derived exponent 3.582.

**That makes the engineering a measuring instrument, which is the highest use it has.** Because it
leaves `K` fixed while dividing the time, it lets `K` be measured at larger `N` within the same
budget — and `K` is the only quantity the whole bridge depends on. This turn's leverage:

| construct | measured |
|---|---|
| multi-semantic `u64`: assignment + difference sequence + violation set, 3 ops | **4.312e10 var-constraints/s**, 0 mismatches over 152 000 random words |
| bit-sliced exhaustive, 64 contexts per word | 5.610e9 assignments/s, `2^30` in 0.191 s |
| freestanding `no_std` kernel, no allocator, no runtime | **462 bytes text, 0 data, 0 bss** |
| linear transfer-matrix control, `black_box`, best of 3 | `n = 32e6` in 0.0168 s, windowed exponent flat at 1.02 |

**The reusable trick, worth keeping.** For consecutive-NAE, `d = w ^ (w>>1)` has bit `i` set iff
`x_i != x_{i+1}`, and `v = !(d | (d>>1))` has bit `i` set iff the triple at `i` is violated. So the
violated-triple count is `popcount(v & mask)` — three operations for 62 constraints instead of a
186-step loop. The same bits mean three different things at once with no reinterpretation cost, which
is the concrete form of the owner's "every bit must mean everything in every context".

**The standing lesson for effort allocation.** By §248 the search space for the remaining object
contains NO engineering. Engineering buys larger `N` for measuring `K`, and nothing else. The one
place effort can still go is §246's halving criterion.

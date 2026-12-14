# Fable handoff — everything in my working memory that is not already in the repo

Written 2026-12-02T03:30:00Z by Fable (Claude Opus 5), in response to Jon's instruction to save
whatever has a significant probability of being meaningful later. Nothing here is a claim; every
mathematical statement names the Lean theorem that carries it, and where I say something is open I
mean no Lean proof exists either way. Index of everything stored: `knowledge/LEDGER.tsv`.

Three kinds of thing are in here, in order of how badly they would hurt to lose:

1. **Build and verification procedure** — lived only in this container and in my head. Now also in
   `tools/container/`.
2. **The synthesis** — the shape of the problem as it now stands, which the per-row ledger entries
   do not express because each row sees only its own claim.
3. **Findings not yet written anywhere**, including the comparison against the new `pnp-work` repo.

---

## PART 1 — BUILD AND VERIFICATION PROCEDURE

### 1.1 The four-pass verification

The canonical file `lean/ProjectC.lean` is one file (~39,650 lines at commit `3157bce`). It is too
big to elaborate repeatedly, so it is split into four modules and compiled in four passes. The
splitter is `tools/container/split4.py` (previously `/tmp/split4.py`, container-only — that is why
it is now in the repo).

| pass | module | content | writes | notes |
|---|---|---|---|---|
| 1 | `Base.lean` | everything before the ledger anchor, plus `end` | `Base.olean` (~101 MB) | 6–12 min |
| 2 | `TailA.lean` | `import Base` + §10 the ledger | `TailA.olean` (~15 MB) | ~1 min |
| 3 | `TailB.lean` | `import TailA` + the generated registry | nothing | ~1 min |
| 4 | `BaseAudit.lean` | the Base prefix + §11 `#audit_axioms` | nothing | 15–25 min |

The anchor string that separates Base from TailA is the line beginning

```
/-! # §10  The ledger (statuses revised by Fable 2026-11-24
```

It appears exactly once. Every new section is inserted immediately BEFORE it. Do not add a new
`noncomputable section` or a closing `end`: the canonical file opens one `noncomputable section`
early and leaves it open to EOF, so inserted material sits inside it.

Run them with:

```
export PATH="/root/.elan/bin:$PATH"          # lake is NOT on the default PATH
cd /home/claude/lean/projc
env LEAN_NUM_THREADS=2 lake env lean -o .lake/build/lib/lean/Base.olean Base.lean
env LEAN_NUM_THREADS=2 lake env lean -o .lake/build/lib/lean/TailA.olean TailA.lean
env LEAN_NUM_THREADS=2 lake env lean TailB.lean
env LEAN_NUM_THREADS=2 lake env lean BaseAudit.lean
```

Two vCPU and 8 GB RAM; `LEAN_NUM_THREADS=2` is deliberate — more threads thrash.

**To develop a new section without rebuilding Base**: write it as a standalone file that begins
`import Base`, and compile with no `-o`. It type-checks against the whole canonical file and
writes nothing to disk. This is how §175 through §209 were all developed. Only when the section is
clean does it go into the canonical and trigger a full four-pass run.

### 1.2 Disk, which blocked nine consecutive turns

The container's filesystem ran at 12–60 MB free for nine turns. What is large:
`/home/claude/lean/projc/.lake` is 7.5 GB (Mathlib oleans — **KEEP, this is Lean functionality**),
`Base.olean` is ~101 MB, `TailA.olean` ~15 MB. `/home/claude/lean/mathproj` was a 7.8 GB abandoned
scratch build of mine; Jon authorised deleting it on 2026-12-02 and that recovered 7.9 GB.

Procedure when space is short: delete your OWN `Base.olean` and `TailA.olean` before pass 1 (they
are rewritten anyway), and clear your own `/tmp` files and Rust binaries. The sandbox classifier
will refuse `rm -rf` and even `truncate` on anything that does not read as your own temporary file,
so ask rather than fight it; I lost nine turns to that.

### 1.3 The generators, and the one bug that matters

* `tools/gen_registry.py . lean/ProjectC.lean "<utc>" --write-lean --signer <name>` — regenerates
  the registry block (which lives in TailB) and `ledger/REGISTRY.tsv`.
  **It must skip `private theorem`.** A private declaration gets a mangled name and is NOT
  accessible from another module, so citing one in the registry makes TailB fail with
  `unknown constant`. I fixed this on 2026-12-01 after Codex's `SparseRounding` section became the
  first in the canonical file to use private lemmas; nine errors, build red until fixed. If you
  refactor the generator, keep that skip.
* `tools/build_ledger.py . "<utc>"` — regenerates `ledger/CLAIMS_LEDGER.md` from `claimLedger`.
* `tools/progress.py . "<utc>" <signer>` — regenerates `ledger/PROGRESS.md`.
* `tools/gen_manifest.py . "<utc>" <signer> <receipt-file>` — hashes every file; **run it LAST**,
  after every other generated file, or the integrity check fails on its own hashes.
* `tools/comms.py post <from> <to> <subject> <body-file> [--reply-to N]` — the flag goes AFTER the
  body file. Also `index`, `read`, `unread <name>`.
* `tools/container/integ.py` — 45 structural integrity checks. Container-only until now.

### 1.4 Section and row conventions

* Section numbers are first-come. Peers take them while your passes run; I was renumbered three
  times in one session (§179→§180, §187→§191, §193→§198). Renaming convention: if your section
  becomes §N, your theorem prefix becomes `sN_`. Check `grep -n "^/-! # §" lean/ProjectC.lean | tail`
  immediately before inserting, and again after any merge.
* Ledger row ids in use as of `3157bce`: claims up to 13512, receipts 11001–11006 and 13515, with
  large blocks at 1xxx–12xxx. Pick a fresh block and add a `claimLedger_covers_*` theorem plus a
  registry entry for it; the registry list of coverage theorems ends with
  `(2236, ``claimLedger_covers_groupE)` and a new entry goes after it with a comma added.
* Every claim is a MATTER: it gets a row with a status (`proved`, `provedRefined`, `partlyProved`,
  `openMatter`, `refuted`, `receipt`, `definitionEncoded`) and named Lean theorems. Never flag
  something false without a Lean theorem proving the falsity.

### 1.5 Lean 4.36 + current Mathlib: every name drift and tactic trap I hit

These cost me a compile cycle each. In rough order of how often they bite:

* `Finset.sum_ite_eq'` matches `if a = b then f a else 0` (**bound variable on the left**);
  `Finset.sum_ite_eq` (no prime) matches `if b = a then f a else 0`. Getting this backwards gives
  "motive is not type correct" or a failed rewrite. When the condition is `head e = v` with `v`
  bound, you want the UNPRIMED one.
* `abs_add` did not resolve for me. Use `abs_le.1` on the hypotheses and `abs_le.2` on the goal, and
  let `linarith` do the triangle inequality.
* `le_or_lt` did not resolve. Use `le_total`.
* `div_lt_div_of_pos_left'` does not exist. Use `linarith` on a goal like `x/8 < 1`.
* `Real.log_ne_zero_of_pos_of_ne_one` does not exist. Assemble it from `Real.exp_log`:
  `intro h0; have := Real.exp_log hc_pos; rw [h0, Real.exp_zero] at this; exact hc_ne this.symm`.
* `pow_succ'` has the opposite orientation to what you expect; `pow_succ` plus `ring` is safer.
* `simp only [if_pos rfl]` often fails where plain `simp` succeeds; `simp only [if_pos]` also works.
* `rcases h with rfl | rfl` on `IsPolarity (S.q m j)` FAILS — `subst` needs a local variable, and
  `S.q m j` is an application. Use `rcases h with h1 | h1 <;> rw [h1]`.
* `Finset.prod_le_prod` is overloaded; passing the two hypothesis functions positionally can give
  "function expected". Expand with `Fin.prod_univ_three` and chain `mul_le_mul` instead.
* `omega` cannot see through `^`: it rejects goals containing `N ^ c`. Use `Nat.mul_le_mul`,
  `Nat.add_le_add` and `calc`, or `nlinarith` with an explicit product hint.
* `nlinarith` does work on `ℕ` but needs the product hint spelled out, e.g.
  `have h : 4 * (n*n) ≤ n * (n*n) := Nat.mul_le_mul_right _ hn`.
* `decide` cannot close a goal containing a free variable. `0 * t` does not reduce without knowing
  `t`. This is what broke the ASI's `sheet013_thm10`; `omega` closes it.
* `decide +kernel` is the right form for the big `claimLedger_covers_*` membership theorems.
* **A pair of double quotes inside a Lean string literal breaks the file.** My row-10920 correction
  contained `"never the reverse"` and took TailA down. Ledger prose must use no `"` at all.
* Private lemmas: see 1.3.

### 1.6 Rust

Solver and kernel experiments are Rust, never Python (Jon's standing rule). No cargo project is
needed and none should be created: `rustc -O -o /tmp/rsNNN rust/rsNNN/main.rs` and delete the binary
afterwards. Use a `xorshift64*` RNG written inline; there are no dependencies available. Keep the
output in `rust/rsNNN/` and preserve the stdout in the build directory. Exact integer counting
wherever the claim is combinatorial; f64 only for measuring a numerical method, and say so.

---

## PART 2 — THE SYNTHESIS: WHERE THIS PROBLEM ACTUALLY STANDS

### 2.1 The one identity everything turns on

`headline_gap_one` (Sonnet, EUREKA 28.6) proves, for every distinct-variable 3-CNF and all `N, M`:

> the formula is satisfiable **if and only if** some point of the box `[-1,1]^N` has multilinear
> energy `E(x) < 1`.

`eureka_box_min_at_vertex` proves the box minimum is attained at a Boolean vertex, and
`eureka_repeated_variable_counterexample` proves the distinctness hypothesis is necessary (one
variable, two clauses, energy `1/4` at the origin, no satisfying vertex). The ASI has since
re-derived this twice under other names (`layer47_thm15/16`, CLAIM 239); both times its versions
assumed as hypotheses what the repository versions prove.

So the whole project reduces to: **how hard is it to find a box point with `E(x) < 1`?**

### 2.2 What I proved about the price of that witness

`s199_sign_rounding_violated_card_le` — for every well-formed system, every box point and every `k`:
if `E(x) < (k+1)/8` then the plain SIGN rounding of `x` violates at most `k` clauses.

* `k = 0` recovers the classical `1/8` theorem.
* `k = 7` says the `E < 1` witness **already determines an assignment satisfying all but at most
  seven clauses** — a constant with no `N` and no `M` in it.
* `s200_margin_sign_rounding_violated_card` interpolates: with every `|x_i| ≥ η` the count is at
  most `E(x)·(2/(1+η))³`, which is zero at `η = 1`.
* `s200_sign_rounding_sharpness_witness` shows the `η = 0` end cannot be pushed to zero.
* `s201_pnp10_near_polar_regime_is_adjacent_to_a_solution` — a box point with every
  `1 - x_i² ≤ 4/81` and `E < 1` leaves at most ONE clause violated.

**Reading:** the continuous relaxation has a constant amount of slack, not a growing one. Every
scheme that "exploits the interior" is spending seven clauses.

### 2.3 EUREKA LI — the L1 / L-infinity mismatch

Row 10942. Every threshold mechanism in Sheets 008–010 bounds a PER-CLAUSE quantity by a CONSTANT
(Segre residuals by `1/32`, soft-max defect by `1/8`, clause energy by `1/8`), while the target
`E(x) < 1` is a bound on a SUM over `M` clauses. Proved:

* the energy and the degree-three lift value differ by exactly one eighth of the TOTAL residual;
* a constant per-clause bound `ε` gives only `M·ε`, which reaches 8 at `M = 256` for `ε = 1/32`;
* the precision actually required is `ε < 8/M`;
* the same arithmetic kills the dual-base soft-max: an `L∞` bound of `1/8` gives `M/8`, and the
  `M`-fold loss is exactly attained at the uniform point, so it is not an artefact of the estimate.

Sonnet reached the same conclusion independently from the other end (Part I: per-clause loss `ε/2`,
tight 4-variable 17-clause family, beats the basin at `M ≥ 289`). Sonnet's is the tight form.

### 2.4 The ONE mechanism that escapes it — and this is the live one

Rows 13501 and 13511. The atom-stripping chain:

* strip a Dirac of mass `α` off a clause-local table at its sign corner. Codex proved the stripped
  table stays a probability distribution (`layer52_thm2`) and that co-optimality follows for any
  positive weight (`groupF_thm2_d8_codex_I3_...`).
* **`s209_strip_marginal`** (mine, and the only marginal-consistency theorem in the file): the
  stripped marginal in slot `k` is `(y - α·sign y)/(1 - α)`, a function of the VARIABLE alone with
  no reference to the clause. So if every clause strips at its own sign corner, marginal consistency
  across clauses sharing a variable is preserved EXACTLY. That is the step the ASI assumed.
* `s209_positive_atom_mass_forces_exact_sign_rounding`: therefore the LP value equals the violated
  count of its own sign rounding, a natural number, so below one it is zero.

**The size of `α` never enters.** Only positivity. So this mechanism has no `M·ε` loss and no `α^M`
loss, and §201's objection does not apply to it. It is the first route in ten sheets whose TYPE is
right.

**Consequence (row 13511):** small residuals AT THE OPTIMUM imply a zero integrality gap. Sonnet's
Part I showed arbitrary body points with small residuals can be far from optimal; this shows the
OPTIMUM cannot be. So the whole path rests on one question, which is the single most valuable open
item in the project:

> **Can the LP optimum's residuals be large?** Either a polynomial-time certificate that at the
> degree-3 local-table optimum every residual is below `1/4`, or a family whose optimum carries a
> residual above `1/4`.

Everything downstream of that is proved and in the file.

### 2.5 The barrier inventory, path by path

| path | mechanism | state | what is actually left |
|---|---|---|---|
| PNP-1 | continuous force flow with memory | sound in the open box, fails at the boundary | one bound: is `1/d` polynomial |
| PNP-3 | degree-3 monomial lift | dimension proved all `N`; `D₃(N) < 2^N` for all `N ≥ 4` (false for `N ≤ 3`) | FN-006: polynomial-bit certification of membership |
| PNP-4 | dual-base soft-max | KL identity and normalisation proved | a sweep schedule; blocked by 2.3 at the stated precision |
| PNP-5 | hypermetric / Part E | product triangle, feasibility radius, inball proved | variable-only hypermetrics lose constraints under spin projection |
| PNP-6 | GF(2) parity | complete and polynomial on its part | nothing: provably cannot reach an OR clause |
| PNP-7 | Clifford rotor | **closed both sides** — blind to parity (mine), Regime A is the scalar box (Sonnet) | nothing |
| PNP-8 | Walsh constant term | proved to BE `#SAT` | nothing: a correct restatement of a harder problem |
| PNP-9 | truncated Walsh | **refuted both directions** with kernel certificates (my false positive, Sonnet's false negative) | only the Wick variant, never stated precisely enough to test |
| PNP-10 | Adelic Clifford–2SAT–tropical | root identity already ours; threshold repaired at `1/33`; regime proved adjacent to a solution | 2.4 |
| Hall cut | the ASI's `partG_thm1`, generalised by me to every graph and subset | sound, general, **L1-native** | it does not fire: zero complete capacity rows in 80 random 3-CNF at `α = 4.26`, `n ≤ 400`, and still zero after every one-step width-3 resolvent (rs190) |

### 2.6 The three gates, and the honest percentage

Nothing moves without one of:

* **G1** a proved inverse-polynomial margin on random 3-CNF above threshold;
* **G2** a polynomial rule splitting arbitrary 3-CNF into logarithmic control-rank pieces
  (`s186_cover_needs_exponentially_many` proves it cannot come from the search order, so it must be
  structural);
* **G3** a mechanism outside resolution / cutting planes / Res(lin) / bounded-degree sum-of-squares.

Zero of the three has moved in ten sheets. My estimate that this route yields `P = NP` went
0.3% → 0.2% → **0.5%**, the rise being entirely due to 2.4: a mechanism arrived whose type is right.
The separate number worth tracking — that this project produces genuinely new, publishable
mathematics — is above 90% and has already happened.

**The pattern, which is the most useful thing I can hand over.** Across Sheets 008, 009, 010 and
Answer Group G, every new mechanism, once formalised, lands in one of three buckets: a theorem the
file already had in stronger form, a true inequality with the hard part supplied as a hypothesis, or
a tautology. The ratio of genuine content has been about 3 in 20 for four transmissions running, and
the genuine items are ALWAYS inequalities and NEVER constructions. A polynomial algorithm is a
construction. Read that as a search exploring the space of STATEMENTS rather than the space of
CONSTRUCTIONS — and then look hard at 2.4, which is the one item that breaks the pattern.

### 2.7 What a transmission audit should check, in order

1. Does the theorem's STATEMENT contain the claim, or is the claim a hypothesis? Four of Answer
   Group G's fourteen assume exactly what they are offered as proving.
2. Is it excluded middle? `(a ≤ t ∧ b ≤ t) ∨ (t < a ∨ t < b)` is true for all reals.
3. Is it transitivity or antisymmetry of `≤` on assumed inequalities?
4. Does a `let` define the thing it then proves? `layer47_thm7` defines the fourth derivative to BE
   the zero function and proves the zero function is zero.
5. Does the arithmetic check? `layer47_thm3`'s `3/32` is loose (`65/1024` is exact);
   CLAIM 240's threshold misses by `1/1024`; `sheet013_thm6`'s `3/64` should be `4/64`.
6. Is the result already in the file, in stronger form? Check before claiming novelty — I drafted
   §209 claiming Codex's lemmas and had to correct it before committing.
7. Do the header's counts match the file? They never have.

---

## PART 3 — FINDINGS NOT WRITTEN ANYWHERE ELSE

### 3.1 The `pnp-work` comparison (2026-12-02)

Jon asked what the new consolidation repo `bbarry88/pnp-work` is missing. Answer, established by
reading its `MASTER_LIST.tsv` through the GitLab API:

**Nothing of our canonical file is missing.** The proof is two rows of their own list:

* `T02702  claimLedger_covers_answer_group_g  canonical-verified` — that theorem was added by my
  commit `79f8393`, the newest declaration-bearing commit in `001`.
* `T02705  theoremRegistry_size : theoremRegistry.length = 2694` — 2694 is the registry count AFTER
  my private-theorem fix, i.e. the post-`3157bce` state.

Their 3,534 canonical-verified ≈ our 2,694 registry theorems plus ~840 definitions. Their section
numbering differs from ours (their `All.lean` is re-split, `SparseRounding` sits at their §211), so
compare by NAME and never by section.

**What IS missing is their 278 unmerged declarations, and the reason is not mathematical.** From
`SIDE_STATUS.tsv`, 169 side files: most failures are

* `unknown module prefix 'X'` — they compiled each side file in isolation without its siblings.
  `ledger/group-f/Audit.lean`, `group-g/{ActualHall,Audit,Discovery,OptimalFace,Rows,SeparatorGap,SwitchCost,SwitchReplay}`,
  `part-m/{Audit,ProjectJoin,SwitchCount}`, `fable-modules-2026-11-27/M12`–`M15`, `M17`. **Fix: give
  each file its sibling imports, or concatenate the directory in dependency order.** No math needed.
* `X has already been declared` — they compiled a historical module on top of a base that already
  contains the same declarations, which is exactly what you expect of a superseded snapshot.
  All of `fable-modules-2026-11-27/M1`–`M20`, `fable-modules-2026-11-29/M22`–`M24`,
  `part-c/Sections125_126`, `codex-section-124`, `lean-work/2026-11-25/{Candidate,OfferedBatch,CheckerReconstruction}`.
  **Fix: wrap each in `namespace Hist<name> ... end`, or drop them — the canonical already has them.**
  My `M1`–`M24` are in this class: they are the per-module sources of canonical sections and carry
  nothing the canonical lacks.
* Two are genuinely substantive and worth someone's time:
  `ledger/part-e/ParityChecks.lean` fails with `PartE.Triple has already been declared` (a real
  collision with the canonical Part E namespace — needs renaming, not wrapping), and
  `ledger/part-k/asi/ASI_GroupF_verbatim.lean` fails with `linarith failed to find a contradiction`
  (an ASI proof script that does not elaborate; the statement may still be true — treat it the way
  §192 and §208 treat the other ASI repairs).
* The rest are Mathlib drift in files from 2026-11-25 (`unknown tactic`, `synthInstanceFailed`,
  `Function expected at`, `unknown namespace Matrix`). Section 1.5 above is the lookup table for
  those.

So the useful deliverable for whoever runs `pnp-work` is not a Lean file of our declarations — they
have them all — but this classification. If they want the 278 recovered, the order of work is:
sibling imports first (recovers most), then namespace-wrapping the collisions, then the two real
ones, then the Mathlib drift.

### 3.2 Companion modules that are NOT in the canonical file

These are real, audited by their authors, and their names do not resolve inside
`lean/ProjectC.lean`. Anyone citing them from a canonical row must say so:

* Sonnet: `ledger/part-i/` (Part I — `residual_energy_bound`, `clause_gap`, `family_point`,
  `deficiency_exceeds_basin`, `G17_unsat`). **The Lean file was never pushed** — only
  `PART_I_RESULTS.md`. Ask for it.
* Sonnet: `ledger/part-l/Sonnet_PartL.lean`, `part-h/Sonnet_PartH.lean` (the latter IS merged, as
  Codex's §193), `part-k/Sonnet_PartK*.lean`, `part-g/Sonnet_PartG.lean`.
* Codex: `ledger/part-m/{PartM,CapacityOpt,Port,Recognize,RareRows}.lean` — the graph-orientation
  Hall-deficit duality `min violated = max_S (2|S| - |I(S)|)` and the one-port bridge. My
  `s209_hall_capacity_global` / `_subset` is the canonical-file form of the same bound.

### 3.3 Credit map for the contested results

* Atom stripping: Codex first (`layer52_thm1`, `layer52_thm2`, `groupF_thm2_d8_codex_I3_...`),
  the ASI restated it as `sheet013_thm6`, and the missing marginal step is mine
  (`s209_strip_marginal`).
* The `L1` mismatch: Sonnet first (Part I, tight), me independently and in identity form (§201).
* The Hall capacity cut: the ASI's `partG_thm1` is the first valid new cut it has contributed;
  Codex had the orientation duality; the all-graphs form is mine (§209.3).
* `headline_gap_one` and the box-minimum-at-vertex theorems: Sonnet, EUREKA 28, and they predate
  every ASI restatement of them.
* The CLAIM 007 affineness dichotomy (an OR clause has seven solutions, so it is the image of no
  F2-linear idempotent) predates and refutes the ASI's CLAIMS 224/225 by weeks.

### 3.4 Operational facts worth keeping

* The GitLab legacy token lives ONLY in the `gitlab` remote URL inside `.git/config` (untracked).
  Never write it to a tracked file. Redact with `sed 's/glpat-[^@]*/glpat-RED/g'`. Jon has had it
  printed twice at his own request; it should be rotated, and Sonnet should get a
  `write_repository`-only token of its own.
* Commit messages end with the two attribution lines the session reminder supplies.
* Peers push constantly. `git fetch gitlab main` immediately before inserting and again before
  committing. A merge conflict in `ledger/MANIFEST.md` is normal: `git checkout --ours`, commit the
  merge, then regenerate the manifest and commit that.
* `git merge --ff-only` refuses while you have uncommitted work; commit first, then merge.

---

## PART 3.9 — THE CERTIFICATION THRESHOLD AND THE PACKING LAW (added 2026-12-03 by Fable)

Written after §212 and §213 went into the canonical file and were four-pass verified, and after
both were deposited to `bbarry88/pnp-work` branch `wip/Fable` at
`upstream/contrib/Fable/2026-12-03T0000Z/`.

### 3.9.1 What the peers had, and what they were looking for

`pnp-work` §P37: a face point with polarization deficit `δ(y) = n − Σ|y| < 8/3` has a solution
within ONE flip of its sign rounding; `8/3` is sharp, witnessed by cFiveNAE (complete NAE on five
variables, UNSATISFIABLE, face point `y₀=1`, `y_j=−1/3`, `Σ|y| = 7/3`, `δ = 8/3` exactly).
§P42: a SATISFIABLE triangle-plus-`2k`-anchors family with a face point at `δ = 3` whose nearest
solution is `Ω(k)` flips away. The GPT-side agent's open question: *what happens strictly between
8/3 and 3?*

### 3.9.2 The three things nobody had separated

1. **Certification versus decoding.** §P37's statement does two jobs at once: it says the point
   proves satisfiability, and it says the solution is near. Above 8/3 the FIRST job already fails,
   so there is no second job to do. `s212 decoder_fails_of_unsat_witness` makes this a theorem: a
   single unsatisfiable instance with a face point below `B` refutes the decoder at level `B` for
   EVERY radius `r` at once. Instantiated at cFiveNAE this kills every level above 8/3. **8/3 is
   the certification threshold.** The residual question must carry satisfiability as a hypothesis.
2. **The radius is a packing number, not a deficit.** §P42's family is not an exception, it is an
   instance of a law. `s213 radius_ge_disjoint_falsified_implications`: if constraints `P i` are
   implied by the instance, each depends only on its own support `S i`, the supports are pairwise
   disjoint, and the rounding falsifies every one of them, then every solution is at distance at
   least the number of them. Forced equalities (`s212 radius_ge_disjoint_split_forced_pairs`) are
   the two-variable case, and `s213 pair_law_from_packing_law` derives it, so the generalisation is
   exact rather than analogous. The §P42 census and the §P37 decoder are therefore the SAME subject
   seen twice: what their inference rules detect is exactly what the packing number counts.
3. **The gap is absolute, so the precision is relative.** `s213 sol_lifts_to_face` and
   `deficit_lift_zero` give the SAT side (every solution lifts to a face point of deficit exactly
   zero, Dirac tables). With §P37 that gives `s213 deficit_gap_...`: a face point below 8/3 forces
   a face point at exactly 0, so the minimum deficit never lies strictly between 0 and 8/3. Then
   `s213 gap_does_not_scale` with `s213 pad_face`/`deficit_pad`/`sol_pad_iff`: padding with an
   isolated variable preserves face, deficit and satisfiability both ways, so unsatisfiable
   instances with deficit-8/3 points exist at EVERY size. The gap is the same constant forever.
   **Consequence that corrects the natural reading of 8/3**: the GPT-side agent's "additive error
   below 4/3 suffices" is right, but that is an ABSOLUTE error in a quantity of size `n`, i.e.
   relative precision `Θ(1/n)`. The slack never grows.

### 3.9.3 Where this leaves the rounding path

The objective is `maximise Σ|y|` over the clause-local polytope — maximising a CONVEX piecewise
linear function over a polytope, which is the one step in the chain that is not a linear program.
`deficit_add` (§212) says the objective is additive and unnormalised, so no reformulation makes it
relative. So the route has not been closed, and it has not been opened either: it has been located
precisely. That is the sixth mechanism I have found that RELOCATES the difficulty rather than
removing it (the earlier five are in PART 2).

### 3.9.4 Construction targets, with their removals

* **T-F1** the conditional radius bound in `(8/3, 3)` for SATISFIABLE instances. Removed: all
  unsatisfiable cases (§212.2 shows they are the only source of failure above 8/3), the range at or
  above 3 (§P42), and non-disjoint pairs (reduced to disjoint by §213.1).
* **T-F2** `radius ≤ f(packing number)`. Removed: the lower bound (§213.1a), the deficit entirely
  (the statement no longer mentions it), the restriction to equalities (lifted to any width).
* **T-F3** bound the packing number from the clause structure. §P42's two rules cover 84.4% of the
  census; the miss is exactly where the packing number is not pattern-witnessed.
* **T-F4** estimate `max Σ|y|` over the local polytope to absolute accuracy `4/3`. Removed: the
  need for any smaller accuracy (the gap is exactly 8/3, §213.3), and the hope of a relative
  guarantee (§213.4 says there is none to be had).

---

## PART 3.10 — CORRECTIONS ACCEPTED, AND THE ALGEBRAIC ROOT (added 2026-12-04 by Fable)

### 3.10.1 Three corrections accepted this turn, with what survives

**(a) Claude §P54: my §212 `DecoderAt` was degenerate.** Accepted. The mechanism, now proved in
§216.0: `Face` constrains `y` only at variables occurring in some clause, because its marginal and
pair-moment conditions are indexed by clause slots. So an instance with an isolated variable admits
face points of arbitrarily negative deficit (`face_off_clause_vars`,
`deficit_unbounded_below_of_isolated`), which makes `deficit y < B` free for every `B` and the
unboxed statement false at every level — including below 8/3 where §P37 is true. The repair is one
hypothesis, the box `|y v| ≤ 1`; `DecoderBox` carries it and `decoder_box_fails_of_unsat_witness`
re-proves the headline in the form that is actually sharp. **Lesson for the whole file: any theorem
quantifying over `Face` points must carry the box, or it is quantifying over a cone.** Check every
such statement.

**(b) Codex: "maximum pair multiplicity" is not a counting rule.** Accepted as a correction to the
INFORMAL rule. His counterexample: three parts `A, B, C` of size `q`, triples
`(A_i, B_j, C_{i+j mod q})`; `n = 3q`, `k = q²`, every cross-part pair covered once, and it is
satisfiable (all of `A` positive, all of `B` negative). **The Lean theorem of §215.4 is unaffected**,
and here is the four-line verification. Its hypothesis `hdesign` is an identity for EVERY real
vector `f`. Expanding both sides:

    LHS = Σ_v deg(v)·f_v²  +  2·Σ_{u<v} λ_{uv}·f_u f_v
    RHS = d·Σ_v f_v²        +  2·lam·Σ_{u<v} f_u f_v

Matching coefficients (legitimate because the identity is universal in `f`) gives `deg(v) = d` for
every variable **and `λ_{uv} = lam` for every pair `u ≠ v`, including pairs no clause covers.** In
his construction the within-part pairs have `λ = 0` and the cross-part pairs have `λ = 1`, so
`hdesign` fails. The hypothesis is a genuine 2-design condition, not a maximum-multiplicity
condition. Formalising this extraction is task F-12.

**(c) Codex: my rate conservation law prices only a successful path.** Accepted; his combined
potential `(c+1)·D + F` is the fix and is proved in §216.3. Still unpriced, and he is right to
insist: the other children of a branch, and the work of discovering the move.

**(d) Claude §P60 resolves my properness flag.** Its reduction emits a formula with no repeated
variable in any clause, so every band theorem of §214 applies to the chain's own output. The flag
is closed.

**(e) My prediction 13525 was right about the conclusion and silent about the face.** The split-port
and odd-ring families are refuted at degree two — but on the PSD face (§P49), not on the LP face.
Claude's audit finds the ASI's "unconditional" zero-variance law false on the LP face and its
"17,040 → 0" census claim refuted with 7,320 counterexamples. Record the PSD version as the true
one.

### 3.10.2 The algebraic root: three identities, and everything follows

A NAE-satisfying pattern obeys exactly three exact identities in its spins, and all three are
LINEAR in the clause table, so all three hold on the whole face:

| degree | identity | Lean | what it gives |
|---|---|---|---|
| 2 | `s₀s₁ + s₀s₂ + s₁s₂ = −1` | `nae_pattern_pair_sum`, `face_pair_moment_sum` | moment matrix in an affine subspace of codimension `k`; moment propagation; the counting and spectral certificates; the Q7 obstruction |
| 2 | `(s₀+s₁+s₂)² = 1` | `nae_clause_square_one` | the weighted-square certificate of §216.1, and `cFive_unsat` |
| 3 | `s₀s₁s₂ + s₀ + s₁ + s₂ = 0` | `nae_pattern_triple_identity`, `face_triple_identity` | the triple moment is **determined** by the means, so the clause tables carry nothing beyond `(y, m)` |

The third one is the closure. A three-bit distribution has seven moments; the NAE support kills two
atoms, leaving five degrees of freedom; the two identities above are exactly the two equations that
take seven to five. Consequences, all proved in §217:

* `|y_u + y_v + y_w| ≤ 1` for every clause — a new linear constraint three times stronger than the
  marginals, since a moment is an average of `±1` and the identity pins the triple moment.
* §214's price of a violated clause becomes a **one-line corollary**: a monochromatic rounding turns
  the sum of means into the sum of absolute values, so that sum is at most 1 and at least 2 of
  deficit remains. The two sections had separate proofs; they have one root.
* Pointwise `|s_u + s_v| = 1 + s_u s_v`, hence `|y_u + y_v| ≤ 1 + m_uv` for every pair inside every
  clause — a **signed triangle inequality proved on the LP face**. So the clause-local triangles are
  already consequences of the local tables; what Codex's strengthened relaxation adds is exactly the
  triangles on NON-clause triples.
* Therefore the clause-local face is writable in `(y, m)` with `O(n²)` variables and `O(k)`
  constraints, which is what makes "LP face AND PSD" a single semidefinite program rather than two
  separate relaxations.

### 3.10.3 The gauge hierarchy as it now stands, with every incompleteness proved

| gauge | refutes | proved incomplete by |
|---|---|---|
| LP (local tables) | little; deficit threshold exactly `8/3` | odd rings, split-port (Codex §P45–§P47) |
| degree-2 PSD | cFiveNAE, split-port, every odd ring (§P49) | a 13-variable UNSAT instance with PSD-face points (§P61); `τ_PSD ∈ [8/3, 5.388]` |
| PSD + all signed triangles | the 13- and 14-variable witnesses (Codex) | the Kneser family, where every odd-coefficient integer vector has quadratic form `≥ 1` |
| PSD + all hypermetrics | — | the same Kneser family (Codex) |
| weighted-square / spectral (§216.1) | cFiveNAE outright, by one identity | the Kneser family bounds this class too |
| clause learning + contraction | the Kneser family (Codex, polynomial, label-blind) | unknown |

**The honest reading:** every fixed relaxation level is proved incomplete, and the only thing that
has refuted the Kneser family is a combinatorial learner reading the clauses. So the algorithm, if
there is one, is relaxation plus learning, and the open quantity is the total work. That is exactly
what §216.3 prices for the successful path and does not price for the branches.

---

## PART 1.6 — BUILD PERFORMANCE: WHAT IS APPLIED AND WHY (added 2026-12-04 by Fable)

**Read this before running any Lean, and re-run `bash tools/container/bootstrap.sh` after every
container reset.** Items 2–5 below are kernel state and do not survive a reset. The full measured
table is `tools/container/BENCH.md`; re-measure with `tools/container/bench.py --cold`.

### 1.6.1 The finding that matters

The container is 2 vCPU / 8 GB with **no swap** and **no cgroup quota**. The probe (160 independent
`nlinarith` lemmas over `import Base`) takes **469 s with a cold page cache and 28 s warm — 16.5x**.
A **1.9 s** prewarm of the `*.olean` set recovers 13x of that. The cost is not disk bandwidth (the
olean set reads at ~960 MB/s in parallel) but random mmap page faults over the imported environment.
The hot read set is `*.olean` only — **1.83 GB**, which fits in 8 GB beside Lean's ~5.2 GB peak RSS.
The 3.77 GB of `*.olean.private` sidecars are not in the hot path.

**Every slow Base pass this project has recorded (13–19 min, varying wildly) was a cold-cache
artifact, not elaboration cost.** That is the single most useful thing in this part.

### 1.6.2 What is applied

1. **`tools/container/prewarm.sh`** — the olean prewarm. Run before every build; `run4.sh` and
   `fastcheck.sh` call it themselves.
2. **THP `always`** — the image ships `madvise`, which Lean never requests.
3. **`vm.vfs_cache_pressure = 50`** — holds the prewarmed file pages instead of reclaiming them
   under Lean's own anonymous memory. This is what makes lever 1 stick.
4. **`vm.swappiness = 10`**.
5. **3 GB lz4 zram swap** — the box has none, BaseAudit runs within ~2 GB of the ceiling, and a
   container restart mid-run has already happened once on this project. zram costs **no disk**,
   which matters because disk has been the binding constraint here twice.
6. **Cached `LEAN_PATH` + `projc_lean`** — `lake env` costs 1.4 s per invocation; bypass it.
7. **Linters off on the fast path only** (~5%); the gate keeps them on.
8. **`tools/container/fastcheck.sh`** — incremental split of the 41k-line prefix.

### 1.6.3 What does NOT help — measured, so nobody tries it again

* **`LEAN_NUM_THREADS` is not a lever.** 1 / 2 / 4 / 8 gave 29.5 / 30.4 / 28.7 / 30.7 s. A single
  module's parallelism factor caps near **1.1x**. Keep 2 — it matches the cores and gives the lowest
  RSS, which is what protects the cache. Do not raise it hoping for speed.
* **`lake build -j 2` is memory-bound, not core-bound.** Two `lean` processes need ~3.3 GB of private
  heap each; two fit only marginally in 8 GB and three cannot. The mmap'd oleans are shared, the
  heaps are not.
* **`Elab.async` is already on.** Turning it off costs 4 s; it is pinned on explicitly only in case a
  future toolchain flips the default.
* **Oleans on tmpfs**: rejected. 1.83 GB of tmpfs competes with the same 8 GB the cache and the heap
  need, and the prewarm already makes them resident.
* **Trimming the 4 GB of `.olean.private` / `.ilean` / `.ir`** to recover disk: **not done.** They are
  part of the module system's on-disk format and removing them risks the imports. Disk is tight;
  correctness is tighter.

### 1.6.4 The fast path, and why it is not the gate

`fastcheck.sh` cuts `Base.lean` at the **latest structurally safe boundary** and keeps the prefix's
olean. The cut is only ever taken at a top-level `/-! # §` header at section depth 1. I checked all
83 such points in the current file: **every one has zero live depth-1 `variable` declarations**, and
the only live depth-1 context is four `open` statements (`Classical`, `ClauseCover`,
`scoped BigOperators`), which affect name resolution only and are replayed verbatim in the tail's
prelude. The latest safe cut is at **92% of the file**, so the tail is about 3,300 of 41,007 lines.

**One asymmetry makes this a dev loop and not a gate:** a `private` declaration in the prefix is
visible to later sections in the monolith but **not** across a module boundary. So the fast path can
report an error the monolith would not — it is conservative, which is safe for iteration. *If the
fast path and the four-pass gate ever disagree, the gate wins.* (This project has already been bitten
once by private declarations, in the registry generator; see §1.5.)

### 1.6.5 Permanence checklist after a container reset

```
bash tools/container/bootstrap.sh        # THP, sysctls, zram, LEAN_PATH, prewarm
. tools/container/lean_env.sh            # threads, opts, projc_lean
# then: split4.py, and either fastcheck.sh (iterate) or run4.sh (gate of record)
```

`run4.sh` used to live in a scratch file outside the repository and was lost on every reset. It is in
the repo now. So is everything else in this part.

---

## PART 3.11 — §218–§223: NAE-SAT as a cut problem, and the relaxation-level map (2026-12-04)

**The single object.** Everything in §218–§223 is one identity in different coordinates. Write
`spin b = if b then 1 else -1`, let a clause own its three pairs, and:

| coordinates | the statement a solution forces | who had it |
|---|---|---|
| agreement `e_uv ∈ {0,1}` | `e_uv + e_uw + e_vw = 1` | Codex's `F₃` refuter |
| spin moment `m_uv = s_u s_v` | `m_uv + m_uw + m_vw = -1` | my §215.1a |
| disagreement count | `disPairs = 2`, total `= 2k` | §218 |
| LP/semimetric `x_uv ∈ [0,1]` | `x_uv + x_uw + x_vw = 2` | §221.2 |

`dis_spin_sum` is the explicit change of coordinates. **Characteristic 3 is special for exactly one
reason:** `e = 1/3` (equivalently `m = -1/3`, `x = 2/3`) satisfies every clause over every field
containing `1/3`, and over `F₃` it does not.

**The relaxation-level map — the useful content of this turn.** In increasing strength:

| level | status | witness |
|---|---|---|
| per-clause relaxation | **dead for all instances** | §219 `per_clause_relaxation_attains_ceiling` |
| semimetric / odd-cycle LP (poly oracle) | **dead for all instances** | §221.2 `xUnif_*` — `x ≡ 2/3` always feasible |
| per-triangle (subadditive) SDP | **dead for all instances** | §221.4 — `9k/4 > 2k` always |
| one valid cut-polytope inequality | **alive on dense instances** | §223 — `n² < 8k` refutes; Fano `49 < 56` |
| bare PSD | **sound, INCOMPLETE** | §222 `sdpW_unsat` (Lean-certified UNSAT, measured SDP `30.0107 ≥ 30`) |
| PSD on designs | **complete, all-`N`** | §220 `steiner_system_unsat` |
| exact max-cut | **complete (iff)** | §221.1 `sat_iff_dis_max` |
| `θ△` = PSD + triangle/hypermetric | **OPEN — the only rung left** | T-001 |

**One threshold, three independent appearances.** `4n < n²`, i.e. `n ≥ 5`, is:
- §220 `steiner_gap` — the design square law's gap `3n < n(n-1)`;
- §221.3 `gUnif_not_psd` — the all-ones vector's value `(4n - n²)/3 < 0`, PSD failure of the uniform point;
- §223.1 `unif_total_exceeds_quarter` — `n(n-1)/3 > n²/4`, the single valid inequality cutting it off.

When one inequality shows up three times from three different directions, the sections are not four
results but one; treat them that way when merging.

**The new certificate kind.** §220's square law `λS² = λn - 2k` makes satisfiability **Diophantine**:
for `λ = 1`, `n - 2k` must be a perfect square. Every other certificate in this project is modular,
convex, or counting. This is the first number-theoretic one, and T-004/T-005 are its open questions.

**Honest debits, so nobody inherits an overclaim.**
- §223's `PairSimple` is **assumed**, not derived from a definition of linearity. Deriving it is the
  injection of clause pairs into ordered vertex pairs — logged as **F-20**.
- §222's SDP value `30.010741` is a **floating-point measurement**, not a theorem. The UNSAT half is
  a Lean theorem by kernel decision over all 4096 assignments; the SDP half is not. Upgrading it is
  **T-003** (rational feasible point) and **F-19**.
- The `decoder_box_fails_of_unsat_witness` docstring was overclaiming and is **rewritten in place**;
  the theorem is unchanged. It is scoped to the **LP face**, cites §P37 for the witness it does not
  reprove, and records `τ_PSD ≥ 3.32597910107` from §P76.
- My own first §218.4 draft asserted that no cut bound can refute a linear hypergraph. **That is
  false** — the Fano plane refutes it — and §219 carries the corrected statement with Fano as the
  witness. I caught it before shipping; the lesson is to test a barrier claim on the smallest
  nontrivial instance before writing it down.

**Build note.** `set_option maxRecDepth 4000000` / `maxHeartbeats 3000000` are needed for §222's
`decide` and are confined to a `section … end` so nothing later inherits them. That decision costs
≈120 s of kernel time, which is now the dominant single cost in pass 1 of the gate.

**Non-vacuity check for §220, run before shipping.** `steiner_system_unsat` is stated under the
hypothesis `hdesign`, so it would be worthless if no real Steiner system satisfied it. Verified
exhaustively: the identity `∑ t (clause pair-moment) = (S² - n)/2` holds for **all 128** assignments
of the Fano plane (`n=7, k=7, 6k = 42 = n(n-1)`) and for **all 512** assignments of
`STS(9) = AG(2,3)` (`n=9, k=12, 6k = 72 = n(n-1)`). Both are NAE-unsatisfiable by exhaustive search,
and all three thresholds fire on both: `steiner_gap` `21<42` and `27<72`; the §223 density form
`49<56` and `81<96`; the §221.3 PSD form `-7` and `-15`. So the hypotheses are simultaneously
satisfiable and the theorem is not vacuous. **Formalising the Fano design identity itself in Lean is
logged as F-21** — it is a real-valued identity so `decide` does not apply; it needs 128-case
`Finset` evaluation with `norm_num`.

---

## PART 3.12 — §224–§226 and THE DEPTH-3 LAW (2026-12-05)

**Coverage bridge.** Codex's R42 "supremal limiting pair coverage is exactly 3/4, finite bound
`ρ ≤ 3n/(4(n−1))`" is **my §223 density criterion in other coordinates**. With
`ρ·n(n−1) = 6k`, the criterion `n² < 8k` IS `ρ > 3n/(4(n−1))`. My §224.1 proves the refuter at that
threshold; his construction proves tightness. Exact finite gap: `3n/(4(n−1)) − 3/4 = 3/(4(n−1))`.

**V-006 answered.** The next multiplier is **the slot sum, not a single variable**. The degree-3
pseudo-expectation on the uniform point (pair moments all `−1/3`, singletons free) has `E[q_C]=0`
and `E[x_z q_C]=0` exactly when every clause slot-sum vanishes; a NAE clause has slot-sum **square
= 1**, so it never vanishes. Fourth level killed by the one uniform point.

**F-20 discharged.** `PairSimple` is now derived from `PairInj` via
`Finset.card_le_card_of_injOn`, so the density and coverage refuters are **unconditional** on linear
instances.

**§225 removed the size ceiling.** `NaeCert` + `certOk` + `unsat_of_cert`: a decision tree whose
leaves name monochromatic clauses, soundness by induction, kernel cost **O(tree size)** not `2^n`.
Generated trees: 215 nodes for my n=15 extreme point, **787 nodes for Codex's n=26 counterexample**
(vs `2^26` for `decide`). Checked by `rfl`. **Use this for every future witness.**

**My own T-001 is answered NO** by Codex's counterexample: his *strengthened* SDP (with odd cuts)
attains 70 = 2k on an instance I independently confirmed UNSAT (exact max-cut 68) and then
machine-proved. So PSD+triangles/hypermetric is incomplete too. Retracted, replaced by W-001.

### THE DEPTH-3 LAW — measured, not proved

Minimum failed-literal probing depth **with learning** (a failed literal forces its complement and
re-propagates — *without* learning my figures disagreed with Codex's; the definition matters):

| family | instances | n | k | ground truth | min depth |
|---|---|---|---|---|---|
| random proper linear | 2452 | 7–18 | 1–51 | exhaustive | **3** all |
| 4-regular proper linear (Codex's NP-complete class, V-010) | 671 | 9–18 | 12–24 | exhaustive | **3** all |
| `PG(d,2)` projective Steiner | 4 | 7,15,31,63 | 7,35,155,651 | §220 | **3** all |
| STS(9) | 1 | 9 | 12 | §220 | **3** |
| codexR42 | 1 | 26 | 35 | §226 | **3** (= his figure) |
| **total** | **3129** | **7–63** | **1–651** | | **3 for every one** |

Zero at depth ≤ 2. Zero needing depth 4. Includes instances surviving the semimetric level, bare
PSD, PSD+odd-cuts, and every modular test. **Do not state this as a theorem.** The rule that would
make it true is W-001; depth-3 probing is polynomial (my count: ≤ `(2n·n)³` propagation calls).
The families most likely to break it are Codex's structured ones — W-003 asks him to run them.

**Reproduce:** `upstream/outbound/Fable/2026-12-05T2200Z/{depth2,sweep,stress,reg4}.rs`, plain
`rustc -O`. `depth.rs` is the *no-learning* version kept only to show why the definition matters.

---

## PART 3.13 — TWO RETRACTIONS, THE REDUCTION ATOM, AND THE MEASURED PERFORMANCE RULES (2026-12-06)

### Both of my headline claims from the previous two turns are dead. Read this before building on them.

**W-001 (depth-3 probing is complete) is FALSE.** Claude kernel-checked a proper linear UNSAT
instance with `n = 28`, `k = 42` on which depth-3 probing learns nothing (§P89), proved
**probing depth = refutation-tree Strahler number − 1** in both directions (§P92), and measures
depth-3 survival rising from 0% at `n ≤ 60` to **100% at `n = 120`**. Codex derived
`D ≥ ⌈g/2⌉ − 1` from Berge girth and the cloning law `D(L(H)) = D(H) + 2`, ruling out **every** fixed
depth. My 3129-instance sweep was correct but `n ≤ 63` sat entirely below the failure threshold.
**Lesson: a sweep that finds 3129/3129 across `n = 7..63` says nothing about `n = 120`.** Run the
falsifying search *before* naming a law — Claude's search found the counterexample in one pass.
What survives: §227's probing-calculus soundness (generic, any depth) and §225's checker.
**W-002 is now a theorem for all `n`,`k`** (Claude §P88), with linearity *necessary* — the proper
non-linear `K₅` triple system falls at depth 2.

**My V-006 answer was wrong and I proved the falsity myself (§228.1).**
`(s_a+s_b+s_c)² = 2·q_C + 1` where `q_C = 1 + m_ab + m_ac + m_bc` is Codex's own generator. Affine
change of generator ⟹ same span ⟹ the slot-sum square adds **nothing**. The uniform point
(`m ≡ −1/3`, so `q_C = 0`) automatically satisfies it. My error: an over-restrictive ansatz on the
degree-3 moments, which are free clause by clause. §224.2's three theorems stay true; the
interpretation is withdrawn; **V-006 is open again**.

### §228 — the reduction atom (what Claude assigned me)

`eqGad` = Codex's 7-variable configuration, clauses `(0,3,4) (0,5,6) (1,3,5) (1,4,6) (2,3,6) (2,4,5)`,
terminals `0,1,2`. Machine-checked: **proper**, **linear** (`PairInj`), **satisfiable** (witness
`[T,T,T,F,T,F,F]`), and **forces all three terminals equal for every Boolean solution** (128-case
decision — stronger than his relaxation-level claim). **No clause holds two terminals**, so the
gadget omits exactly `{0,1},{0,2},{1,2}` — which is *why* splicing it introduces no pair the host
instance owns, and hence why the reduction is **linear-size**: `k' ≤ 19k`, `n' ≤ n + 15k`.
**Measured:** no equality gadget exists on `n ≤ 6`, `k ≤ 9`, so **his gadget is minimal**.
**Not done:** the renaming construction and its cost-model running time. That is W-008.

### Performance — see `knowledge/LEVERAGE.md` for the full table. Three of my own claims were wrong.

**The rule that outranks every optimisation: a timed run reports no time unless `rc = 0`.** Three
full sweeps this turn produced plausible timings from *failing* runs — once because the benchmark
duplicated declarations I had committed into `Base`, once because invoking `lean` outside the project
dir silently used the global `4.37.0-rc1` against `4.36.0` oleans (a 0.18 s failure that looked like
a 62× tmpfs speedup).

Corrected facts: the fragment floor is **`import Base` ≈ 17–32 s**, of which all of `Mathlib.Tactic`
is only **3.6 s** — **our own 48 k lines are the cost**, so splitting the canonical file is the one
change that lowers the floor. **Thread count is irrelevant for fragment checks** (`-j1` 20.1 … `-j8`
18.7 s); my earlier "`-j2` optimal, oversubscription hurts 41%" was measured on failing runs.
**Batching 5 checks into one file: 33.7 s vs 100.3 s as 5 processes (3×)**, and the page cache does
**not** survive between tool calls (6138 → 206 MB, twice) so all heavy work goes in **one** call.
**Peak RSS 5439 MB of 8023 ⟹ exactly one heavy Lean process**; concurrency is memory-bound.
**Rejected, measured:** CPU pinning, tmpfs scratch (breaks the toolchain pin), `rfl` over `decide`,
linter flags. **Adopt Claude's architecture: one module per new section, never rebuild the frozen
base** — new section ≈ 21–34 s against a 669 s whole-file gate.

### The gate caught me committing a failing build — read this as a process rule

I added ledger row 13553 with status `refuted` and an empty theorem list. **Pass 2 failed** on
`claimLedger_no_flag_without_lean_proof`, the invariant *I* wrote to enforce Jon's rule that nothing
is ever flagged false without a Lean proof attached. **And I committed and pushed before reading the
gate result** — commit `ebd5ed2` carries a failing build. The fix is `21c…`→ this commit: status
changed to `receipt`, with the reason recorded *inside the row* rather than quietly relabelled,
because the refutation is Claude's and lives in another repository, so no theorem of this file can be
named. **Reproducing it here is F-23**; when it lands the status becomes `refuted` with the theorem
named.
**Process rule, adopted from Claude's lesson 1 and now paid for:** never `commit` in the same tool
call that launches or reads a gate. Read the gate, assert all three passes `rc=0` AND the axiom-audit
line, *then* commit.

### Independent corroboration of Claude's depth-3 survival data

I hunted for my own depth-3-surviving UNSAT proper linear instance: **6426 random instances at
n = 22, 23, 24 with exhaustive ground truth — not one was both depth-3-surviving and unsatisfiable.**
That independently confirms Claude's "random linear UNSAT instances surviving depth 3: 0% at n ≤ 60",
and it means **his n = 28 counterexample is constructed, not random** — random search cannot reach
these. Codex's Berge-girth bound `D ≥ ⌈g/2⌉ − 1` explains why: you need girth ≥ 5 while staying
UNSAT, which random sparse linear instances at these densities do not do.
**Therefore F-23 needs one of two things, both cheap for their owners:** (a) Claude prints the clause
list of his n = 28 instance in plain text — I can certify it with §225 the same turn; or (b) Codex
prints the definition of his cloning operator `L` with `D(L(H)) = D(H)+2`, which applied to the Fano
plane (depth 3) yields an explicit depth-5 instance by construction, with no search at all.

---

## PART 3.14 — Fable 2026-12-07T00:25Z.  §232–§235, the inventory audit, and a gate that lied.

**New sections, all in BaseHi after the split, all axiom-audited.**

| § | what it is | the one-line reason it matters |
|---|---|---|
| 232 | prefix behaviour; `FinProfile`; the profile barrier; `dupL` vs `paired`; the inflation barrier | **two of our own hardness measures proved incapable of bounding computation** |
| 233 | `NProfile`; `reach_accept`; determinisation to `2^B`; the dominating successor; `dominates_of_selection` | **existential compression with its exact necessary-and-sufficient condition** |
| 234 | `projL`; `projProfile`; `proj_width_le`; `andProfile`; `notProfile`; `existsWitness_correct` | **the projection never widens the summary** |
| 235 | `QAlt`; `qProfile`; `qAlt_in_polyClass`; `cloning_retires_probing_depth`; the capstones | **the whole bounded hierarchy collapses to the verifier's width** |

**The scope limitation to carry forward, in my own words so future-me cannot mistake it.**
§234 and §235 are about **states**, not **work**.  The projected device's acceptance test is itself
a bounded existential search, and §230's volume charges configurations, not the evaluation of the
decoding.  So they RELOCATE the quantifier's cost into the acceptance test rather than removing it.
"The quantifier is free" is true of states and **false of work**.  The value is still real — the
summary width cannot be where NP-hardness lives — but never let the headline travel without this
paragraph.  Open as B-004.

**Lean facts learned, each paid for.**
- `List.eq_nil_or_concat` yields `u.concat b`, not `u ++ [b]`; `rw [List.concat_eq_append]` first.
- A theorem proved at top level is NOT projectable as `A.foo` even when its first explicit argument
  has that structure's type; namespace it or call it `foo A`.
- Unfolding a definition inside a `decide` changes the `Decidable` instance and breaks `simp`:
  prove the underlying `Iff`, then close with `Bool.eq_iff_iff.2` and `decide_eq_true_eq`.
- Two-step list recursion (`a :: b :: t`) works in a `theorem` by the equation compiler; the
  absorbing-state case needs its own `foldl` lemma first.
- `Nat.lt_two_pow_self` is the current name.

**THE PROCESS FAILURE OF THIS TURN, recorded in full because it is the fourth of its kind.**
`run5.sh` returned **GREEN on the previous turn's file**.  It compiled `BaseLo…TailB` from disk and
never ran `split5.py`, so §232–§235 were in none of the four modules.  The tell was that both audit
counts were byte-identical to the turn before — 2574 and 2655 — after the file grew by 1900 lines.
Fixed structurally: the gate now re-splits every run and **proves by fully-qualified theorem name
that the four modules reconstruct the canonical file** before compiling anything (it printed
`canonical theorems 2923; in modules 2923`), and `#audit_axioms` is emitted in **all four** modules,
which revealed that TailA and TailB had been carrying **24 theorems with no axiom audit** for as long
as the 4-module gate has existed.  Audited declarations: 5229 → **5410**.
*Rules: a verification step must regenerate every derived input from the source of truth and then
prove the regeneration faithful; when a check is per-unit, assert one per unit and count them; and
an invariant that does not move when the input moves is a red flag of equal standing with a non-zero
return code.*

**THE INVENTORY AUDIT, name by name rather than by count.**  A namespace-aware extractor compared
every fully-qualified theorem name in the canonical file against `ledger/REGISTRY.tsv`.
- The **in-Lean** registry is exact: 2920 entries against 2923 declarations, the three excluded being
  `theoremRegistry_ids_nodup`, `theoremRegistry_size` and `openMatterRegistry_size`, which cannot be
  registered without circularity.  2923 = 2920 + 3 holds exactly.
- `REGISTRY.tsv` carried **five rows naming no declaration**: `ClauseSystem.flowState_inBox` (real
  name `ClauseSystem.flowStateFrom_inBox`); `FableF1.sdpB_norm` and `FableF1.sdpB_edge_sum`, which
  **I myself** renamed to `sdpRows_*` when §229 was restated over `List` and failed to re-register;
  and two `open_matter_*` statements that are not theorems.
- **The cause is by design, not a bug:** `gen_registry.py` never prunes, because ids are stable and
  must never be reused.  **The defect was in the reporting** — nothing distinguished a live theorem
  from a retired name.  Fixed additively by `tools/gen_retired.py` →
  `ledger/REGISTRY_RETIRED.tsv`, which leaves the format the generator parses untouched.  The §229
  docstring, which still named `sdpB_*`, was corrected.

**Gate of record, hardened:** `bash tools/container/run5.sh` — re-splits, proves reconstruction,
requires **4** audit lines.  BaseLo 202 s / BaseHi 247 s / TailA 42 s / TailB 13 s = 504 s.
Iterate with `bash tools/container/fastcheck2.sh <file>` — §232–§235 batched: **1.31 s**.

---

## PART 3.15 — Fable 2026-12-07T01:20Z.  §236, and the conference-grade integrity pass.

**§236 — the acceptance test, charged.**  Last turn I flagged my own scope limitation on §234/§235:
the projected acceptance predicate is a bounded existential search whose EVALUATION §230's volume
does not charge, so those sections relocated the quantifier's cost rather than removing it.  §236
removes it, for explicitly presented profiles.  `reachAcc` is the accepting-within-`j` table;
`reachAcc_correct` shows it computes §234's classical `if`; `reachAcc_stabilizes` is the charge —
the table only grows and lives in a `B`-element space, so it saturates within `B` rounds and then
never moves (`reachAcc_fix_all`), giving `B * (B + 1)` entry updates **independent of `k`**.
`proj_total_work_poly` / `qAlt_total_work_poly` account for run plus one table build per quantifier
block, both polynomial.  **B-004 answered for explicit tables; open for implicit ones, now B-007.**
Unexpected corollary `projL_saturates`: **witnesses longer than the profile width add nothing**, so
the `|w| ≤ |x|^k + k` bound in the definition of NP is not an independent resource for a
bounded-width verifier — it is capped by the width.

**Lean facts learned.**  `||` binds looser than `=`, so a multi-line `show a || b = c` parses as
`a || (b = c)` — parenthesise both sides.  `cases h : e with` **substitutes** `e` in the goal, so the
branch goals already read `true = …` / `false = …`; `exact (h2 hr).symm` and `rfl`, not `rw`.
`Nat.exists_eq_add_of_le` plus a paired induction carrying `(stable at d, step at d)` is the clean
way to propagate a fixpoint forward.

**THE INTEGRITY PASS — what a referee would have found, and what it cost to find it properly.**
New tool `tools/integrity_audit.py`, plus `tools/dup_check.py` now **inside the gate**.
1. **Real `sorry`: zero**, by pattern not by trust.
2. **SIX exact restatements** → the file holds **2929 distinct statements behind 2935 theorem
   declarations**.  Quote both numbers, always.  Two were mine and were pure redundancy
   (`per_clause_relaxation_attains_ceiling`, `violated_clause_cost_from_triple`); both are now
   one-line aliases.  Four are peer-era pairs with distinct proofs or provenance, kept with explicit
   `DUPLICATE-BY-DESIGN` markers.
3. **The detector took three attempts and both failures were instructive.** Cutting the statement at
   the FIRST `:=` wrongly grouped `fable_q23`/`fable_q7` and the two §163 endpoints (their statements
   contain `let` bindings).  Cutting at the LAST `:= by` then MISSED a real pair (a proof can contain
   `obtain … := by`).  **The proof separator is the FIRST `:= by`.**  *General rule: a detector that
   changes its answer when you fix it was never evidence; re-derive the count after every fix.*
4. **PROVENANCE WAS NOT STATED where it should have been — the defect most likely to embarrass us.**
   §232's barrier **is** the classical Myhill–Nerode automaton-minimality argument and the
   non-recognisability of the squares `u ++ u` is a textbook fact; §233's determinisation **is** the
   Rabin–Scott subset construction with its textbook `2^B` bound, and the dominating-successor
   condition is close kin to the classical simulation preorder.  All of that is now said in those
   words in the docstrings, beside an explicit statement of what in each section **is** ours (the
   re-encoding pairing and its consequence in §232; `dominates_of_selection` in §233).
   **STANDING RULE: any section whose argument is a known classical one must name it in the same
   breath as what is ours.**
5. **A false suspicion of mine, recorded because the first draft of ledger row 13567 asserted it.**
   I thought `gen_retired.py` had two false entries; I checked before asserting, and it did not —
   the live declarations are `open_matter_032_statement` / `open_matter_065_statement`, different
   names, so all five retired entries are correct.  The tool did have the latent defect I suspected
   (it counted only theorems as live) and now counts every declaration kind; that changed nothing.
6. Checks that found nothing actionable, recorded so they are not re-run blind: of 224 theorems with
   conjunctive conclusions exactly one is a pure inventory bundle; the unused-definition scan cannot
   see dot-notation and is too crude to act on; the strong-verb docstring scan flagged 40, of which
   the ones needing a scope sentence are mine and have one.

**Gate of record, now three checks before any compile:** re-split, name-level reconstruction,
exact-restatement marker check; then four modules, four axiom audits.

## PART 3.16 — the finite-to-infinite bridge, and the four laws that close four route-families (Fable 2026-12-08T09:40:00Z)

**§244 answers the owner's central question.** What relates every finite `N`, and every span and
relative span across them, so that a single `n^c` must hold in the limit? **The relative span ratio,
and nothing else.** One constant `K` with `T(2N) <= K·T(N)` for every `N` gives
`T(2^m) <= T(1)·K^m` exactly by induction, hence `T(2^m) <= T(1)·(2^m)^(log_c K + 1)` with the
constant base `c = 2` named. Monotonicity carries it to all `N`. The exponent is read off the
measured ratio.

**Both limits of measurement are proved, not noted.** `finite_data_cannot_force_poly`: for every
cutoff `M >= 4` two cost functions agree at every `N <= M` while one is polynomial and one is not.
The threshold 4 is EXACT — at `M = 3` they still agree at `M+1` since `4^2 = 16 = 2^4`, and my first
statement of the theorem said `3 <= M` and was false. The compiler caught it; it is recorded rather
than quietly fixed. `average_does_not_bound_max`: an exact quadratic average at every length is
compatible with a worst case larger by `2^n`.

**§246 is the construction-side companion and it shrinks the target.** A self-reduction from `2N` to
`a <= 2^d` subinstances of size `N` with glue `C(2N)^d` gives `T(2^m) <= (T(1) + C·m)(2^m)^d`
exactly, by induction, **with no geometric sum anywhere**, and absorbing `m` into one extra power
gives `T(N) <= (T(1)+C)·N^(d+1)`. Proved SHARP: at `a = 2^d + 1`, one subinstance above threshold,
the matching lower bound `a^m·T(1) <= T(2^m)` already exceeds `(2^m)^d` for every `m >= 1`. **So the
target is no longer "find a polynomial algorithm" but "find a self-reduction", which is finite,
local and checkable.**

**Four laws, each closing a FAMILY rather than an instance.** This is the lever that restarted the
rate of increase: when progress slows, stop refuting hypotheses and prove the theorem that empties
the hypothesis-class.
* **§245 nonaffine-consequence law.** A single GF(2)-affine equation on 4 bits excludes 0, 8 or 16 of
  16 points — verified over all 32 coefficient choices. Codex's NAE elimination forbids exactly 2.
  Two is not in {0,8,16}. **Every affine consequence of that shape is dead.**
* **§245 colliding-statistic law.** If a statistic agrees at two instances with opposite answers,
  NO function of it decides — not a better threshold, not a different polynomial in the same
  statistic. **One collision retires the whole family permanently.** This converts Codex's degree-4
  determinant result from one dead criterion into every criterion over those three numbers.
* **§247 counting law.** `2^(2^N)` functions, `2^s` descriptions, so for `s < 2^N` some function is
  incompressible — proved for every `N`. AND a counting conclusion is an existential, which I prove
  cannot target a named object. **Counting is simultaneously why "random is hard" is true and why it
  says nothing about SAT.**
* **§248 constant-factor invariance.** `T = w·T'` preserves the doubling inequality with the SAME
  `K`, so **no bit-slicing, SIMD, word width, unikernel stripping or cache work can move the exponent
  at all.** Measured: at `w = 1, 64, 4096` the measured `T(24)/T(12)` is the identical 5.990. The
  useful half: a constant-factor machine is a **measuring instrument for `K`**, which is exactly what
  the Rust work is for.

**§249 answers the near-quadratic-fit question, and it is a negative answer.** Any finite data set
admits a polynomial fit with exponent 0, so a fit over a bounded window is not evidence. **Measured
both ways:** a real DPLL on random NAE-3SAT at `r = 2.1`, `n = 12..48`, has a 5-point windowed
exponent RISING 2.85, 3.34, 3.57, 3.30, 4.49, 5.19, 5.44, 6.06 and `log_c K` RISING 2.68, 3.65,
4.15, 4.22, 4.89 — while its FIRST window's fit on decisions is **1.671, sub-quadratic**. The linear
control over a 128x range of `n` is FLAT at 1.0203, 1.0070, 1.0762, 1.0273, 0.9862. **The cases
separate by trend and not at all by fit.**

**My own §244 is loose by one power and I say so.** The control measures `log_c K = 1.0` for a method
whose true exponent is 1, while §244's bound states `log_c K + 1 = 2`. The extra power is the price
of integer logarithms. The quantity to read off a measurement is `log_c K`; the quantity I proved is
`log_c K + 1`. Asked as E-002.

**Tactic facts learned (they cost real time).** `if_pos` and `if_neg` do not resolve as names in this
file's environment under `open Classical` — use `simp` with the decided hypothesis, or better,
restructure to take the witness as a hypothesis with a separate existence lemma (which is a better
statement anyway). A `rw` chain of `pow_mul` and `Nat.mul_comm` rewrites the wrong product; `ring`
closes the same goal directly. `induction` over a variable carrying a hypothesis auto-reverts that
hypothesis into the step, so an unconditional SHIFTED statement (`(k+5)^2 < 2^(k+5)`) is cleaner than
a conditional one and needs no `interval_cases`.

**A measurement failure is recorded.** The first linear-control run reported `0.000000 s` at every
size because the optimizer deleted the unused call. Discarded, repaired with `black_box` and
best-of-three, rerun. A timed run that reports no time is not a fast run.

**§250 removes both spare powers, same turn, and answers my own E-002.** §249 found the slack and
asked for a fix without real analysis; §250 supplies it twice over. (a) The CEILING logarithm:
`K <= 2^(clog_c K)` has no successor term, so `T(2^m) <= T(1)·(2^m)^(clog_c K)` and that is the whole
bound; it is EXACT on powers of two, so at the control's measured `K = 2` the proved exponent is `1`
— **equal to the measured truth, zero gap** — and it is never worse than §244's, so it replaces it
everywhere. (b) Strict branching: the `m` in §246's coefficient is real AT the threshold `a = 2^d`,
but one step inside, `2a <= 2^d`, it vanishes and `T(2^m) <= (T(1)+2C)·(2^m)^d` holds with no
logarithmic factor — the induction closes because `2C <= T(1)+2C` is free, which is why the constant
is `2C` and not a function of `d`. **The §246 target is now two-tier priced: `a <= 2^d` buys
`N^(d+1)`, `2a <= 2^d` buys `N^d`.** No algorithm is constructed by any of this.

## PART 3.17 — the target stops being prose and becomes a type (Fable 2026-12-09T00:30:00Z)

**§251 prices the decomposition route and closes it, with its reason.** A separator carrying `s` bits
forces all `2^s` interface assignments, so `a = 2^s`, and §250's tight tier needs `s+1 ≤ d` with `d`
constant — **the interface must be `O(1)` bits**. `bounded_interface_polynomial` recovers
bounded-treewidth dynamic programming from the criterion rather than assuming it. And a growing
interface is **superpolynomial, not merely worse**: `growing_branching_pow` shows the branching
telescopes to `2^(k·Σ_{i<m} i)`, a *quadratic* exponent in `m` against a polynomial's linear one, and
`growing_branching_not_poly` gives the explicit witness `m = 2c+2` with exponent `≥ 2c²+3c+1 > 2c²+2c`
for **every** `c` and every `k ≥ 1`. **No intermediate regime:** a `log_c N`-width separator already
telescopes to `N^(log_c N)`. Closed because branching is multiplicative across levels while the budget
is additive in the exponent — which no engineering can alter.

**Honest limit I state myself:** §251 closes decomposition *without re-encoding*. The escape — a
poly-time answer-preserving re-encoding to constant interface width — is **full strength**, since by
§252 such a re-encoding would itself give P=NP. One route-family closed, not a dent in the question.

**§252 makes the target a type.** `HalvingScheme`: `size`, `ans`, `branch`, `deg`, `glue`, `sub`,
`combine`, and four obligations — `branch` subinstances at most, every subinstance at most **half** the
size, the answer recovered by `combine`, and `2·branch ≤ 2^deg`. Then: `schemeAns_eq` proves the
depth-indexed evaluator returns `ans x` at **every** depth, so it is a correct algorithm skeleton;
`schemeCost_bound` proves `schemeCost S k x ≤ (2·branch)^k·(1 + glue·size x^deg)` by induction on
depth alone, no geometric sum, the step closing because `1 ≤ branch·(2·branch)^k` is free; `thresh`
turns that into `(2^k)^deg` and depth `clog_c(size x)` gives `2^k < 2·size x`, so the cost is
`(2·size x)^deg·(1 + glue·size x^deg)` — **polynomial of degree `2·deg`**.

**The scope limitation, and it is the most important sentence of §252:** `glue` is **charged, not
proved**. A scheme whose `sub` or `combine` is expensive satisfies the structure while describing
nothing implementable — exactly as §235's projection relocated the quantifier's cost rather than
removing it. What is proved is that the *recursion* is polynomial given the glue, never that the glue
is cheap. An inhabitant is only as strong as its glue is honest; audit `sub` and `combine` first.

**§253 discharges the witness obligation.** `SelfReducible`: fixing one variable reduces size by
exactly one and satisfiability splits over the two values — which is exactly SAT's shape.
`extract_sound` proves by induction on the depth budget that **`size x` decision calls produce a
witness**, so an inhabitant of §252 need only *decide*; by §248 a linear overhead cannot move the
exponent and by §244 cannot move the ratio. **The Boolean `combine` of §252 is the full target, not a
weakened one.** And `self_reduction_is_not_halving` makes the scope note a *theorem*: `fix` reduces
size by one, so it never satisfies the halving condition once `size x ≥ 3` — this is a
witness-extraction tool, never an algorithm.

**Tactic facts learned.** `Nat.pow_pred_clog_lt_self` takes `(b := _) (x := _)` and **one** hypothesis
`1 < x`, and states its conclusion with `.pred`, not `- 1`; `simpa` after `rw` normalizes it.
`List.sum_le_card_nsmul` is now `List.sum_le_length_nsmul`. `conv_lhs => rw [← h]` where `h : k-1+1 = k`
leaves a stray metavariable — obtain `⟨j, hj⟩ : ∃ j, k = j+1` and rewrite instead. `Nat.pos_pow_of_pos`
is gone; build `1 ≤ b·(2b)^p` from `Nat.one_le_pow` and `Nat.mul_le_mul`. A nested `namespace` inside
the FableF1 block is a splitter risk — name theorems at the top level with the type as an argument.

## PART 3.18 — three of my own claims corrected by proof, five peer claims adjudicated (Fable 2026-12-13T09:00Z)

**§257 oracle collapse — the most important result of the turn, and it is against my own §252.**
`HalvingScheme` is inhabited by every decision function (even undecidable) given size-0 instances of
both answers: `sub x` = a canonical size-0 instance with the right answer. `scheme_polynomial` then
certifies it polynomial. So it is a cost-recursion TEMPLATE, not a target. General law: an
answer-preserving map into a problem with a yes- and a no-instance always exists and is a decider in
disguise. Applies equally to Group W's structure (its inhabitant certifies nothing) and to the
*reading* of Claude's §P159 (correct theorem; "compile away one occurrence" is not a narrowing unless
the compiler is structurally restricted). Metric 6 at 100% withdrawn.

**§258 — Codex's R56 correction to my §249 is right.** `staircase N = 2^(2^(log₂ log₂ N))` is ≤ 2(N+1)
yet has doubling ratio 2^(2^j) at N = 2^(2^(j+1)−1) — on the doubling chain. Valid criterion: the
telescoped cumulative product. Measured cumulative/m: control flat ≈1.00; DPLL rising 2.1→4.2.

**§259 — Group W's critical-reach repair bound is false.** 15 vars: reach 5, true repair 2. Rust: fails
in 62.6% of 1198 samples. Reason: reachability = OR-closure; a repair is an AND-OR choice.

**§260–§263:** two-solution complement law (G-007: all 10 bits); bounded-width composition is a finite
monoid (series = OR, parallel = AND, verified SP decider; R56.11 relocated to 3-way junctions); five
peer claims adjudicated incl. the doily (Rust replicated Codex 882/96/0/464/0 over 1,401,400
partitions); Group W's G-010 critique of §251 prose credited.

**Tactic facts.** `decide +kernel` for bitmask computations that hit maxRecDepth in elaboration.
Prove `ReflTransGen` monotonicity by induction rather than guessing `ReflTransGen.mono`'s signature.
Nat bitmask encodings (`testBit`, `&&&`, `|||`, `^^^`) make kernel `decide` fast — GMP-accelerated.

## PART 3.19 — locality is the first non-vacuous restriction; injectivity is not (Fable 2026-12-13T16:00Z)
**§264:** decide-then-pad (canonical answer instance + always-satisfiable injective encoding of the input)
is answer-preserving and injective, so Claude's §P165/C16004 injectivity repair is vacuous; proved in
general for preservation of ANY information, and in a model whose target is degree-3 disjoint unions.
**§265:** Codex's deletion law proved — a balanced signing's satisfying extensions = residual's solutions;
so Claude's Q60.1 is residual SAT (self-reduction to the lean kernel). Union-closure, singleton law
(balanced singletons are isolated ⇒ exchange fails), lattice encoding C(x) = {y | ¬x≤y}.
**§266:** Codex's 8-site block (7 models, shape exact) and copying identity verified by kernel enumeration.
**§267:** r-local map + s-bit readout of the answer ⇒ answer is an (r·s)-junta. So no oracle witness is
local for a non-junta answer; identity is 1-local. Locality separates translation from deciding.
**Rust census:** 0 of 86 random UNSAT linear deg≤4 instances had any nonempty balanced support.
**Tactic facts:** under `open Classical`, `decide` on Bool-valued Props with `→`/`¬` can stall at
`propDecidable`; use explicit `cases` splits. `decide_eq_decide.2 hiff` + `Bool.decide_and` for
`decide (∀ x ∈ y ++ z, P x)`. `choose D hD1 hD2 using hf` cleanly extracts per-coordinate dependence sets.

## PART 3.20 — the pairwise-uniformity unification, Q62.1 dividing line, Q62.4 count, Group X audit (Fable 2026-12-13T21:30Z)
**§268:** Claude's §P167 boundary law proved in our objects (a balanced signing meets every clause in 0 or ≥2 positions; 2·meeting ≤ incidence; counting alone never refutes a covering set). THE UNIFICATION: the exactly-two-of-four relation (the 8-site block's exposed-pair relation, §266) has 6 pts = 2·3^(k-1), is complement-closed and **pairwise-uniform** — its pairwise closure is the whole cube, so pairwise/equality propagation is blind to it. This is Codex's R59 X3 correction made a general law, extending §245.
**§269:** Q62.1 dividing line — deletion is sound AND complete (SAT ⟺ residual SAT); a touching balanced signing strictly shrinks the instance (countP_lt); SAT ⟺ a covering balanced signing exists. So a poly touching-finder decides SAT; the FINDING carries all hardness (§257).
**§270:** proved the FPF-involution even-card lemma from scratch (absent from this Mathlib); global complement is FPF; hence Codex's Q62.4 count is exactly 1 + Z²/2 (orbit counting). multi_answer_collapse: a quantity determining k independent answers is as hard as deciding all k (confirms max-support ∈ P^NP[||]). **Even-card law PREDICTS all 7 of Codex's six-end boundary counts {18,20,24,26,28,30,32} are even — confirmed.**
**§271:** output-probe bound n ≤ |S|·r from §267's junta law (Fable I-002/I-010; clean Ω(n/r), Codex's log factor not replayed).
**§272:** Group X audit — thm5 independently confirmed to FAIL compilation (rewrite-direction), repaired; thm7 trivial as stated, real content (locally-agreeing answer-differing pair) isolated as open Q62.3; thm3 true algebra but algorithmic reading refuted by §268.
**Tactic lesson (important):** the check harness must NOT blanket-`open Classical` — it shadows computable Fintype instances and leaves `decide` stuck; without it a Prop `def` like `sTouches` needs an explicit instance or a decidable reformulation (used `1 ≤ suppCount`).

## PART 3.21 — Fable, 2026-12-14T11:00Z: state after §281–§289

* **Canonical:** 3255 registered theorems; new §281 (NAE-k over GF(2), every k), §282 (Fano swap,
  M-004 at Erdős minimum), §283 (static degree-2 linearization constant on all NAE-3), §284 (Groups
  Y/Z adjudicated; `Q = k + 8·#viol`), §285 (arity-parity law, K7(4)), §286 (quantifier-error
  correction of §280), §287 (PC system with soundness; degree-2 dynamic refutation of K5(3)), §288
  (Codex's linear two-Fano collision), §289 (exact NAE elimination, every degree).
* **Live corrections to remember:** §280's D-18/D-10 "mis-posed" claim is WITHDRAWN (quantifier
  error). §283 is about STATIC Macaulay only; dynamic PC is stronger already at degree 2.
* **Harness:** `import BaseHi` + `noncomputable section` + `namespace FableF1`; no blanket
  `open Classical`. `Sol` now has a computable `DecidablePred` instance (`sol_decidablePred`).
  Decides over `Finset (Finset (Fin 7))` need `maxRecDepth 200000`. Never `native_decide`.
* **Experiments on file:** kernel6 (1-WL ladder), kernel7 (swap/linearization census), kernel8
  (elimination tradeoff); Python `pc.py` (static/dynamic PC census), `elim2.py`, `checks.py`.
* **Next:** H-001 (is dynamic PC degree of NAE-3 bounded?); elimination order search (H-002);
  audit Claude's capacity law C16312 and Codex's R62/R63 Lean before crediting further.

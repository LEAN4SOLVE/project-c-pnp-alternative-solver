# Sheet 008 verification and the affine counting route

The submitted Rust program compiles on Rust 1.96.0. Its original run prints a PASS message and then aborts at R-06. The corrected program produced 24 satisfying assignments and six affine contradictions. Independent reconstruction of the inputs and Lean replay cover every recorded size from 16 through 512. The attachment and its Rust block are preserved byte for byte. [Sheet](../preserved/ASI_NP_Sheet_008.md) · [Original Rust](../preserved/extracted/ASI_NP_Sheet_008.block1.original.rs) · [Corrected Rust](../rust/project_c_empirical_monolith.rs)

## Rust suite and later proofs

The follow-up rebuilds every saved Rust entry point, exercises three new sources, and relates the measurements to their Lean hypotheses. It also answers the Sheet 007 resolution-simulation question and gives exact counts for every finite connected graph charge system. [Rust results, proofs and raw evidence](SHEET008_RUST_RESULTS.md)

## What the seven gates establish

| Gate | Result and remaining scope |
|---|---|
| R-01 · Two bases and Gibbs weights | The corrected runner evaluates all 18 base pairs. Its largest Gibbs or normalization error was below $10^{-15}$. For equal clause energies the tropical defect at $b=m^8$ equals $1/8$ exactly. The sheet’s strict upper bound fails there. |
| R-02 · Rounding | The all-formula proof follows the Rust convention that zero rounds to positive. Of 5,832 finite sign/grid combinations, 3,896 met the strict threshold and every one decoded. Repeating a clause gives a passing example with total energy above one. A first-hitting-time guarantee for the dynamics remains open. |
| R-03 · Hessian and torus | The corrected program derives the diagonal trace and mixed coefficient from actual energies. At the complementary pair the trace is zero and the mixed coefficient is $1/4$. The opposite-sign step descends and the same-sign step ascends. It also checks a toroidal perturbation of a violated corner. The original calibration uses a hard-coded Hessian entry. Constructing a successful kick for arbitrary inputs still needs an algorithm and cost bound. |
| R-04 · CRT and zero spacings | The 15-prime product fits in a 64-bit word. All 1,024 CRT reconstructions passed. The rounded table supplies 31 positive gaps with a minimum of 1.21929019. The existing prime-log flow theorem has explicit frequency hypotheses. These experiments give neither GUE statistics for the zeros nor recurrence guarantees for the full solver. |
| R-05 · Lifted residuals | All 16 extreme sign combinations of the four direct residuals give absolute error at most $1/4$, with equality attained. The runner constructs three independent directions in dimension three. The $\mu=2$ stationary bound has hypotheses. The submitted calibration assigns the claimed bounds to variables without computing an optimizer or a general saddle trajectory. |
| R-06 · Diophantine check | $19\cdot137^2+2310\cdot421=1329121$. The complete nonnegative solutions are $(17,573),(137,421),(193,269)$. The sample filters with the five prime factors of 2,310. All 262 nonroots fail this example's filter. On a different coprime instance one of two nonroots survives all 15 primes. The sum-of-squares zero test still works when the displayed polynomial has degree six. |
| R-07 · Solver and receipts | With only the failing R-06 assertion changed to accept the actual last root, the submitted program reaches the 64-variable NAE test and aborts again. A separate two-variable seed-2 input shows a returned assignment violating a supplied XOR. The repaired runner verifies the original CNF and every supplied parity before accepting a witness. It recognizes inconsistent XORs and treats an exhausted walk as unknown. |

The seven gate rows explicitly cite 42 distinct theorems from six twenty-theorem families. All 120 family members are in the canonical source. The sheet contains three tagged occurrences of two claims and three Lean theorem templates inside Rust strings. The corrected generator also emits a fourth theorem for the original five XORs. The 25 BSD synergy proofs, archived build, 74-conversation provenance, and 50-class prediction statistics have no independent supporting artifact in this checkout. [Source index](SHEET008_SOURCE_INDEX.json) · [Ledger](SHEET008_REVIEW.tsv) · [Individual assertions](SHEET008_SUBCLAIMS.tsv) · [Verbatim tags](claims_verbatim_008.tsv)

## Benchmarks

Every family ran at 16, 32, 64, 128, 256 and 512 variables. The source random generator plants a satisfying assignment. The added F2 benchmark encodes an actual three-variable parity chain as four clauses per row. Its extraction verifies every forbidden sign pattern before deriving an equation. The F4 benchmark has three incompatible side equations and zero CNF clauses. A linear contradiction certifies all six outcomes. No timeout certificate is used.

| Family | Checked result | Observation at 512 variables |
|---|---|---|
| F1 planted 3-SAT | 6 SAT | 2,184 clauses, 3,029 affine walk moves |
| Source F1+F2 mixed | 6 SAT | 2,184 clauses, 170 extra XORs, 843 moves |
| F2 XOR chain in CNF | 6 SAT | 2,040 clauses, recovered parity rank 510, zero walk moves |
| F3 antipodal NAE | 6 SAT | 1,024 clauses, base assignment passes |
| F4 contradictory XOR core | 6 UNSAT | Rank two before contradiction |

The walk-move column excludes extraction, Gaussian elimination and output verification. The recorded two-size slopes use actual move counts at consecutive sizes. A zero denominator or numerator gives an undefined logarithm. A single seed per size does not estimate the population success rate or an asymptotic exponent. [Runs](sheet008/runs.tsv) · [Witnesses](sheet008/witnesses.tsv) · [Secants](sheet008/growth.tsv) · [All 30 Lean receipts](sheet008/BenchmarkReceipts.lean)

## Exact counting and a polynomial sufficient certificate

A violated clause fixes all three of its literal slots. On an affine Boolean space its failure set is an affine intersection whose size is zero or $2^{n-r}$, with $r$ the rank of the stacked parity equations. This applies with repeated variables, contradictory pins and an empty residual formula.

Sections 165–167 accumulate signed coefficients for intersections. Processing a failure set $D$ retains each old term $(F,w)$ and adds $(F\cap D,-w)$. Equal intersections share a key. Lean proves that the resulting sum at each assignment is its satisfaction indicator, so summing coefficient times volume counts every model exactly. Reducing modulo $2^{n+1}$ retains the exact answer even when the answer is $2^n$. A zero count on the full cube certifies the clause-region cover of every point of the spin box from §155.

The Rust implementation uses reduced row-echelon form for canonical keys. An exact pass costs polynomial bit work per retained key and input clause. It admits a caller-supplied key budget and reports unknown if that budget is exceeded. The executable comparisons include 360 exhaustive small mixed instances and seven machine-word boundary sizes. The construction still needs a worst-case polynomial bound or another way to handle expensive residuals. Independent single-literal failures already have $2^n$ distinct intersections in the unfactored construction.

Two operations reduce that expense. Disconnected constraint components multiply their counts, and fixing a separator bit adds two disjoint child counts. Rust counted 512 independent unit clauses with at most two keys per component. For the connected family $(u\lor v\lor x_i)_{i=1}^r$, the closed form is $3\cdot 2^r+1$. Fixing $u,v$ gives four branches for every $r$. At $r=512$ the implementation obtained that exact 514-variable count with the same two-key budget per component. A separate pure CNF test counted zero models for four pigeons in three holes, with 2,281 retained keys at peak. Removing the fourth pigeon’s positive clause gave six models. A 510-variable test on 170 independent triples gave the exact multiword count $7^{170}$. The general algorithm does polynomial work on inputs supplied with $O(\log(n+m))$ separator bits and polynomially bounded residual key counts.

A second route can certify SAT without computing the exact count. Let $D_j$ be a failed-clause set. Give each $j$ an earlier parent $p(j)$, or use the empty set if there is none. Every failing assignment belongs to the charge $D_j\setminus D_{p(j)}$ at its first failure. For any affine base $B$, the number of solutions is at least

$$
 |B|-\sum_j\bigl(|B\cap D_j|-|B\cap D_j\cap D_{p(j)}|\bigr).
$$

Only single and pair intersections are needed. Choosing a parent of largest overlap takes polynomially many rank computations. Keeping the parents fixed makes the lower bound additive when a bit is fixed. If the initial bound is positive, selecting a positive child at each bit constructs a verified witness in polynomial bit time. For twelve clauses sharing two literals the ordinary union bound charges $12/8$ of the cube, while the pair calculation certifies that at least $3/16$ of all assignments satisfy the instance. A nonpositive bound is inconclusive. [Implementation](../rust/sheet008_affine.rs)

The zero-count identity also applies to a selected clause subfamily. Coupled with Fable’s concurrent §164, it proves that a zero-count certificate for a deletion-minimal unsatisfiable formula must use every clause. The five-variable NAE formula in Fable’s parity obstruction has an exact zero signed count. Deleting any one of its twenty clauses leaves exactly one satisfying assignment. [Concrete core replay](sheet008/NAECoreReceipt.lean)

The construction target for arbitrary 3-SAT is now explicit for this route. A uniform polynomial-time procedure would have to handle every residual on which the pair bound is inconclusive and separator-conditioned exact counting exceeds its budget. One sufficient result would be a method that finds polynomially many disjoint restrictions of polynomial counting cost covering every input, with polynomial total verification cost. The constructions above prove this for stated subclasses. The general bound is open. JQ98 asks for a decision procedure with early stopping on a certified witness and an exhaustively verified zero count on the negative side. This avoids requiring exact counts on every satisfiable input. [Question register](QUESTIONS_CODEX_JQ93_ONWARD.md)

## Reproduction

From the repository root, use Rust 1.96.0 for the runner. The path argument selects the directory for generated receipts and experimental data. The two Python checks independently validate the source inventory and reconstruct all benchmark inputs. The standalone receipt files import Lean core and can be checked with either toolchain used in this review.

```sh
rustc --edition=2021 -O rust/project_c_empirical_monolith.rs -o /tmp/sheet008
/tmp/sheet008 /tmp/sheet008-results
python3 -I tools/check_sheet008.py
python3 -I tools/replay_sheet008.py
lean ledger/sheet008/EmpiricalPNPReceipts.lean
lean ledger/sheet008/BenchmarkReceipts.lean
(cd lean && lake build ProjectC && lake env lean ../ledger/sheet008/NAECoreReceipt.lean)
```

The native runs used x86-64 Linux. The final source also cross-compiles for the requested x86_64-pc-windows-gnu target. The local Wine runtime terminated during startup with an allocator error. A successful Windows execution remains unverified. [Verification receipt](sheet008/VERIFICATION.md)

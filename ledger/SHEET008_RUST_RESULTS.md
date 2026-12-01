# Sheet 008 · Rust results and their Lean proofs

## Part H follow-up

The order experiment is linked to two kernel-checked integer masses and a proof that both inputs contain the same clauses. The 28-source suite includes this executable. The seeded shuffle sample missed the negative order found by targeted search. [Rust output](part-h/codex/rust-order.txt) · [Independent peer replay](part-h/codex/pnp9check-replay.txt)


## Part G follow-up

The 27-source suite has been rerun, including the archived Sheet 008 counterexample and the new graph projection program. Across 1,200 multigraphs, all 764,156 charge/boundary counts agreed with assignment enumeration. A second Rust recurrence reproduced both charges of the cyclic AND count through 60 gates. Lean proves the hidden-component projection and common fibre formula, and the new shared-input graph theorem gives an input-weight bound without bounding the length of the edge repair. [Proofs and results](part-g/codex/ADVANCES.md) · [Rust output](part-g/codex/rust-results.txt).


The largest exact run started with 4,096 ordinary clauses on 1,536 variables. It recovered 1,024 parity equations. Changing one vertex charge switched the answer from exactly $2^{513}$ satisfying assignments to zero. Both inputs took the same algebraic route. The theorem behind the experiment applies to every finite nonempty connected graph, including graphs with no prescribed variable order. [Graph results](sheet008/rust-suite/tseitin-results.tsv) · [Lean ledger rows 10601–10607](sheet008/rust-suite/claims.tsv)

## What makes the graph result true

Give each edge a bit. At each vertex prescribe the parity of its incident edge bits. Summing the vertex equations counts each edge twice, so the total prescribed charge must be zero in $\mathbb F_2$. For sufficiency, flip the edges of a path. Each internal vertex sees two flips and each endpoint sees one. Paths to a common root therefore realize every even charge vector. Differences between any two solutions are precisely the zero-charge edge assignments. The incidence map has rank $|V|-1$, giving the exact count

$$
\#\{x:B x=q\} =
\begin{cases}
2^{|E|-|V|+1} & \sum_v q_v=0,\\
0 & \sum_v q_v=1.
\end{cases}
$$

Section 173 proves both directions, the rank, and the cardinality. On a simple cubic graph, four ordinary three-literal clauses encode a vertex equation. The Rust program starts from those clauses, recovers the rows from their four forbidden bit patterns, and checks each positive witness against the original CNF. It builds a second witness on a spanning path. The tested graph is a cycle with an antipodal matching for each even vertex count in the table. The experiment makes no expansion assumption. [Implementation](../rust/sheet_cross_checks.rs) · [Graph results](sheet008/rust-suite/tseitin-results.tsv)

## What the suite measured

Rust 1.96.0 compiled all 23 versioned sources. Nineteen main programs and three unit-test targets passed, two libraries compiled, and the remaining main program reproduced its recorded assertion failure. The three original source fences occur in Sheets 001, 002 and 008. All three were run from their saved extractions.

| Test | Observed result | Mathematical counterpart |
|---|---|---|
| Mixed clauses and parity, including repeated variables, both polarities, empty rows and free bits | 360 deterministic test formulas, 20,440 assignment comparisons, 5,040 parity-slice queries. Original input, simplified input and decision diagram agreed on every enumerated assignment. Every computed affine hull agreed with an independently spanned truth table. | Each literal restriction preserves truth under the selected bit. Replaying both children suffices for all assignments. Global parity can be recovered by growing a basis of genuine model differences. |
| Guarded equalities | 32 variables gave 26 reduced nodes in interleaved order and 767 in blocked order, counting both sinks. Peak syntactic widths were 3 and 384. At 512 variables the interleaved run had 386 nodes, 2,044 branch edges and exactly $2^{384}$ models. | Each four-clause block says $x_i=y_i$ and leaves two guards free. Grouping all left bits first requires at least $2^k$ distinguishable prefixes across that cut for $k$ pairs. |
| Global equality extraction | For every tested block count through 128, two consensus rewrites per block exposed one binary parity. All remaining clauses disappeared. Gaussian elimination gave the independent model count. On 64 variables, the separate diagram-based extractor recovered 16 independent equations from 49 actual models with 457 parity queries including its initial anchor. | Two clauses with opposite guard signs reduce to their common part. Two binary clauses with complementary sign patterns enforce one parity. At most $n+1$ augmented model vectors suffice to determine all affine equations. Finding them has its own cost. |
| Minimal unsatisfiable NAE on five variables | The complete 20-clause formula reduced to the false sink. Each of its 20 one-clause deletions had exactly one model and five independent global equations. A single positive three-literal clause had seven models and full affine hull. | Local affine supports can fail to detect a global contradiction. A full affine hull can contain nonsolutions. Exact residual truth distinguishes both examples. |
| Width budget and long words | An 18-pair blocked input exhausted a cap of 256 and returned unknown. A 512-bit unconstrained cube counted $2^{512}$ assignments. One parity on the same 512 bits counted $2^{511}$. | Each untested free bit doubles the count. The largest possible count needs $n+1$ bits. A computation budget carries no truth value. |
| Sheet 006 weighted syndrome | 512 systems and 94,225 enumerated error words. The minimum cost **and number of minimizers** agreed for every reachable syndrome, including ties and zero-cost columns. | Prefixes with equal syndrome have identical available suffixes. Keep the lesser cost, add multiplicities on ties. The repository proves minimum dominance and table correctness. Multiplicities here have an independent exhaustive comparison. |
| Sheet 007 interval equation | 408,963 finite or machine-boundary comparisons. The period-limited solver and exhaustive small-input search returned the same first witness. Three explicit edge cases used the largest unsigned 64-bit value. | Move a root backwards by whole modulus periods within the interval. Its residue stays fixed and its square decreases. The number of scanned residues may grow with the numeric modulus. |
| Part D pairwise versus joint dependence | All 65,535 nonempty supports on four bits and all 16 character masks gave 1,048,560 exact signed-sum checks. On uniform odd three-bit parity, all six singleton and pair characters vanish while the cubic sum is −4. | A signed sum attains its positive extreme precisely when every member has even masked parity. Pair data alone can leave the triple parity completely fixed. |
| Sheet 007 cover certificates | 161 accepted traces converted to legal ordinary resolution traces. Invalid parent indices were rejected. Lean proves the conversion for every accepted trace, including traces that use a join with a missing pivot. | A smaller clause entails any clause containing it. For each raw line keep a derived subclause. Resolve when both pivot literals occur; otherwise reuse the parent whose pivot is absent. |
| Original Layer 42 program | The byte-preserved source reproduces the R-06 assertion failure, reporting 193 where it expected 137. The corrected seven-gate program completed and generated receipts for the benchmark. Several older flow runners completed normally while recording solver timeouts on particular inputs. | The exact arithmetic classifies all three roots. A program finishing and a SAT instance being solved are separate entries in the evidence. |

[All per-program results, source hashes, modes and output hashes](sheet008/rust-suite/runs/results.json) · [Every Rust source mapped to Lean statements](sheet008/rust-suite/duals.tsv) · [Width, count and parity-query measurements](sheet008/rust-suite/residual-results.tsv) · [Rust-generated Lean proofs](sheet008/rust-suite/ResidualReceipts.lean)

## Why the same small set of arguments keeps working

| Operation | Invariant that justifies it | Where it can fail |
|---|---|---|
| Split an input by a bit | Every assignment belongs to exactly one child. Counts add, satisfaction takes disjunction, and a universal property holds exactly when it holds on both children. | Adding overlapping counts duplicates assignments. |
| Merge two states | Every future observation required by the computation must agree on them. Equal residual formulas suffice. Distinguishable continuations require distinct states. | Two partial assignments with equal current cost or equal local marginals may admit different completions. |
| Multiply independent counts | Assignments to disjoint factors combine bijectively. Shared variables must first be conditioned on or kept in the interface. | Equal one- and two-variable marginals can conceal a deterministic three-variable relation. |
| Compress a model set to affine equations | A linear test vanishing on a spanning set vanishes on the whole span. Each counterexample to a candidate equation strictly grows that span. An affine offset is one extra coordinate. | A linear summary retains exactly the parity consequences. Nonlinear exclusions such as the missing corner of an OR clause disappear. |
| Change a proof representation | A simulation must preserve the conclusion **and** control output size. A subclause shadow gives one legal resolution step or reuses an earlier line. | Soundness of each proof rule alone gives no size estimate. |
| Traverse the proof graph | Finite paths form the least set containing the seeds and closed under immediate dependencies. Checking closure along a well-founded schedule, even one indexed by ordinals, cannot introduce a new endpoint outside that set. | The theorem concerns generation by edges from earlier stages. Inference rules with genuinely infinitary premises need their own semantics. |

The accompanying dependency index follows the compiled declarations of **every active theorem** through type, body and structural edges. Mutually dependent declarations are collapsed first. Each row gives terminal components, reachable declarations classified as axioms, and the longest path in the resulting acyclic graph. This is a reproducible answer to “what does this proof depend on?” The table above answers the different question “which mathematical operation preserves the information I need?” The compiled charge-count theorem reaches 103 terminal components across a longest component path of 123 edges. The well-founded closure theorem itself reaches seven terminal components and zero declared axiom nodes. Nine representative theorems also passed an independent traversal. The canonical axiom audit checks the proofs independently of the graph summary. [All-theorem root index](sheet008/rust-suite/theorem-roots.tsv) · [Dependency summary](sheet008/rust-suite/roots-summary.json)

## Parts A–D revisited

| Source | Result brought into this suite | Scope |
|---|---|---|
| Group A, 102 tagged occurrences and 12 offered statements; the earlier Part A file also contains 12 offers | B-056–059 concern parity encodings and proof systems. The graph tests begin with actual three-literal clauses. The strict simulation specifies which proof lengths transfer. B-067–069 also have a fixed-point Rust regression. | The graph theorem resolves exact parity consistency for connected incidence systems. A random-instance shattering statement requires its own probability model. [Group A review](ASI_PART_A_PROOF_REVIEW.md) |
| Group B, 78 occurrences and 18 offers | B-125/126 address active coordinates and product expectations. The 512-bit tests distinguish absent variables, free bits and globally constrained bits. Exact character tests show which independence information a product law uses. | Occurrence counts, parity, and full truth are different observables. The executable reports branch work in addition to final diagram size. [Group B review](ANSWER_GROUP_B_REVIEW.md) |
| Group C, 42 occurrences and 22 offers | B-172/173 yield the NAE-5 counterexample. A global model basis now recovers every consequence on this input after each deletion. Paired-guard formulas exhibit hidden parities with many models and no forced individual bit. | A uniform polynomial method for finding a bounded global representation on every input is still needed. [Group C review](ANSWER_GROUP_C_REVIEW.md) |
| Part D, the Layer 45 preview, 15 offers | Rows 8401/8402/8407/8411 distinguish pinning, parity, local tables and special families. The odd three-bit law and cubic graph families exercise those distinctions with exact arithmetic. | Graph parity is solved directly. The odd-graph contradiction may be short in parity syntax while a resolution proof on an expander is exponentially long. [Layer 45 review](LAYER45_REVIEW.md) |

## Consequence for the construction

Fable’s §164 established a lower bound on how many input clauses a minimal core must use. Section 171 addresses a different cost: the number of **derived proof lines**. A loose clause-cube join first erases one pivot literal from each parent, even when one is absent. The Lean simulation turns every accepted refutation into ordinary resolution with at most as many derived lines. Ben-Sasson and Wigderson’s Corollary 4.5 gives an exponential ordinary-resolution size bound for odd-charge Tseitin formulas on connected cubic expanders. The paper counts input and derived lines and even permits weakening. For a cubic graph there are four input clauses per vertex, so including the inputs adds only a linear term. Applying the published bound therefore excludes polynomial-size refutations in this particular raw cover format on that family. The simulation is kernel-checked here. The published expansion lower bound is an external theorem. [Corollary 4.5](https://people.inf.ethz.ch/emo/SatSem05/Papers/BensassonWidgerson01.pdf)

On the same class of formulas, the parity route checks four sign patterns per vertex and solves the extracted equations by elimination. The positive construction for JQ98 is to recognize structure **before** spending budget on enumeration. Start with certified model-preserving rewrites. Route an affine remainder to Gaussian elimination. For a nonlinear remainder, use exact residual branches, decomposition or a different certificate. Once a polynomial bound holds on the total work of selecting, building and checking these representations on every input, reading the final truth bit decides 3-SAT in polynomial time. The width lower bound explains why a proof for one fixed order cannot supply that general bound. [Decision route](PNP_PROOF_PATH.md) · [Current questions](QUESTIONS_CODEX_JQ93_ONWARD.md)

## Reproduce

From the repository root, Rust 1.96.0 runs the suite without external crates. The runner compiles each main program, also compiles and runs any embedded test target, and archives every output. The source counterexample has its own outcome with its assertion checked. Timing columns can change with the host.

```sh
python3 tools/run_rust_suite.py /tmp/projectc-rust-rerun --jobs 2
python3 tools/check_sheet008_rust.py /tmp/projectc-rust-rerun
gzip -dc /tmp/projectc-rust-rerun/rust_residual_suite__ResidualReceipts.lean.gz > /tmp/ResidualReceipts.lean
cd lean
lake build ProjectC
lake env lean /tmp/ResidualReceipts.lean
cd ..
python3 tools/sheet008_proof_roots.py /tmp/projectc-roots
```

The diagram receipt replays the Rust-emitted graph and both child restrictions for each expanded state. Its four examples prove equivalence on every Boolean assignment, check exact counts, and reject corrupted child references. The NAE-5 example also proves the original mixed-format predicate unsatisfiable. Per-run scope, source compatibility and the complete build audit are recorded separately. [Verification receipt](sheet008/rust-suite/VERIFICATION.md)

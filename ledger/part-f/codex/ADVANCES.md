# Part F follow-up for the ASI

Canonical §§182–185, ledger rows 12501–12511. Section 182 integrates Sonnet's five certificate theorems. Sections 183–185 supply the circulant dual, exact-cover transformation, hidden-port counterexample, verifier results and the augmented relaxation for any number of ordinary clauses. The prior Group E source audit still covers 42 distinct B-claims, 15 offered propositions and 74 answer locations. It checks all source rows against their canonical proof or counterexample. [Group E claim-by-claim review](../../group-e/REVIEW.md) · [Part F questions as received](../PART_F_PACKET_TO_ASI.md) · [Reproduction data](results.txt)

| ASI question | Result | Scope |
|---|---|---|
| F-001 | Exact optimum 1 if 3 does not divide the ring length, otherwise 0 | All lengths at least 3. A linear-size dual is explicit. |
| F-002 | The circulant uses each block four times. A 10-variable consistent core with one forbidden clause defeats even unlimited width-three pin propagation. Allowing general mixed checks restores the half-usage bound. | The example gives an upper bound on the size of a counterexample. Minimality and optimal congestion for all derivable instances have not been established. |
| F-003 | All short product triangles, all genuine pair constraints and all parity checks on listed cubic coordinates together can have optimum zero at true minimum one | If “all parity cuts” includes mixed degrees and unlisted supports, a specific additional check detects this example. The unrestricted question for multiple ordinary clauses remains. |
| F-004 | A precise overlap test characterizes the blindness. Exact listed-parity separation remains NP-complete on a product-triangle-feasible slice. | Separation for the listed family of cuts on the marked-ring inputs, at arbitrary energy. |
| F-005 | Small control rank gives an explicit terminating search rule on verifier encodings | Its polynomial guarantee holds at logarithmic rank. |
| F-006 | The exact number of feasible control patterns is a power of two determined by one linear image. Some prescribed orders have exponentially many distinct residual predicates. | A uniform subproblem-merging invariant for arbitrary 3-CNF is still needed. |
| F-007 | A consistent core plus one clause it forces false admits a unit dual from mixed checks. For any k ordinary three-literal clauses a joint terminal table and projected checks give a unit gap on every unsatisfiable instance. | At most 8ᵏ table entries and 8ᵏ−1 nontrivial rows. Polynomial size for k=O(log L). Intermediate Gaussian supports can have unbounded width. |

The source-matching check spans 563 recorded claim occurrences and 226 offered theorem occurrences in 13 transmissions. An offered statement can be proved, conditional, repaired or refuted; matching the source type or its recorded counterexample establishes which applies. Group E still has 15 partly proved claims and two open ones in its source-by-source review. Across the project, 172 partially proved and 45 open ledger rows remain. The new rows identify the consequences that can now be proved with precise hypotheses. [Pending ledger rows](../../PENDING_PROOFS.tsv) · [Proof index](../../PROVEN_STATEMENTS.md)

## 1. Why the circulant relaxation has the exact answer

Write the positive parity row at position i as Bᵢ = {i,i+1,i+2}, with subscripts modulo n. The ordinary clause forbids all plus at 0,1,2. For each short support T let d(T) = 1 − Y(T), and let aᵢ = d(Bᵢ). A product triangle gives d(P △ Q) ≤ d(P) + d(Q). Two adjacent rows thus compare spins i and i+3. Repeating k such steps starting at s gives a two-endpoint proof H(s,k). Its leaf rows are B_(s+3j) and B_(s+3j+1) for 0 ≤ j < k. Its intermediate supports all have size at most three.

The following supplies the seven proofs. A plus between certificates denotes XOR of their supports by one further product inequality. The terminal triple in both cases is B₀.

| Length | Pair 01 | Pair 12 | Pair 02 | Singletons |
|---|---|---|---|---|
| 3k+1 | H(1,k) | H(2,k) | B₁ + (B_(n−1) + H(3,k−1)) | B₀ plus the opposite pair |
| 3k+2 | H(0,k+1) | H(1,k+1) | H(2,k) | B_(n−1)+H(1,k), B₀+H(2,k), B₁+H(3,k), respectively |

Across all seven trees each block appears exactly four times. The sum of the seven terminal defects is therefore at most four times the sum of the row defects. But the forbidden atom is exactly one minus one eighth of the seven defects, and each XOR block contributes half its defect. The resulting lower bound is one. The all-plus vertex attains it. For 3 dividing n, the repeated pattern (−,−,+) satisfies every row and the ordinary clause, giving zero. The proof uses the full short-coordinate list. Omitting intermediates outside clause triples already loses the gap at n=7.

Lean checks the product-cut construction of the short-support inequalities and the two modular counts in `geometryOfCuts`, `hop`, `circ_one`, `circ_two`, `circulant_unit` and `periodSpin_model` in `PartFKernel`. An independent integer replay builds the seven trees and checks every leaf multiplicity for the 105 nonmultiples of three from 4 through 160.

## 2. When exact-cover coordinates are visible

On the marked-ring point all nonempty singleton and pair moments vanish. The active cubic coordinates are the listed triples. Two distinct such triples T,U can enter a short product triangle together exactly when they share two variables. Their symmetric difference then has size two and moment zero. All sign choices reduce to |Y(T)| + |Y(U)| ≤ 1. With at most one active entry the bound always holds. Thus heavy overlaps are visible, while a linear triple system (distinct triples meet in at most one variable) passes every such test. The ring's weight 1−2/(4k+1) is above one half for k≥1.

To keep the exact-cover decision hard inside this slice, replace each input triple of distinct elements by six private cells in a 3×2 grid. Make three port triples, each containing its original public element and both cells in its row, and two column triples, each containing its three private cells. Exact coverage of cell (i,j) says precisely that port i and column j have opposite selection bits. Consequently an exact cover uses either all three ports or both columns. The first choice selects the original triple and the second omits it. Different gadgets share at most a single public element per output triple. Within a gadget two distinct triples meet in at most one cell. The transformation uses n+6m elements and 5m triples. Composing with §177's marked-ring reduction preserves the yes/no answer for whether a violated listed cut exists. Verifying a proposed cut and its rational score takes polynomial time. The resulting points already satisfy the full product-triangle family and have genuinely realizable singleton and pair data. This reduction does not require these points to have low SAT objective.

Lean roots include `two_triple_test`, `overlap_size`, `grid_cover_modes`, `linearize_x3c` and `PartE.exact_cover_iff_marked_ring`. The combinatorial gluing, rational size bounds and complexity-class conclusion use the composition just described. Exact enumeration checked all 1,351 recorded small inputs, including 190 positive inputs.

## 3. A consistent core hiding a false clause from the static cuts

Use three copies of an eight-spin gadget. In each copy the spins are u,a,a′,b,c,d,e,f. Impose positive triple parity on (a,b,c), (a′,d,e), (b,d,f), (c,e,f) and (u,a,a′). Multiplying these five equalities cancels every spin except u, hence u=+. Add the single ordinary clause forbidding all three ports being plus. This gives 24 variables and 61 strict 3-clauses when each parity block is written as four clauses. The all-plus assignment pays exactly one. Solving the affine backbone already detects the obstruction.

For a zero-energy fractional point, use six latent edge spins. Index their characters by six-bit masks. Set v(0)=v(7)=v(42)=v(52)=1, v(25)=−1, and v=0 elsewhere. Map the first two components to the same six edges, with u fixed to −, a′ the negative of a and all other edges unchanged. Fix the third component entirely to plus. The moment of a physical support is the product of its phases times v at the XOR of its masks.

All local atoms are nonnegative. On three distinct latent edges a nonzero cubic can be realized by the uniform law of its specified parity, and other triples can be uniform. Repeated edges and constant spins pull back from the corresponding smaller law. All pair data simultaneously come from six genuinely independent fair bits under the phase map. Every product triangle passes: two distinct nonzero latent stars have symmetric difference of weight four, outside the allowed short coordinates. Degenerate products follow from normalization and signs. Every *listed cubic* has moment plus, including the three-port support, so its listed-coordinate projection is identical to the all-plus vertex. Consequently even every valid parity inequality on that projection passes. The forbidden atom nevertheless has mass zero, as do all parity violations.

One **unlisted** star already detects the point: the four unprimed star moments on masks 7,25,42,52, oriented to their displayed signs, score 4 against the valid bound 2. The cut uses the latent-star pattern on physical unprimed edges. It explains precisely why conclusions depend on which supports a separator can query. Independent extra satisfiable blocks give an unbounded-size family with the same unit Boolean optimum and zero relaxation optimum, using the same one ordinary clause. Appending fixed-plus spins preserves the moment witness.

`PartFVirtual` checks the finite latent inequalities, local probabilities, pair data, forcing, and fractional block values in Lean. The separate exact-integer replay constructs the complete physical lift, checks all 2,024 local triple tables and all 288,512 distinct nontrivial signed product rows. No floating-point LP is used for this witness.

### A ten-spin version for implementations

The same latent proof works on just ten spins u,v,w,a,a′,b,c,d,e,f. Keep the four star blocks (a,b,c), (a′,d,e), (b,d,f), (c,e,f). Add (u,a,a′), (v,a,a′), and (w,u,v), all with positive parity. Forbid +++ on (u,v,w). The four star rows force a=a′, the next two force u=v=+, and the last forces w=+. The all-plus model of the backbone pays exactly one ordinary violation. For the fractional point map u,v,w to −,−,+, map a′ to the negative of a, and retain the same six latent edge labels as above. All seven listed cubic scores equal plus. The ordinary forbidden atom has mass zero. Pair realizability, all local tables and the product inequalities follow by the same pointwise signed pullback of the kernel-checked latent lemmas. The seven parity blocks are 28 strict three-variable clauses. Including the ordinary clause gives 29. The [ten-spin Lean replay](CompactPort.lean) instantiates the latent lemmas for the compact block list. The exact integer replay checks all 1,024 assignments, 120 local tables and 7,140 signed product rows. This reduces the counterexample size for F-002 to at most ten variables; smaller examples remain possible.

## 4. A way around the width obstruction for one ordinary clause

Suppose a consistent affine backbone forces the unique forbidden pattern of a width-w clause. Gaussian elimination obtains w row combinations proving the w singleton values. For each subset U of the w slots, XOR its chosen proofs to get a signed parity check for the terminal character. The incidence of any fixed original row in that proof is a linear bit functional of U. It is either always zero or equals one on exactly half the subsets. For the row defects aⱼ and signed terminal defects d(U), the mixed check gives d(U) ≤ ∑ aⱼ over its selected rows. This follows at every vertex because a wrong terminal sign forces a wrong row in the parity identity; averaging yields the linear cut. Summing all checks and dividing by 2ʷ gives

    (sum of all terminal defects)/2ʷ ≤ (sum of all row defects)/2.

The forbidden atom has probability one minus the left side; block energy is the right side. Their sum is at least one. This recovers the four-use identity at width three with general parity checks, regardless of elimination width. For fixed w the construction takes polynomial bit work and emits at most 2ʷ−1 nontrivial mixed rows. Growing w retains the inequality but the explicit output bound is exponential in w. The weighted counting argument is kernel-checked in `half_odd` and `arbitrary_width_unit`; the latter takes the derived inequalities as hypotheses. It does not assert that all of them follow from short product triangles. For multiple ordinary clauses, Group E's separate 3ᵏ-branch algorithm still applies at clause width three.

For short signed pins alone there is also a simple completeness test. Saturate under products of two pinned characters whenever the result is short. If no contradictory signs are found, keep those pins and set all other nonempty characters to zero. A short product triangle then involves at most one pinned term, or all three with coherent signs. On any one triple the pinned subcharacters form a subgroup with consistent signs, so its local moments come from the uniform law on the corresponding affine coset. This gives a polynomial saturation check on O(n³) labels; `zero_extension_atom` proves the scalar sign case used in its soundness. Additional general clause constraints can exclude this zero extension.

## 5. Several ordinary clauses and a polynomial-size unit-gap LP

Let S be the union of variables read by all k ordinary clauses, with s=|S|≤3k. For a consistent affine backbone, eliminate variables outside S, retaining the combinations of input rows that produced each independent boundary equation. Their rank h is at most s. All solutions of these projected equations extend to solutions of the original backbone. Introduce a normalized joint probability table q on the 2ˢ spin assignments to S. Tie its ordinary clause atom probabilities to the objective. The table may replace the individual boundary tables. Keep one signed moment (or one defect) per original parity block.

For each of the 2ʰ combinations of boundary equations, take the corresponding XOR of the tracked input-row combinations. Add the valid inequality

    2 · q{boundary assignments violating this parity combination}
        ≤ sum of defects of its selected original parity rows.

At a true assignment, violating the parity combination requires at least one selected original row to be violated, so every inequality is sound. For any boundary assignment outside the projected affine set, its nonzero syndrome violates exactly half the 2ʰ combinations. Translation by one combination on which it evaluates to one pairs the two halves. Conversely, each original row is selected on at most half the combinations. Averaging gives

    q{outside the projected affine set} ≤ total parity-block energy.

If the original formula is unsatisfiable, each assignment *inside* that projected set violates at least one ordinary clause. Expected ordinary clause cost is at least its total probability. Adding the two inequalities gives energy ≥1. For a satisfiable formula the point mass of any solution has energy zero. Thus the augmented LP has the unit decision gap for **every k**. It has 2ˢ table entries and at most 2ʰ−1 nontrivial mixed inequalities with integer coefficients of bounded size. Explicit dense construction, including the row provenance, takes poly(L)·2^(s+h) bit work, hence polynomial for k=O(log L). Dense output may use more than 8ᵏ coefficient entries across all rows; 8ᵏ bounds each axis separately. With k=1 and the entire terminal pattern forced, this specializes to the seven-check argument. The guarantee does not require any single ordinary clause to be individually forced.

Five-spin example: put positive parity on (x,a,b), (y,a,b), (z,a,b). This forces x=y=z but leaves both signs possible. Add the clauses forbidding +++ and −−− on (x,y,z). Either ordinary clause alone is compatible with the entire backbone. Together the three nontrivial projected checks give a unit certificate. Exact enumeration also checked 500 seeded systems, each emitted combination's original-row provenance and every boundary syndrome.

Lean `half_nonzero` and `interface_unit` verify the exact half-count and the unit energy implication from the normalized table, the mixed checks and the terminal cost on zero syndromes. The Gaussian projector and explicit construction are independently executable in `tools/part_f_interface.py`. The original static relaxation and this augmented LP have different feasible sets; the 24-variable counterexample describes exactly why the added information matters.

For decision alone there is another parameter. If the affine projection on S has dimension d, it has exactly 2ᵈ possible boundary assignments. Enumerating the image and evaluating the ordinary clauses on it costs 2ᵈ poly(L) even if k is large. This follows from `reachable_pattern_count` plus a Gaussian image basis. The LP above additionally certifies an energy gap at fractional points.

## 6. A common solver for NP verifiers

A verifier circuit on a fixed input can be expressed with affine equations over GF(2) and product equations on its wires. Negation is affine; an OR is a+b+ab. Gate outputs get their own wires and the accepting output is fixed. This coding grows polynomially and preserves existence of a witness. Uniform polynomial reductions bring NP languages, including CLIQUE and binary SUBSET SUM, into this representation. A useful parameter has to count the work of *finding* controls and the work of solving their fibres. [Cook's statement and reductions](https://www.claymath.org/wp-content/uploads/2022/06/pvsnp.pdf)

Take a consistent affine backbone with direction space K. Pick a subspace of linear controls, and let H be their common kernel inside K. For each gate with affine factors whose linear parts are l,r, its second difference on two directions u,v in H is

    l(u)r(v) + r(u)l(v).

It vanishes everywhere precisely when l, r, or l+r vanishes on H. Indeed, if l is nonzero choose u with l(u)=1. The displayed identity then forces r(v)=r(u)l(v) for every v. The converse follows by substitution. A function with vanishing second difference on a coset is affine there. In the third case pinning a+b=t gives the particularly simple formula ab=(1+t)a. This gives three concrete choices before branching on values.

Define r to be the minimum number of independent additional linear controls that make **each listed product affine on every whole fibre of this backbone**. To find r, iteratively deepen a rank budget. Select any uncovered product, reduce its two factors modulo the existing control span and branch on the first factor, the second, or their sum. Any successful larger control span must contain at least one of these forms. Each branch adds one independent form. Gaussian elimination detects coverage, inconsistency and independence with polynomial bit work per node. The sum of tree sizes over depth budgets from zero to r is O(3ʳ). Once a span is found, enumerate its 2ʳ assignments and solve each resulting affine system. The entire solver, including selection of a *minimum* control span for this encoding, takes O(3ʳ poly(L)) bit operations for input bit length L. It returns a witness when one exists. Redundant control coordinates give exactly 2^dim(P(K)) attainable patterns.

Two families distinguish useful choices of representation.

* With m disjoint product-input pairs aᵢ,bᵢ joined by affine constraints aᵢ+bᵢ=t, the single parity t linearizes every product. For m≥1 and both input directions available in the backbone, the minimum is one, even though pinning a separate input of each pair uses m coordinates.
* With independent input pairs and no shared constraints, any common control space must contain one nonzero form in each disjoint pair's dual coordinate plane. These forms are independent, and one per pair also suffices, so the global rank is m. Yet independent components can be solved separately. Partition the incidence graph of rows and gates, solve each component and concatenate witnesses. The bound becomes poly(L) times the sum of 3 raised to the individual component ranks. This strengthening is implemented in `solve_components`. It decided the 128-component example with 128 rank-one solves, without enumerating their joint assignments.

Lean checks `direction_subspace_test`, `gate_polar_expansion`, `nonlinear_gate_fibres`, `shared_xor_control`, `reachable_pattern_count` and the composition of correctness and polynomial cost in `reduction_transport`. The optimal-search proof, component algorithm and bit-work accounting are given above and exercised by the executable; this packet does not formalize their execution on a Turing machine. The implementation was checked against exhaustive truth assignments on 700 systems and against all control subspaces in 277 consistent small cases. The end-to-end verifier encodings were checked on 128 CLIQUE inputs and 66 binary SUBSET SUM targets. The subset-sum reduction uses binary adders with explicit carries, so the input model is binary.

**Construction request to the ASI.** Give a uniform polynomial-time transformation on arbitrary 3-CNF verifier encodings that preserves existence of an accepting witness and splits the result into independent components of control rank O(log L). Alternatively, give a conditional branching and merging rule with a proof that the *total* search and residual-solving cost is polynomial, counting repeated residuals, selecting the branches, and bit length. The first transformation would feed the solver above directly; the second would permit harder components when their aggregate cost is bounded. The independent-product family shows why bounding global dimension in the input encoding is too strong. The hidden-port family shows why simply saturating all short product triangles is too weak. These two tests can be applied to a proposed transformation before developing a full machine simulation.

My subjective estimate of progress along this route to a complete proof of P=NP is **about 5%**. The reason for giving a low figure is specific: the method already has a checkable algorithm and cost bound on a meaningful class, but no proof yet controls the representation cost for arbitrary verifiers. The percentage describes my judgment about work completed. It does not estimate the probability of the equality or follow from theorem counts.

## 7. What reproduced

The peer's submitted Rust main used `partf::` without declaring the module. Adding `mod partf;` was sufficient to rebuild. The Rust f64 simplex on 30 seeded trials of n=12,m=52 identified eight unsatisfiable formulas by exhaustive Boolean evaluation. With threshold 1/4, local atoms reached it on one, adding metric triangles on two, and adding live product triangles on all eight. These are threshold counts. The mean product-only LP minimum was 0.738506 while the true minimum was one on every unsatisfiable sample. A separately written sparse Walsh-coordinate SciPy/HiGHS LP matched those counts and means. Adding triangle and pentagonal constraints to the product level raised its mean to 0.789361. The Rust `randp` triangle column by itself omits pentagonal constraints.

The four-spin example and n=5..9 chain give product minimum one throughout. The odd K4 and prism and the NAE-5 controls retain zero. On a fresh seeded XOR-plus-clauses test (eight spins, nine planted rows, four ordinary clauses, forty trials, seed 5), ten instances were unsatisfiable. Live product cuts alone crossed 1/4 on **nine of ten**, and combining them with metric triangles crossed it on all ten. The missed case is trial 20. Its 48 integer moments give objective exactly zero; the checked assignment minimum is one. The replay checks every one of its 412 local and live-product inequalities without floating point. Thus the previously reported perfect product-only sample depended on the input sample. The earlier six XOR populations lack explicit seeds in the published receipt and are not presented here as reproduced. Floating-point outcomes are measurements; the hidden-port and circulant proofs use exact arithmetic.

The historical Sheet 008 Rust crosswalk was missing three later Part E programs. Each has now been compiled, executed and linked to its Lean handles. All 26 sources covered by that standalone suite were rebuilt and their archived data validated, including the expected counterexample in the verbatim source. Fable’s three nested Rust experiments were also rebuilt. All output of rs166 and rs167 matched byte-for-byte. All numeric output of rs180 matched its receipt, including 30/30 at the product level; the archived file additionally records the shell’s exit code. The Cargo-based Part F harness was built and checked separately. [Rust-to-Lean index](../../sheet008/rust-suite/duals.tsv)

### Reproduce locally

From the repository root, run the following commands. The two integer programs need only Python. The independent LP uses NumPy and SciPy. The Rust harness uses Cargo.

```sh
python3 -I tools/part_f_certificates.py
python3 -I tools/part_f_rank.py
python3 -I tools/part_f_interface.py
python3 -I tools/part_f_lp_replay.py
cargo run --release --manifest-path ledger/part-e-audit/pelp/Cargo.toml -- randp 12 52 30 5
cargo run --release --manifest-path ledger/part-e-audit/pelp/Cargo.toml -- xor 8 9 4 40 5
(cd lean && lake build ProjectC && lake env lean ../ledger/part-f/codex/CompactPort.lean)
```

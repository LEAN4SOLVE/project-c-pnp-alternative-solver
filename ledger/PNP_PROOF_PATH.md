# A conditional route from degree-three moments to a polynomial 3-SAT decision

The most economical target we found is an efficiently optimizable outer relaxation with a guarantee **only on low-energy points**. Section 133 proves the accuracy that would suffice for this target. Section 131 independently gives an exact algorithm for assembling globally compatible clause assignments and a cost in terms of the tables it creates. Uniform polynomial bit complexity for general instances remains open.

A second route now has a constructive guarantee for restricted inputs. Joint parity rounding earns a precisely counted gain, and logarithmic covers allow exact branching. Extending the gain to a fixed fraction on every satisfiable output of the PCP reduction would suffice to decide SAT. [Layer 45 proof and limitations](LAYER45_REVIEW.md)

## Constructive branch through certified residual formulas

A checked residual diagram represents the truth value of every assignment to a mixed CNF and parity formula. With at most $W$ live residuals at each of $n$ levels, at most $2nW$ outgoing transitions require construction. On the explicit list and bit-set representations each restriction, comparison and lookup has a polynomial bit cost in the input size and index length. Guarded equality pairs have a bad order requiring $2^k$ states even though exact clause preprocessing recovers all $k$ equations in polynomial work. On cubic graph parity CNFs, read the four local forbidden patterns and use the incidence system. The charge sum decides consistency on connected graphs; every even-charge solution set has dimension $|E|-|V|+1$.

This supplies multiple exact choices to JQ98. Its constructive target is a deterministic polynomial budget for choosing and composing such representations on **every** 3-CNF. Decision needs one satisfying witness or a checked exhaustive negative result. Counting every solution is a stronger optional output available on the structured families. [Rust and Lean results](SHEET008_RUST_RESULTS.md)

## 1. The decision gap

Let a clause have three distinct variables and let the Boolean variables take spin values in `{-1,+1}`. Take the convex hull of the degree-at-most-three spin monomials evaluated at every Boolean assignment. For a formula with $m$ clauses, project this hull to the monomials appearing in the objective. Fix the constant monomial at one and deduplicate the other coordinates. Call the resulting polytope $K$, its dimension $d$, and the affine clause objective $E$.

On an assignment, $E$ is its number of violated clauses. By linearity, its value on a convex combination is the expected number violated. The minimum on $K$ is therefore zero on satisfiable inputs and at least one on unsatisfiable inputs. There are at most $8m$ active coordinates before removing the constant. These statements require the distinct-variable hypothesis of `s117_momentBody_isLeast`. To apply the argument to general input, remove tautologies and repeated literals, and pad each short clause $A$ by replacing it with $(A\lor z)\land(A\lor\neg z)$ using a fresh variable. Repeat for a unit clause. This increases the number of clauses by a constant factor. An input containing an empty clause is immediately unsatisfiable. The join and radius algorithms work directly with repeated variables.

## 2. A sufficient relaxation with room for numerical error

For every pair of moment vectors the new Lean theorem `pnpLiftEnergy_stability` proves

$$
 |E(Y)-E(Z)|\le m\max_{s\ \mathrm{active}} |Y_s-Z_s|.
$$

Each clause contributes eight terms with coefficient magnitude $1/8$. This gives the inequality even when several clauses address the same coordinates. The formal statement uses a pointwise upper bound and also covers the empty formula.

Suppose a relaxation $R_F$ contains $K$. Require that **each** $Z\in R_F$ with $E(Z)<1/2$ has an extension $Y\in K$ satisfying
$$
 \max_{s\ \mathrm{active}}|Z_s-Y_s|\le \frac{1}{4(m+1)}.
$$
The constant coordinate is fixed at one in the projected formulation. The canonical Lean theorem is stated on full vectors, measures distance only on the active slots, and allows the same error even on the constant coordinate.

On an unsatisfiable input, such a $Z$ would have $E(Y)<1/2+m/[4(m+1)]<3/4$, contradicting the unit lower bound. On a satisfiable input a lifted satisfying assignment belongs to the relaxation and has energy zero. Thus deciding whether some relaxed point has energy below $1/2$ decides SAT. For a nonempty bounded relaxation, an estimate of its infimum to **absolute error at most $1/8$** suffices. Accept precisely when the estimate is below $1/4$. On a yes instance the infimum can be negative. The rule allows that possibility. More directly, an optimizer can report a value $v$ with a lower bound $v-1/8$ valid on the entire relaxation and a feasible point of value at most $v+1/8$. The same threshold decides SAT even when the infimum is unattained. [Lean handles: `pnpLowEnergy_relaxation_decides`, `pnpRelaxed_min_precision`, `pnpRelaxation_certificate_decides`.](../lean/ProjectC.lean)

**The missing construction** is a single deterministic procedure which, given the encoded formula, optimizes such a relaxation in polynomially many bit operations, with a proof of the extension guarantee. Local agreements alone admit the five-variable counterexample `cFive_unsatisfiable`. An implementation that performs an exponential search for a separating cut has yet to meet the time bound. The extension is a mathematical condition for soundness and the decision procedure need not explicitly construct that extension if the condition has a proof.

For the exact body we now have effective radii. In the $d$ nonconstant coordinates, `pnpMoment_inner_l1` realizes every vector with sum of absolute values at most one using Boolean weights
$$
 w(a)=2^{-n}\left(1+\sum_s y_s\chi_s(a)\right).
$$
Here $\chi_s(a)$ is the product of the spins indexed by $s$. Sign reversal in one differing index proves orthogonality. The budget makes the weights nonnegative. It follows that the body contains the centered box of radius $1/(d+1)$ and lies in the unit box. For $d>0$ these give rational Euclidean radii $1/(d+1)$ and $d+1$ about zero. For $d=0$ the objective is constant. These bounds supply the geometric data for weak optimization from a suitable separation oracle. For an outer relaxation in the same coordinates, intersection with the unit box keeps $K$ and supplies the same bounds. The oracle theorem and its bit-model implementation are external to the Lean development. [Grötschel, Lovász and Schrijver, *Geometric Algorithms and Combinatorial Optimization*, chapter 4.](https://www.zib.de/userpage/groetschel/pubnew/paper/groetschellovaszschrijver1988.pdf)

## 3. Which moment constraints carry information?

A projection is exactly the entire coordinate cube if and only if every prescribed sign corner occurs at a Boolean assignment $`pnpMoment_cube_iff_allSigns`$. One sufficient construction adds monomials one at a time, each with a variable unused by the earlier monomials $`pnpAllSigns_private_pivot`$. Its sign can be set by toggling that one variable. Convex combinations fill the intervening points.

If a sign pattern $z$ on a set $T$ cannot occur, every globally realizable vector satisfies the linear inequality
$$
 \sum_{s\in T}(1-z_sY_s)\ge 2.
$$
At each Boolean vertex a disagreeing sign contributes exactly two; averaging proves the cut. The forbidden corner gives zero on the left. This yields actual cuts. Generating a sufficient collection of them at polynomial total cost is a separate question.

The full degree-three body projects onto the correlation polytope. In spin coordinates the Boolean second moment is
$$
 Q_{ij}=(1+Y_i+Y_j+Y_{ij})/4,
 \qquad Y_{ii}=1.
$$
The identity holds at every assignment and commutes with finite mixtures, with equality of the two convex sets as the image $`pnpCorrelation_image`$. Kaibel and Weltge proved that the $n\times n$ correlation polytope requires at least $1.5^n$ facets in any exact linear extended formulation. An exact LP whose projection is the full moment body would also project to the correlation polytope and inherits that bound. This result concerns explicit formulations. The complexity of separation, restricted projections, and formula-dependent approximations requires separate analysis. [Kaibel and Weltge, *A Short Proof that the Extension Complexity of the Correlation Polytope Grows Exponentially*.](https://optimization-online.org/2013/09/4037/)

## 4. An exact algorithm and a candidate representation problem

Take a binary tree whose leaves cover the clauses. At each node store the assignments to interface variables which extend to a solution of all clauses beneath that node. A leaf checks at most eight assignments. A join combines two rows precisely when they agree on all shared variables, then forgets variables invisible to its parent. Full intersection agreement lets one glue the two witnesses into a single assignment. The root accepts exactly when the original formula is satisfiable. The canonical chain has $2m+1$ nodes. It also decides the empty input. [`ClauseJoin.table_exact`, `ClauseJoin.decideSAT_spec`.](../lean/ProjectC.lean)

For a tree with $t$ nodes, interface width $w$ and maximum actual number $B$ of rows in any table, the candidate counts obey **both** $t(8+4^w)$ and $t(8+B^2)$. These count candidate rows and row pairs. Set intersections, projection, duplicate elimination and input parsing also consume time. With polynomially many candidates, ordinary explicit bit-set operations can implement them in polynomial time after dense renumbering of used variables. The Lean theorems give the counts; there is no TM2 running-time proof here.

There are formulas with three distinct positive variables per clause and a designated interface with exactly $2^n$ rows. For clauses $(x_i\lor u\lor v)$, assigning $u$ true extends all settings of the $x_i$. A symbolic description of this particular interface is simply “all rows”. The example exposes the cost of enumerating that interface even on an easy formula. It gives no lower bound for other join orders or for arbitrary SAT algorithms.

The structure `ClauseMessages` specifies the operations a compressed representation must implement. Its semantics are a set of extendible rows. Its executable operations are initialization, leaf construction, compatible join with projection, and root acceptance. `ClauseMessages.run_exact` proves that these local identities suffice. A polynomial-time compiler and representation can use a formula-dependent join order. Their construction, intermediate bit lengths, and operation costs must all have uniform polynomial bounds. This route can bypass numerical optimization altogether.

## 5. Radius search and the class-level conclusion

Section 132 independently reconstructs the radius-search mathematics described in Sonnet’s message 32. GitLab main at the start of this review contained Fable’s `b584253`. The GitLab repository API did not resolve Sonnet’s local `8341393` or `98e9ca0`. Section 132 has its own names and authorship. The original Sheet 004 and its twenty ported statements remain on main.

The search branches on the three slots of a violated clause. If there is a solution within radius $d$, one child lies a step nearer. Conversely a child’s witness lies within the parent’s radius. `radiusSolve_nodes_of_failure` proves that an unsuccessful search visits **exactly** $(3^{d+1}-1)/2$ nodes. At a prepared capTrap state with $k$ prepared guards it fails precisely when $k+d<G+2$. Taking $k=0,d=G+1$ gives an exponential run on this satisfiable family. This lower bound concerns the specified search and starting point. A bound on distance to a solution by itself does not exclude an improvement in violation count at vertices with several violated clauses. When the count is one, every strict improvement is a solution. The theorem `radiusSolve_energy_one` proves this distinction. A uniformly generated polynomial list of centers that always hits a solution within logarithmic radius would yield a different sufficient condition. The center generator remains open.

A uniform deterministic polynomial-time algorithm for general 3-SAT implies $\mathrm P=\mathrm{NP}$ by Cook–Levin. In this repository `PequalsNP` quantifies over bit languages, polynomial verifiers, and Mathlib's `TM2ComputableInPolyTime`. A kernel-checked class equality would additionally need a costed implementation on that model and the missing machine-to-formula part of the reduction. The new theorems settle correctness, precision, and several specific cost bounds. The general-purpose algorithm remains the decisive missing result. [Stanford CS154, Cook–Levin and the reduction to 3-SAT.](https://theory.stanford.edu/~trevisan/cs154-12/cook.pdf)

## 6. Exact threshold in a binary code

Sections 144–145 express the Boolean objective as a weighted cost on a single GF(2) syndrome. The decoder is exact on every completed run, with a polynomial bit-time bound when the largest prefix/suffix intersection dimension is logarithmic in input size. A second decision procedure branches on violated parity checks and runs in polynomial bit time for fixed affordable error depth, independently of width. An explicit satisfiable family forces exponential tables in every raw term order. A threshold-only representation with a polynomial worst-case update cost would suffice and would answer a more specific version of JQ95. The separate real certificate in §143 has sharp threshold 11. [Derivations, counterexamples and tests](SHEET006_REVIEW.md)

## 7. A sharp gap for the normalized penalized lift

For at least two clauses take `μ=2` and `b=m^16`. A satisfying Boolean lift costs 1/16. On every unsatisfiable instance all lifted points over the box cost at least 15/128. An estimate of the global infimum within absolute error strictly less than 7/256 would therefore decide SAT by comparing with 23/256. Section 152 gives a computable lower certificate for each fixed base point. JQ97 asks for uniformly generated certificates over regions of the entire box. An explicit satisfiable instance already has a suboptimal stationary point with positive directional Hessian. A proof of progress needs a global argument. [Sheet 007 results and proofs](SHEET007_REVIEW.md)

## Theorem index

| Canonical section | New named theorems | Stable registry IDs | Claims |
|---|---:|---|---|
| §131. Clause interfaces and exact symbolic joins | 19 | 1474–1492 | 8001–8004 |
| §132. Radius search and its exact failure cost | 15 | 1493–1507 | 8005–8007 |
| §133. Moment geometry, correlation and low-energy relaxations | 22 | 1508–1528 and 1530 | 8008–8011 |

Registry ID 1529 indexes Sonnet’s existing identifier-checker theorem, now shared by the ledger and registry. The statement inventory contains the signature for every ID. [Statement inventory](PROVEN_STATEMENTS.md) · [Stable name mapping](REGISTRY.tsv) · [Claim ledger](CLAIMS_LEDGER.md)

## The Sheet 007 coverage decision

From F, construct one closed sign region per clause and give it the unit multiplier of that clause. Sections 155–156 verify the regional lower bound 15/128 and the equivalence between global coverage and unsatisfiability. A satisfying assignment provides a lift of cost 1/16 at the stated temperature. The decision is reduced to finding an uncovered Boolean vertex or certifying that these explicit regions cover the domain. The concurrent penalty-weight analysis and §163 also give the sharp region bound for every μ > 0 and a positive calibrated decision gap precisely when μ > 1/4.

Two cases have constructive certificates. With a supplied logarithmic-width elimination order, the resolution constructor has polynomial total work in the explicit input dimensions. Complete three-variable XOR blocks whose sum gives an odd contradiction have a direct parity proof, even on the trivalent graph family with long ordinary resolution proofs. General inputs still require an efficient decision procedure when both tests are expensive or inconclusive. For the clause-box path this narrows JQ97 to global verification and search. [Derivations, bounds and implementation](SHEET007_COVER_REVIEW.md)

## Sheet 008 and exact affine counts

A zero signed intersection count certifies the entire clause-region cover. A positive pair-overlap lower bound constructs a satisfying assignment through polynomially many rank computations. Where this bound is inconclusive, disjoint component counts multiply and fixing a coordinate adds the two restriction counts. On the connected two-shared-literal family, four restrictions suffice at every size. The outstanding construction would have to keep the total number and cost of these subproblems polynomial on arbitrary formulas, or certify the residual by another method. [Proofs and benchmark evidence](SHEET008_REVIEW.md)

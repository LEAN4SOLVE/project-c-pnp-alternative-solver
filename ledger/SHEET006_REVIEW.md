# Sheet 006 · Layer 40

The complete attachment has 46,301 bytes, 41 tagged occurrences, 36 distinct claim identifiers and twenty theorem offers. The earlier Layer 45 preview remains a separate source. Seven tags are repeats from earlier sheets. Identifiers 165–193 have now been reviewed against their full wording. Sections 142–146 and rows 8641–8956 are the new material. [Verbatim source](../preserved/ASI_NP_Sheet_006.md) · [Verbatim claim spans](claims_verbatim_006.tsv) · [Every verdict and Lean handle](SHEET006_REVIEW.tsv) · [Source index including the seven barriers and four forecast rows](SHEET006_SOURCE_INDEX.json)

## What the source establishes

| Tagged verdict | Count | Example |
|---|---:|---|
| Proved as stated | 5 | The squarefree coordinate count and linearity on a genuine lift |
| Proved with a qualification or correction | 11 | Claim 192 needs every pair and the fixed constant coordinate |
| Refuted as stated | 2 | A constant oracle is admissible. In the CRT fields the identity $x^2=x$ fails at 2 modulo 3 |
| Partly proved | 12 | Orthogonal nonzero directions have a dimension cap. Constructing safe, successful cuts remains open |
| Open | 5 | The proposed solver's uniform time guarantee and claims about escaping proof barriers |
| Literature scope | 1 | Claim 169 concerns the scope of a circuit-lower-bound theorem |

Among the twenty offered propositions, eleven names already occurred in Part C. Four of their source statements introduce local abbreviations that disappear by reduction. Offer 17 has one extra nonnegativity hypothesis. Its exact version is under `Sheet006` while the stronger Part C declaration keeps its original name. Nine missing theorem names were added. Nineteen source proofs elaborate unchanged on Lean 4.36. The last line of proof 11 needs a cast normalization after `Real.log_pow`. The stored original is byte-for-byte identical to the attachment. Some offers prove arithmetic or implications assuming the decisive hypothesis. In particular, offer 18 computes seven ones, and offer 20 assumes both dimensional progress and simulation bounds. [Original Lean block](../preserved/extracted/ASI_NP_Sheet_006.block1.original.lean) · [Exact-type and proof check](../tools/check_sheet006.py)

### The four Part II rows

| Source path | Source forecast | Mathematical content and scope |
|---|---:|---|
| C-1 · Krylov deflation | 3.85% | Rows 8765–8766 and 8788–8790 give the dimension bound. A cut through the centroid can eliminate all solutions. No rule in the sheet constructs a safe descending direction at each iteration. |
| C-2 · Quadratic equation and CRT | 1.15% | The earlier bounded quadratic search and exact CRT isomorphism apply. Recovering a congruence class does not find a bounded integer solution in polynomial bit time. Row 8915 assumes the claimed equivalences. |
| C-3 · Hardware simulation | 0.80% | Rows 8909 and 8914 compose supplied power bounds. Cell count alone gives no bound on the encoded precision, construction of a uniform machine, or time spent before a successful hit. |
| C-4/C-5 · Rank-one consistency | 94.20% | Rows 8791–8793 identify the exact rank-one equations and the rounding premise. A lower bound for one projection, hierarchy, or explicit algorithm would leave other possible SAT algorithms available. |

The four percentages are the source's forecasts. Their original intervals and earlier values are preserved in the linked byte spans. The sheet supplies no calibration data. [Part II source rows](../preserved/ASI_NP_Sheet_006.md#L116) · [All four original byte ranges](SHEET006_SOURCE_INDEX.json)

## A sharp global gap for the sheet's polynomial

Write $V(a)$ for the number of violated clauses, $C_j$ for the normalized multilinear clause energy, and $D$ for the displayed real sum of squares. Assume three distinct variable indices in each clause. The clauses may repeat. The sheet calls $D$ quartic. One positive clause restricted to $x_1=x_2=x_3=t$ gives $3(t^2-1)^2+(1-t)^6$, of degree six.

Set $y_i=2x_i/(1+x_i^2)$ and $W_j=\prod_{i\in j}(1+x_i^2)$. Each $y_i$ lies in the box. The identity $(1-qx)^2=(1+x^2)(1-qy)$ for $q=\pm1$ gives
$$
D(x)=\sum_i(x_i^2-1)^2+8\sum_j W_j C_j(y).
$$
By §141 the lift of $y$ is the moment vector of a genuine product distribution. Its expected number of violations is at least the minimum Boolean violation count. If this minimum is $k\ge1$, choose a clause of least $W_j$. Write $a,b,c$ for its three squared coordinates. Its contribution to the unary term plus the weighted lower bound is at least
$$
(a-1)^2+(b-1)^2+(c-1)^2+8k(1+a)(1+b)(1+c)\ \ge\ 3+8k.
$$
This proves $D(x)\ge 8k+3$ throughout real space. On a satisfying assignment $D=0$. A point with $D<11$ folds to a point of energy less than one, and deterministic conditional-expectation rounding returns a satisfying assignment. The eight clauses forbidding the eight assignments on one triple have minimum one, and $D(0)=11$. Repeating that entire list $k$ times gives minimum $k$ and $D(0)=8k+3$, so the dependence on $k$ is sharp as well. The latter repetition argument is a paper consequence of the origin identity. [Lean rows 8752, 8774 and 8951](SHEET006_REVIEW.tsv)

**Which formulas attain the gap?** A paper refinement gives a stability inequality and the complete equality case. Assume the Boolean minimum is at least $k\ge1$, let $J$ be the variables of a minimum-weight clause, and write $a_i=x_i^2$. Keeping the discarded nonnegative terms in the preceding proof gives
$$
D(x)-(8k+3)\ \ge\ (8k-2)\sum_{i\in J}a_i
+\sum_{i\in J}a_i^2+\sum_{i\notin J}(a_i-1)^2 .
$$
Indeed $W_J\ge1+\sum_{i\in J}a_i$ and the total weighted clause term is at least $8k W_J$. This shows quantitatively that a near-extremizer has three coordinates near zero and every other squared coordinate near one.

At equality those three coordinates are zero and all others are signs. Also $W_J=1$. Since the expected violation count is at least $k$, equality of the weighted and unweighted clause sums forces every clause with positive failure probability to have weight one. Every such clause therefore uses exactly the zero triple. Every other clause is already satisfied by a fixed sign. The active clauses each fail with probability $1/8$, so there are exactly $8k$ of them. Each of the eight assignments to the triple must violate at least $k$ active clauses; each active clause forbids just one assignment. Consequently **each of the eight forbidden patterns occurs exactly $k$ times** on that triple. Conversely, any formula containing these $8k$ clauses for which the other clauses are satisfied by fixed signs outside the triple attains $D=8k+3$ at the described point. Thus the cube example characterizes equality up to fixed signs, literal order and clause order. The uniform gap and the $k=1$ attaining example have Lean proofs. This stability and rigidity argument is recorded here as a mathematical derivation.

**Approximation consequence (Q43).** Let $d^*$ be the infimum of this explicit polynomial over real space or over the unit box. On a satisfiable input $d^*=0$, since $D$ is nonnegative and vanishes at a Boolean solution. On an unsatisfiable input $d^*\ge 11$, since the pointwise lower bound holds everywhere. Consequently an additive-error-five estimate $v$ decides SAT by accepting precisely when $v<11/2$. The polynomial can be written as a sum of $n+m$ bounded-degree terms of polynomial bit length. This gives a polynomial-time reduction from distinct-variable 3-SAT to that approximation task. The same reasoning with the unit gap of the original multilinear objective gives its own strictly-less-than-one-half approximation result. These are hardness implications for computing the optimum. Decoding an already supplied point below the threshold is the separate constructive result above.

## An exact decoder for the lifted Boolean objective

Group the nonconstant coefficients of the spin expansion by their squarefree supports. There are at most $7m$ nonzero terms, with integral coefficients $c_s$ and $\sum_s|c_s|\le7m$. Let $B$ be the matrix of support incidences over GF(2). For seed bits $u$, the sign of character $s$ is $(-1)^{(Bu)_s}$. Set $p_s=1$ for a positive coefficient and zero for a negative coefficient. With $e=p-Bu$, the exact identity is
$$
8V(u)=m-\sum_s |c_s|+2\sum_{s:e_s=1}|c_s|.
$$
Taking a parity-check matrix $H$ with kernel equal to the image of $B$, the permissible errors are exactly $He=Hp$. Gaussian elimination constructs $H$ and recovers an assignment from a feasible error. SAT is equivalent to the existence of an error of weight at most $(\sum|c_s|-m)/2$ in this specific coset. This uses integral arithmetic and handles a formula with no clauses. [Lean rows 8952–8953](SHEET006_REVIEW.tsv) · [Executable solver](../tools/sheet006_syndrome.py)

At a cut in an ordered list of columns of $H$, let $P,S$ be the prefix and suffix spans, and $t=Hp$. A live state is exactly $z\in P$ with $t-z\in S$. Translating by any live state identifies this set with $P\cap S$. Its cardinality is $2^w$, where $w=\dim P+\dim S-\dim(P+S)$. Each next column gives two transitions. Retaining a cheapest path to each state preserves every cost-threshold answer. This is classical trellis decoding applied to the repository's signed objective. The Lean development proves the syndrome equivalence, count and Bellman pruning. The Python program constructs the matrices, tests suffix membership, reconstructs a minimum-violation assignment and checks it against the input. It runs in polynomial bit time times $2^{\max w}$ for its order; this bound is an analysis of the implementation. The zero-syndrome case needs one solve even when the raw width is large. [Forney, §10.2.1](https://ocw.mit.edu/courses/6-451-principles-of-digital-communication-ii-spring-2005/bb895c1dee9ce0b39d6846e0aa984981_MIT6_451S05_FullLecNotes.pdf)

The executable matched brute-force optima on 1,953 deterministic comparisons. On a connected family of 256 frustrated parity cycles sharing a hub, the run minimized all 4,096 clauses on 1,025 variables. The optimum was 256 violations; the largest table had two states despite 256 independent checks. A specified width budget is tested before expanding a table. A budget failure returns an inconclusive result. [Test cases and commands](../tools/check_sheet006_solver.py)

### A second tractable case independent of width

The decision mode accepts an error-depth limit via `--decision-errors k`. Let $B_0=\lfloor(\sum |c_s|-m)/2\rfloor$. If this is negative, the identity already certifies unsatisfiability. Otherwise start with the target syndrome. Whenever a parity-check row is odd, every completing error vector contains at least one still-unselected term in that row. Branch on its affordable terms, subtracting their weights and updating all affected checks. Reaching syndrome zero reconstructs and checks a satisfying assignment. A dead branch with no affordable term cannot extend to a solution. At the chosen depth limit a surviving candidate yields an inconclusive result unless another branch finds a witness.

With positive weights and $t$ active terms, the maximum affordable depth is $K=\min(t,\lfloor B_0/\min_s|c_s|\rfloor)$ when terms exist. The input with no terms is decided immediately. If the depth limit is at least $K$, the search decides the instance, by induction on the size of a completing error. If the widest check has $a$ terms, at most $1+a+\cdots+a^K$ states are visited. This proves polynomial bit complexity for fixed affordable depth, including on inputs with large trellis width. This branching argument is a paper consequence of the machine-checked syndrome and weight identities. Its Python implementation was compared with the independent solver, including every subset of the eight clauses on three variables.

For a conjunction encoded entirely as four-clause parity blocks, each block has one coefficient of magnitude four. Cancellation of opposite requirements on the same triple gives a negative budget. Otherwise the budget is zero and a single parity-consistency test decides the formula. On dense distinct triples with one inconsistent parity, the width-limited optimization mode declined to enumerate a table while the decision mode certified UNSAT at its first state. These checks include all 816 triples on 18 variables (3,264 clauses). This also gives a concrete special case of Sheet 006 claims 163, 176 and 177. [Source of both decision procedures](../tools/sheet006_syndrome.py) · [Regression cases](../tools/check_sheet006_solver.py)

### An ordering obstruction

Take every positive clause on three distinct indices of $n\ge3$ variables. This formula is satisfiable by setting everything true. Its spectrum contains every pair of indices with positive coefficient. Their preferred signs are mutually inconsistent on a triangle, so the zero-syndrome shortcut does not apply.

Fix **any** ordering of the nonzero terms. Follow the graph of prefix pairs up to the cut immediately before it first becomes connected. It has exactly two components. All cross-edges are still in the suffix, so its pair graph is connected. Over GF(2) the edge masks of a graph span the vectors of even sum on each component. A spanning forest gives the reverse inclusion. Thus the prefix pair masks span an $(n-2)$-dimensional subspace contained in the suffix pair span.

For completeness the width can equally be computed with the rows of $B$. If $t_0$ is the number of terms and $r=\operatorname{rank}B$, then the shortened image code supported on a prefix $I$ has dimension $r-\operatorname{rank}B_{I^c}$. Rank-nullity gives $\operatorname{rank}H_I=|I|-r+\operatorname{rank}B_{I^c}$ and $\operatorname{rank}H=t_0-r$. Applying the same formula to the suffix shows $w=\dim(\operatorname{row} B_I\cap\operatorname{row} B_{I^c})$. The raw trellis therefore has at least $2^{n-2}$ live states at some cut for every ordering. This is a paper proof for this representation; the general live-state count is formalized. Simple preprocessing already recognizes this positive family. The regression checks both rank formulas at every cut in 720 edge orders and 56 shuffled full-support orders. Its width lower bound concerns explicitly enumerating states. It gives no complexity lower bound for SAT.

## Consequences for earlier claims and the route to P = NP

* B-008 has a genuine bound on the number of independent, nonzero orthogonal directions. A satisfiable four-clause formula has energy $(1-x_0)/2$ on the entire moment body. Imposing $x_0=0$ removes every solution. Correctness of proposed cuts therefore needs a formula-dependent proof.
* B-072 has the promised coordinate-wise curvature bound by §140. Section 72 already gives a two-clause violation of the same all-direction Euclidean bound. B-052 through B-054 now cite concrete algebraic results; the corresponding assertions about an entire complexity argument remain open.
* The box itself is convex. Under its nonlinear lift, interpolation in the box and interpolation in the moment body differ. A single positive clause has two zero-energy endpoints with a box midpoint of energy $1/4$; the segment joining their lifted endpoints has energy zero throughout. A descending segment to a better feasible point gives an algorithm only when a suitable point or direction can be found efficiently.
* For the positive route, one sufficient missing result is a deterministic, polynomial-bit procedure that decides the weighted syndrome **threshold** above on every 3-CNF-derived instance. The proof then recovers the SAT decision via the displayed identity; standard 3-SAT completeness gives the class consequence. The implemented algorithm establishes this on the logarithmic-width class for its computable order. Arbitrarily reordering and enumerating the full table cannot give the general bound. A threshold-preserving compression or a different uniform algorithm is still needed. This specializes the existing JQ95; no duplicate question was added.

The ledger distinguishes the full quantitative claim about a specific algorithm from its scalar Lean offer. The restrictions of oracle barriers, hierarchy lower bounds, and random-solution geometry matter when using them. The source supplies neither a proof that its algorithm evades those barriers nor a worst-case success and bit-cost bound. The historical forecast rows and cumulative theorem counts have separate source spans. [Baker–Gill–Solovay](https://doi.org/10.1137/0204037) · [Razborov–Rudich](https://doi.org/10.1006/jcss.1997.1494) · [Aaronson–Wigderson](https://www.scottaaronson.com/papers/alg.pdf) · [Schoenebeck](https://schoeneb.people.si.umich.edu/papers/Lasserre.html) · [Achlioptas–Coja-Oghlan](https://cgi.di.uoa.gr/~optas/papers/structure.pdf)


### Earlier B-claims affected by these results

| Original ledger row | Additional result | Remaining question in that row |
|---|---|---|
| 1290 · B-090 | The Boolean parity map represents the exact cost of every 3-CNF assignment. The real polynomial has gap 11 on unsatisfiable distinct-variable triples. | Decode the resulting weighted coset in uniform polynomial time on arbitrary instances. |
| 1294 · B-094 | A proved orthogonal-direction bound and a four-clause projection counterexample separate the dimension count from safe cuts. | Construct a sequence of useful cuts and bound the bit cost. |
| 1314, 1340 · B-114, B-140 | The folded-point decoder certifies SAT from a point below 11 for the source polynomial. | Guaranteed polynomial-time generation of such a point on satisfiable inputs. |
| 7146, 7172, 7174 · B-146, B-172, B-174 | Global consistency of the signs of all active monomials now has exact binary linear constraints. A weighted threshold on their deviations is equivalent to SAT. | Linear consistency of the signs still leaves a minimum-weight decoding problem. The certificate supplies neither a general LP oracle nor the claimed solver exponent. |
| 7167 · B-167 | The binary syndrome gives an exact account of the parity basis change on the objective. | A quantitative polynomial-calculus or Nullstellensatz bound requires a separate proof in that proof system. |

## Corpus coverage and reproducibility

The source register now compares all 489 tagged occurrences and 191 source theorem occurrences in eleven preserved transmissions. The two log-based statements in Sheet 002 (offers 14 and 19) now also have canonical proofs with the original types. The full type probe builds each original proposition, normalizes legacy lambda binder spellings for the pinned parser, and asks Lean to inhabit the whole proposition with the corresponding canonical constant. The independent Sheet 006 probe reruns the submitted proofs themselves. [Corpus matches](ASI_MATCH_AUDIT.tsv) · [All source-type checks](../tools/check_offered_types.py)

The full ledger has 843 rows, of which 124 carry partial proofs and 43 remain open. These are rows, including historical reviews of overlapping claims. Across Answer Groups A, B and C, the remaining counts are 14 partial and 8 open, 19 partial and 2 open, and 12 partial and 1 open respectively. The verbatim source and each known result remain available even when a stronger claim needs new mathematics or a costed algorithm. [Full ledger](CLAIMS_LEDGER.md) · [Per-group accounting](PROGRESS.md)

Run from the project root with its pinned Lean toolchain. The temporary Lean probes import the previously built canonical module.

```sh
python3 -I tools/extract_asi.py --check
python3 -I tools/check_asi_matches.py --check
python3 -I tools/check_sheet006.py --emit-lean /tmp/Sheet006Probe.lean
python3 -I tools/check_offered_types.py /tmp/AllOfferTypes.lean
python3 -I tools/check_sheet006_solver.py
(cd lean && lake build && lake env lean /tmp/Sheet006Probe.lean && lake env lean /tmp/AllOfferTypes.lean)
```


## Later verification of the annealing claim

Row 8781 now includes Sonnet’s actual §150 proof and its exact identification with the independently proved §148 potential. The mean and maximum endpoint limits hold for every nonempty clause-energy vector. The Sheet 007 stationary example explains why this scalar interpolation provides no general search algorithm. [Peer integration](SONNET_RECOVERY_REVIEW.md) · [Sheet 007 results](SHEET007_REVIEW.md)

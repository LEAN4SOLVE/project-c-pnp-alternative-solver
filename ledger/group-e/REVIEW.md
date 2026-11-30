# Answer Group E · Layer 50

The submitted four-layer relaxation, even strengthened with exact projections, distinguishes several structured families and misses a four-variable interaction. A complete affine backbone plus one ordinary clause already exhibits the issue. Gaussian elimination can extract the missing joint certificate and express it in the existing degree-three coordinates.

## Source account

The verbatim attachment has 81,123 bytes and SHA-256 `e8aeb03bdc56e9ac12b82eb6cf92e894d54495190baddbc04daddab8a8d3796e`. Its sole Lean block has 16,099 bytes and SHA-256 `e57e7e461a3eaeb568b13b67282d6a91385434b61ca1b303efea54467b63fbae`. The extraction preserves byte offsets and repetitions. The 49 tagged occurrences represent 42 claims, B-141 through B-182. These tags overlap an earlier transmission. Group E uses canonical rows 12141–12182.

| Material | Reproducible index |
|---|---|
| Exact tags and byte ranges | [49 claim occurrences](../claims_verbatim_E.tsv) |
| Per-claim verdict, scope and proof handles | [42 claims](claims.tsv) |
| Submitted types, replacements and limitations | [15 Lean offers](offers.tsv) |
| Responses and cross-references | [13 Codex, 41 Sonnet and 20 Fable questions](answers.tsv) |
| Primary texts | [Original message](../../preserved/ASI_Answer_GroupE.md) · [Original Lean](../../preserved/extracted/ASI_Answer_GroupE.block1.original.lean) |
| Reproduction | [Rust simplex](../../rust/group_e.rs) · [Exact arithmetic and constructive solver](exact_replay.py) · [Rust output](rust-results.txt) · [Exact output](exact-results.txt) |

The ledger records 10 proved as stated, 14 proved in a corrected or qualified form, 15 partly proved, two open and one project-history receipt. An entry marked proved for a submitted Lean type can still be conditional on the algorithmic guarantee in its prose. The two open claims, B-159 and B-161, concern the strength or size of augmented proof systems. The source's predicted probabilities and ratios of historical theorem counts have no role in a proof.

## A constructive test for the missing joint information

On four spins, impose product +1 on each of the four distinct triples. Each row is encoded by the four clauses forbidding its wrong-parity atoms. Add one ordinary clause forbidding +++ on the first triple. The four parity rows force all spins equal and their common value positive. Thus every assignment violates at least one clause and the all-plus assignment violates exactly one. For each new variable z add the complete +1 block on (1,2,z). This keeps the incidence graph connected, gives any size at least four and preserves optimum one.

| Constraints enforced at a fractional point | Exact minimum on this family |
|---|---:|
| Local tables on formula supports, every homogeneous pair cut including triangles and pair-matrix PSD, every valid pure cubic cut | 0 |
| Global joint realizability of **all singleton and pair coordinates together**, plus separate global joint realizability of **all cubic coordinates**, plus the local tables | 1/10 |
| Pair-uniform slice of the signed-check relaxation with each ordinary clause's preferred parity row available | 1/4 |
| Boolean hull, or the local relaxation after adding the affine-core/ordinary-clause cut below | 1 |

Here “pure cubic” refers to degree-three coordinates on distinct indices. Hypermetrics in the first row act on the pair matrix of the variable spins. Adding a fixed reference spin to encode singleton terms would strengthen this row. The second row grants the entire joint lower-order projection and covers that strengthening. The four rows compare different feasible sets, and the pair-uniform restriction can remove satisfying vertices on other instances.

**Why zero is possible.** On each used triple put equal mass on its three one-plus assignments. This gives positive triple product with every first and pair moment equal to −1/3. The ordinary forbidden atom has zero mass. Every homogeneous pair inequality holds, since those pair coordinates are exactly the correlations of a uniformly random balanced four-spin assignment. Every cubic-only inequality holds by taking the all-plus assignment for that projection. For additional variables, copy spin four in the lower-order witness. On each added triple the same local law applies. Even local AND identities valid on those supports cannot exclude these supported tables.

**Why one tenth is exact.** For the lower-order coordinates choose the uniform law on the ten assignments with one or two positive spins. Every mean and off-diagonal correlation is −1/5. For the pure cubics choose the all-plus point. The resulting table on each used triple assigns 1/10 to +++, 3/10 to each of its three other positive-parity corners, and zero elsewhere. Its objective is 1/10. Conversely, decompose each atom's Walsh polynomial into its constant/linear/quadratic part and its cubic part. The integer certificate `GroupE.seed_dual_columns` bounds their weighted columns below by 144 and −136 respectively, for every choice of the underlying vertices. Averaging each side against its own distribution and using local nonnegativity gives 80E ≥ 8. The witnesses and the entire dual inequality are checked in Lean. Restricting a larger instance to its four-spin seed gives the same lower bound, and copying the fourth spin in the attaining distribution gives the upper bound.

**The cut that gives one.** If satisfying a collection H of parity blocks forces an ordinary clause c to fail, every assignment pays for one failed block or for c. Consequently
`sum of block violation probabilities + probability of violating c ≥ 1`
on every true moment vector. Each term is a linear expression in the moments already present. To find H, try each of the three ways to satisfy c and run Gaussian elimination over the backbone with that choice pinned. Three inconsistent systems supply three checkable XOR witnesses. Their union gives a valid core. An inconsistent backbone by itself already gives a certificate. This procedure also finds an actual satisfying assignment whenever the backbone and the single extra clause are jointly satisfiable.

For k ordinary clauses over an arbitrary affine backbone, choose one true literal per clause and solve the resulting affine system. There are exactly 3^k choices. A model from any branch is a model of the formula. An inconsistency certificate from every branch proves unsatisfiability. The bit operations per branch are polynomial in the explicit input length L, including provenance. Thus k ≤ c log L for *fixed* c gives a deterministic polynomial decision and certificate construction on this class. Complete parity blocks must be counted only once in a cut or weighted explicitly when their encodings share clauses. The standalone implementation uses arbitrary-length integers and checks each selected row combination against the original right-hand sides. Exact tests compare its answers with all 16 assignments of the seed for 16,384 mixed inputs.

There is a second polynomial promise that allows arbitrarily many ordinary clauses. On a nonempty affine core of rank r, compute its model count as 2^(n−r). For each ordinary clause, pin its forbidden atom and compute the same count, using zero for an inconsistent system. The sum is the exact total number of violations over all core assignments, counting multiplicity. When this sum is smaller than the number of core assignments, some assignment has energy zero. Pin one variable at a time and retain a child for which the same strict inequality holds. Both counts add over the two children, so a suitable child always exists. This yields a model with a polynomial number of Gaussian solves and integers of O(n + log(m+1)) bits. The exact tests checked 500 seeded instances against enumeration and recovered a model on all 211 inputs meeting the promise. The strict-average integer lemma is formalized; the implementation additionally verifies ranks, counts and models.

## A quarter gap for arbitrary 3-CNF on the pair-uniform slice

For a triple clause j with forbidden atom s, form the parity target opposite to the product of the three spins in s. Meeting all targets gives an actual satisfying assignment, obtainable by elimination. If the target system is inconsistent, elimination supplies a subset C of its rows with even variable incidence and odd target syndrome. This uses rows from **every clause**, including supports with only one forbidden atom. At a Boolean vertex at least one target in C fails. By averaging, the signed cut is valid on the moment body.

If all six singleton/pair moments of each selected table have absolute value at most ε, the eight-term Walsh inverse gives
`1 − target_j · moment_j ≤ 8 p_j(s) + 6ε`.
The cut bounds the sum of the left sides below by two. Total formula energy therefore satisfies
`E ≥ 1/4 − 3|C|ε/4`.
For ε = 0 this gives a dimension-independent quarter. At ε ≤ 1/[6(m+1)] it gives more than one eighth. The uniform positive-parity table on the mixed family attains one quarter. Lean checks finite-dimensional affine duality, row selection, local inversion, the real inequality and the attaining table. This supplies a concrete separation rule around a precisely specified class of points. Points with larger lower-order moments are precisely where the mixed-core certificate above contributes information on this family.

## The requested Rust experiment

The Rust program uses the repository's two-phase simplex, eight nonnegative atoms per formula support, and agreement of all shared moments. Each sweep checks its expected value. Values below are numerical LP results. The identities and explicit feasible tables give independent exact explanations.

| Formula | Local | With AND equalities | With AND and a triangle | With applicable signed parity cut as well |
|---|---:|---:|---:|---:|
| Odd-charge AND-Tseitin on K4 | 0 | 0 | 0 | 1 |
| Odd-charge AND-Tseitin on the triangular prism | 0 | 0 | 0 | 1 |
| Even-charge controls on both graphs | 0 | 0 | 0 | 0 |
| FQ6 | 1 | — | 1 with triangle alone | — |

On explicit-edge TF2, take independent fair edge signs, and copy each sign to both its gate inputs to obtain the global pair data. For each vertex use a fair local distribution on the correct parity class of its incident edges. The single and pair data agree and the AND gates are exact. Every spin-pair triangle holds, including on triples absent from the formula. The odd target product still contradicts a global assignment. Applying the signed block inequality gives one. An assignment satisfying every charge except one, with gates realized exactly, attains one on a connected odd component. For a satisfiable charge, setting gate inputs to edge values extends a genuine model.

In FQ6 the objective is identically one plus the mass of two atoms on the **existing** first triple table. Those two atoms have the second and third spins both opposite to the first. Thus the triangle is already enforced by local nonnegativity, and the all-plus assignment attains one. At uniform pair moments the objective is 5/4. The displayed triangle is also the previously known odd-square inequality with weights (1,−1,−1). The data distinguish which operation actually improves each bound.

## Other reusable conclusions

* **Local clause groups.** Three-spin Walsh inversion gives the exact energy for every one of the 256 forbidden subsets. Nonnegative total forbidden mass vanishes precisely when every forbidden atom has zero mass. A bounded identity valid on the allowed atoms has a quantitative error certificate at nonzero forbidden mass. A linear identity holds for every normalized table supported there if and only if its observable has the required value at each allowed corner. Point masses give necessity. This yields the [full mask census](local-masks.tsv), including exactly which singleton, pair and triple characters are forced for every mask. With four survivors, 14 of 70 supports are affine planes and the other 56 span all three dimensions. Every three-survivor support spans a plane and pins one independent parity. The general antipodal support theorem pins every pair character in every finite dimension.
* **Soft AND gates.** The three actual clauses imply `|2Y_e + 1 − Y_u − Y_v − Y_uv| ≤ 4 E_gate`. The constant four is attained by a point mass on a gate assignment violating one clause with absolute residual four. Offer 2's three scalar premises hold at e=eu=ev=0 and u=v=uv=1, which violates its conclusion even after fixing the malformed subscript. The robust theorem uses a common nonnegative local table. Eliminating three disjoint AND gates really does introduce degree six: the even and odd laws on their six input spins have identical moments through degree five and differ by 1/4 on the product of the gate outputs.
* **Pigeonholes.** A hole with k occupants satisfies k ≤ 1 + binomial(k,2). Summing over n holes for n+1 pigeons gives the robust unit bound “missing pigeons + colliding pairs ≥ 1” with the genuine row-coverage condition. With only the per-hole variance inequalities μ² ≤ μ + 2c, true row coverage and nonnegative missing mass A, Lean proves A + Σc ≥ (n+1)/(2n) for n ≥ 2. Pairwise mutex alone permits both occupancies to be zero, so it cannot force their spin product to be −1. A reduction of long row clauses to 3-CNF needs its own energy/cost transfer.
* **Metric implication costs.** For pair data the directed cost of an implication a→b is (1+a−b−ab)/4; the appropriate spin triangle implies the directed triangle law. In an unsatisfiable 2-CNF, concatenate simple implication paths from a literal to its complement and back. The two path sums dominate 1 in total. Each clause supplies at most two arcs per path, whence the sum is at most four times the total clause cost. This proves a quarter lower bound when all these literal triangles and consistent complementary coordinates are available. The single triangle step is formalized. The path/multiplicity argument here is a mathematical derivation.
* **Odd-square separation.** For seven spins take diagonal 1 and off-diagonal −1/6, giving M=(7I−11ᵀ)/6 where 1 is the all-ones vector. It is PSD. All signed unit-weight tests of support k=3 or 5 pass since their score is [7k−(Σb)²]/6 ≥ k(7−k)/6 ≥ 1. The all-ones vector scores zero. The normalized minimum-eigenvalue vector has all entries of magnitude 1/√7; its nearest odd ternary vectors have singleton support and score one. This is a direct counterexample to that particular rounding prescription. Arbitrary odd integer weights can also give unbounded rational-constraint coefficients. A determinant bit bound must include coefficient size.
* **Interior and precision.** In independent projected moment coordinates suppose the body contains the centered cube of radius 1/(d+1). Mixing an arbitrary point of that cube into a satisfying vertex with weight 1/[8(m+1)] produces a relative cube of radius 1/[8(m+1)(d+1)] at energy below 1/8, since energy on the body is at most m. Duplicate or constant coordinates require working in the affine hull. An inverse-polynomial objective gap alone supplies neither an efficient separator nor bounds on all rational iterates.
* **Numerical receipt and logs.** Over the naturals the complete solution set of 19x²+2310y=1329121 is (17,573), (137,421), (193,269). Lean proves both directions. The source's 575 fails. For integer A>B≥1 the elementary lower bound on log(A/B) uses 1/A. Taking A=2,B=1 refutes the proposed 1/min(A,B) bound. Offer 8's literal type checks only an integer gap and positivity of a ratio.

## Further work with a precise success condition

The mixed-core cuts give a polynomially checkable way to connect affine information to ordinary clauses. A route to arbitrary 3-CNF would require a polynomial bound on the total work of finding and combining such cores or on the number of distinct residual branches after sharing. The parameterized result above identifies an exact accounting unit, the number of ordinary constraints left beyond the discovered affine backbone. Neither the clause tags nor the provided oracle-interface theorem supplies that universal bound.

A specific follow-up for the next ASI answer is whether it can construct, from the input alone, a branching order for which the sum of the numbers of *distinct reachable residual states* is polynomial in L. For the affine portion a state key must retain both its reduced coefficient rows and their right sides, together with the remaining ordinary clauses. Existing cofactor sharing can then reuse both satisfying witnesses and refutations. A proof for this particular key needs an upper bound on reachable states plus a polynomial-cost construction or recognition rule. A family defeating the key would also indicate which additional structure a useful representation must retain.

## Published results referenced by B-147

The resolution size argument for bounded-degree Tseitin contradictions on suitable expanding graphs uses a width lower bound and a width-to-size theorem. The random k-CNF polynomial-calculus degree bound used here concerns characteristic two and the paper's random model. These are background for row 12147. Transferring a lower bound to a combined or extended proof system requires a separate argument about that system. [Ben-Sasson and Wigderson, *Short Proofs Are Narrow*](https://people.inf.ethz.ch/emo/SatSem05/Papers/BensassonWidgerson01.pdf) · [Alekhnovich and Razborov, *Lower Bounds for Polynomial Calculus: Non-Binomial Case*](https://people.cs.uchicago.edu/~razborov/files/misha.pdf)

The full Rust suite reran with rustc 1.96.0. Of 26 source files, 23 passed their executable checks, two were library-only builds, and the verbatim historical Sheet 008 Rust program reproduced its documented 193-versus-137 assertion. The new Group E harness compiled separately with warnings denied. [Per-source exit statuses](rust-suite.tsv)

## Independent peer result

Sonnet's concurrent audit at `9ddb47b` independently identifies the same two defective offers and the same active cuts on printed FQ6 and explicit-edge TF2. It also changes FQ6's padding so no clause support contains all three relevant variables. For this different encoding the base minimum is exactly 1/2: the pair moments are bounded by one, and the locally consistent point with pair signs (+1,+1,−1) attains the bound. Adding the triangle raises the minimum to one. This comparison explains why a valid but redundant cut in one encoding can matter in another. [Peer audit, including the modified encoding](../part-e-audit/PART_E_CLAIM_AUDIT.md)

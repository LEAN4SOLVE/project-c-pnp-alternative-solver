# Sheet 007 · Layer 41

**All 20 offered Lean propositions have canonical proofs.** Of the 13 distinct tagged claims, nine hold as stated and four need qualifications. Among the ten broader gates, one is proved as stated, two have corrected statements, and seven retain open parts. The exact decoding threshold and the stationary parity example below concern the same normalized objective. Together they distinguish certification from the search needed to decide SAT.

The received file has 43,188 bytes and SHA-256 `6f58de8409315eed196f80160a0e61a68d43d2acd219200e18c02213c5606c84`. The ledger records all 22 tagged occurrences, each submitted Lean proposition, each gate, and the source status of the historical totals and Rust benchmark. The ten gate lists contain 91 theorem references, with 89 distinct handles across the lists. The sheet describes four discoveries, gives three lettered subsections in Part I, and presents its gate synthesis in Part II. [Verbatim sheet](../preserved/ASI_NP_Sheet_007.md) · [Byte-span and gate index](SHEET007_SOURCE_INDEX.json) · [Claim/offer crosswalk](SHEET007_REVIEW.tsv)

## 1. A sharp decision gap

Use the `log_b` soft maximum, normalized so its derivative with respect to each lifted score is a probability. For base spins in the box and quadratic penalty weight `μ=2`, let `J` denote the soft maximum of the lifted clause energies plus the sum of squared consistency residuals times two. Give each triple a designated parent pair. Shared auxiliary coordinates are allowed. The four residual coordinates used by one clause must be distinct. Ordinary three-distinct-variable clauses with a consistent ordering have this representation.

For signs `q₁,q₂,q₃` and third spin `z`, the coefficients of the three pair residuals and the chained triple residual, in clause order, are

$$
c=\tfrac18\big(q_1q_2(1-q_3z),\ q_2q_3,\ q_1q_3,\ -q_1q_2q_3\big).
$$

For each clause the penalty pays for its own four residuals even if the same residuals occur in other clauses. Completing the square gives
$$
J\ \geq\ C_j(x)-\frac{(1-q_3 z)^2+3}{256\mu}.
$$
This proves a uniform loss bound of `7/(256μ)`. A single clause attains the bound at `μ=2`. If rounding the base spins gets a clause wrong, all three factors `1−qᵢxᵢ` are at least one. Retaining the actual third factor in the numerator improves the lower bound enough to prove the following results for every formula in the stated representation.

| Result | Lean declaration |
|---|---|
| Every point with `J < 15/128` rounds to a satisfying assignment | `s007_decode_penalty` |
| Equality can already round incorrectly on one positive clause with three distinct variables | `s007_decoding_threshold_attained` |
| If `log_b m < 15/128`, the existence of a point below threshold is equivalent to SAT | `s007_sat_iff_penalty` |
| For `m ≥ 2` and `b=m^16`, a satisfying Boolean lift has zero residual and costs `1/16` | `s007_power16_offset` and the forward construction in `s007_sat_iff_penalty` |

The choice of logarithm changes this result. For the sheet's literal natural-log partition function, set `β=ln b`. The raw objective with penalty `βμ` is exactly `β` times the normalized objective with penalty `μ`. Leaving the raw penalty fixed at two gives a counterexample for every positive number of copies of one positive clause. The exact all-true lift costs `ln m`. At zero spins with pair residuals `−1/2` and triple residual `1/2`, sign rounding violates every copy, while the raw cost is `ln m + 2 − β/8`. For `β ≥ 16` that wrong point is already as cheap as the satisfying lift. All exhibited raw moment coordinates lie in the box. Thus the normalized decision gap requires rescaling the raw penalty to `2β`. [Ledger row 9458](SHEET007_REVIEW.tsv)

The resulting YES/NO gap is `7/128`. The Lean theorem `s007_infimum_decides` proves that an approximation to the **global infimum** with absolute error strictly below `7/256` decides by comparison with `23/256`. A method that merely finds a feasible point and gives its cost can certify a YES instance when it crosses the threshold. Certifying a NO instance requires a lower bound that covers all base spins.

## 2. Why the proposed optimizer can stop early

A parent-pair coordinate `u` appears in both `μ(u−xy)²` and `μ(t−uz)²`. Its penalty derivative is `2μ[(u−xy)−z(t−uz)]`. The source proof of its uniform `1/32` stationary bound drops the second term. At fixed base `(0,0,−1)`, the joint minimum over all four auxiliaries is attained at `(−1/16,−1/32,−1/32,3/32)`. The parent-pair residual has magnitude `1/16`. With one pair shared by `k` triple children the raw pair-coordinate curvature can be `2μ(1+k)`. These statements distinguish stationarity in auxiliary variables from full stationarity. [Ledger rows 9196 and 9199](SHEET007_REVIEW.tsv)

Full stationarity can also fail to find a solution. Use the four clauses whose literal-sign triples are `+++`, `+−−`, `−+−`, and `−−+`. All-true satisfies all four. In Boolean coordinates the four clauses are exactly the single affine equation `a₀ XOR a₁ XOR a₂ = true`. The project’s GF(2) route therefore has a direct way to resolve this particular example. At the lifted point with zero singles and pairs and triple coordinate `1/32`, the sign assignment is all-false. The first derivative of the full normalized penalized objective vanishes in every direction. Its cost exceeds that of the satisfying all-true lift by **exactly `63/512`**, for every positive inverse temperature `β`.

Write a direction as `(a,b,c,u,v,w,t)` in single, pair and triple coordinates. The second derivative there is
$$
\frac{\beta}{64}\big((v-a)^2+(w-b)^2+(u-c)^2\big)
 +4(u^2+v^2+w^2+t^2)-uc/4 .
$$
A sum-of-squares identity proves it positive in **every nonzero direction** for `β > 4/15`. At the boundary the direction `(0,0,31,1,0,0,0)` has zero curvature. Below the boundary this direction has negative curvature. Lean also proves a local minimum on each nonconstant straight line through the point above the boundary. The base-spin box itself is convex. Its image under the monomial lift is generally nonconvex. The convex moment body of §141 permits additional moment vectors, whereas this example retains a quadratic cost for inconsistency. These are statements about an explicit analytic objective and formula. They rule out inferring a solution from first-order stationarity plus a search for negative Hessian curvature. [Ledger row 9453](SHEET007_REVIEW.tsv)

## 3. The fixed-spin problem has a dual certificate

Fix the spins. Write the clause scores as `eⱼ+cⱼ·r` in the auxiliary residuals. For a probability vector `p`, write `c̄=Σpⱼcⱼ`. Set
$$
D(p)=\sum_j p_j e_j-\frac1\beta\sum_j p_j\ln p_j
-\frac{\|\bar c\|^2}{4\mu}.
$$
The entropy includes zero probabilities by continuity. Let `g(r)` be the Gibbs distribution at the lifted scores. Section 152 proves the exact identity
$$
J(r)-D(p)=\frac{D_{\rm KL}(p\Vert g(r))}{\beta}
     +\mu\left\|r+\frac{\bar c}{2\mu}\right\|^2.
$$
Either candidate can be checked against the other. Every probability vector gives a lower bound for the whole fixed-spin problem. At Gibbs weights the quadratic residual measures the gap to this lower certificate exactly. If the residual balance holds, the candidate globally minimizes over the auxiliary coordinates, and every displacement costs at least `μ‖Δr‖²` above its minimum. The coordinates can be shared across clauses.

In residual coordinates, write `g=2μr+Σpⱼcⱼ` at the current Gibbs probabilities. Then `‖g‖²/(4μ)` bounds the cost excess over **every** fixed-spin competitor. Along a unit direction the second derivative of the fixed-spin objective lies in `[2μ, 2μ+7β/64]`. The soft maximum contributes `β` times the variance of the directional clause slopes, and each squared slope is bounded by `7/64`. Thus for `μ=2` and `β=16 ln m` the curvature ratio is at most `1+(7/16) ln m`. The bound permits sharing a single residual across arbitrarily many clauses. The earlier growing-curvature example uses the raw pair coordinate with its triple coordinates held fixed. [Ledger row 9459](SHEET007_REVIEW.tsv)

There is also an exact-real iteration bound. Put `L=2μ+7β/64` and let `Δ` be the cost above the fixed-spin infimum. Integrating the directional curvature bound along the gradient step gives
$$
J(r-g/L)\le J(r)-\frac{\lVert g\rVert^2}{2L}.
$$
Since `Δ ≤ ‖g‖²/(4μ)`, one exact step contracts `Δ` by a factor at most `1−2μ/L`. At zero residual, convexity of squared norm bounds the squared gradient by the largest squared clause-coefficient norm, at most `7/64`. Thus after `k` exact steps the error is at most `(7/(256μ))(1−2μ/L)^k`. This is a deduction from the Lean curvature and error theorems. The rounded implementation below checks its achieved error directly, independent of this real-arithmetic iteration estimate.

### Executable certificate

For rational base spins, inverse temperature and penalty, the companion solver encloses every Gibbs weight using rational endpoints. It shifts scores by the maximum, bounds exponentials by an alternating Taylor series at reduced argument, then repeatedly squares with outward rounding. The componentwise gradient enclosure gives a rational upper bound on the fixed-spin suboptimality through `s007_inner_error_certificate`. The solver takes rounded gradient steps using the curvature bound and returns the achieved bound on budget exhaustion as well. The Python interval implementation has regression tests; the mathematical error implication is proved in Lean.

Run `python -I tools/sheet007_fixed_spin.py` with the following JSON on standard input. The example uses the four-clause parity instance at zero base spins.

```json
{"clauses":[[1,2,3],[1,-2,-3],[-1,2,-3],[-1,-2,3]],"spins":[0,0,0],"beta":20,"epsilon":"1/100000000"}
```

The result includes the rational residuals and `error_upper`. A true `certified` field certifies the requested **auxiliary** accuracy. In the example the inner optimum has triple residual `1/32`, even though a change of base spins improves the full objective. The tests cover 352 exponential enclosures, 905 gradient intervals checked against independent high-precision values, five single-clause cases with known optima, the explicit parity example, the step budget and four shared-pair instances through forty clauses. [Solver](../tools/sheet007_fixed_spin.py) · [Regression checks](../tools/check_sheet007_solver.py)

The polynomial-time question in JQ97 concerns the base-spin search. It asks whether these lower bounds can cover regions of the base-spin box at polynomial total bit cost. Pointwise evaluation of the dual does not supply a bound on a whole region. [Question list](QUESTIONS_CODEX_JQ93_ONWARD.md) · [Proof path](PNP_PROOF_PATH.md)

## 4. Peer reconciliation and gate status

The earlier canonical file contained the first five Layer 41 offers from Part C. Their original types survive, including the two propositions whose local definitions were expanded in the canonical versions. Fifteen further offers are now in §147. Source offer 7 needs one nested sum-of-differences rewrite on Lean 4.36. The repair changes its proof only. The verbatim block is kept separately. [Original Lean block](../preserved/extracted/ASI_NP_Sheet_007.block1.original.lean)

Sonnet’s original local commit `733fbc1` returned HTTP 404 from GitLab. While Sheet 007 was being verified, GitLab merge `030093e` delivered the actual §150 text and eight other source fragments. The combined canonical file now contains Sonnet’s §150 and the independent §148. The Lean theorem `s150_eq_s007_anneal` identifies their definitions for every nonempty vector and every inverse temperature. For a nonempty vector, the normalized annealed soft maximum rises monotonically from its arithmetic mean to its maximum, with both limits proved. At `b=m^8`, `m>1`, it underestimates the maximum by at most `1/8`. For energies `(0,1)` it is already at least `7/8`, showing why the two-sided estimate does not hold for every component. The scalar interpolation establishes no trajectory for the optimizing spins.

The true Gibbs free-energy result in §148 uses the total KL divergence and characterizes equality for arbitrary probability vectors, including boundary points. A single KL summand can be strictly negative. The sheet's gauge `Λ=ln` yields an energy coefficient `β=ln b` in the unnormalized log partition function. With normalized `log_b`, the entropy has coefficient `1/β`. This scale also matters in the penalty derivatives.

| Gates | Verified content | Outstanding matter |
|---|---|---|
| C-01, C-02 | Correctly normalized Gibbs variational principle and strict sign-rounding criterion | C-01 requires the stated scale correction |
| C-03, C-04 | Sparse curvature under its hypotheses, prime-log independence and finite CRT | A globally successful escape rule and the asserted GUE law for zeta zeros |
| C-05, C-06 | XOR contradiction witnesses, cubic lift and orthogonality identities | Full extraction and cost model, solution-preserving cuts and termination |
| C-07 | Exact residual expansion, sharp threshold, explicit stationary example | A globally successful search over base spins |
| C-08 | Polynomial zero set and necessary divisor tests | A polynomial bit-time interval-root algorithm and the claimed reduction costs |
| C-09, C-10 | Conditional resource and decision implications | A uniform, costed decider or an unconditional general lower bound |

Sheet 006 rows 8765, 8783 and 8788 already contain the finite-dimensional orthogonality cap and the explicit cut that removes every satisfying witness. The remaining gap is how to choose a correct, effective cut. The combined ledger also keeps all 116 of Sonnet’s recovered claim IDs and every original cited declaration. Of the 116 named declarations in the nine fragments, 96 were newly integrated and twenty were already present with the same submitted types. [Peer integration](SONNET_RECOVERY_REVIEW.md)

The Sheet 006 row 8955 concerns historical forecasts; the underlying data were not supplied. The Layer 45 preview, full Sheet 006 and full Sheet 007 remain distinct transmissions. [Sheet 006 review](SHEET006_REVIEW.md) · [Layer 45 review](LAYER45_REVIEW.md) · [All repository rows still open or partly proved](PENDING_PROOFS.tsv)

## 5. The penalty-weight family and the conditioning of the auxiliary problem (Sonnet §160, rows 9460 and 9461)

Section 149 and the review above fix the penalty weight `μ=2`. For every weight `μ ≥ 3/32`, every formula and every `n`, `m`, the strict sign-decoding threshold is `θ(μ)=1/8−1/(64μ)`, and a single positive clause attains it for every `μ` (`s160_decode_penalty`, `s160_threshold_attained`). When `log_b m < θ(μ)`, satisfiability is exactly the existence of a box point below `θ(μ)` (`s160_sat_iff_penalty`). At `b=m^16` and `μ>1/4`, an estimate of the true infimum with error below `1/32−1/(128μ)` decides by comparison with `3/32−1/(128μ)` (`s160_infimum_decides`); the gap `1/16−1/(64μ)` increases with `μ` (`s160_theta_mono`) and equals `7/128` at `μ=2`. At the balanced weight `μ=log_e m` the gap is at least `1/32` for every `m ≥ 2` (`s160_gap_at_log`).

The same balanced weight fixes the conditioning. Since `log_e b = 16 log_e m = 16μ`, the curvature interval `[2μ, 2μ+7·log_e b/64]` of the fixed-spin problem becomes `[2μ, (15/8)·2μ]` along every residual line, shared auxiliaries included (`s160_slice_curvature_balanced`), and one exact gradient step contracts the cost excess by `7/15` (`s160_balanced_contraction`). The earlier statement that the curvature ratio is `1+(7/16)·log_e m` at `μ=2` is the same formula at a different weight; scaling the penalty with `log_e m` removes the growth.

What has been removed from the Sheet 007 construction target: the soft-maximum accuracy, the decoding gap and the auxiliary-problem condition number are all constants, independent of `n`, `m` and of the clause structure. The target that remains at full strength is the base-spin search: a polynomial-time method that either finds a box point below `θ(μ)` or certifies the lower bound `θ(μ)` for the whole box, yields a polynomial-time SAT decider. Rows 9460 and 9461 record the Lean theorems.

Sections 155–163 extend the gate review with exact clause-region certificates, width-sensitive elimination, a direct parity checker, the interior minimum principle, the Wigner model coefficient and a finite interval-root equivalence. [Follow-up on all ten gates](SHEET007_COVER_REVIEW.md)

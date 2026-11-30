# Sheet 007 follow-up on JQ97

A 3-CNF with m clauses specifies its candidate dual cover directly. For clause j, intersect the spin box with the three closed half-boxes on which its literals have the wrong sign. Store the clause index as the unit simplex multiplier. At a zero spin both signs admit the boundary. There are at most m regions, at most three signed coordinates per region, and the only endpoints are −1, 0 and 1. The construction also makes sense for a satisfiable formula. In that case a satisfying Boolean vertex witnesses a hole.

## The local inequality

Write t for the third wrong-sign factor, so 1 ≤ t ≤ 2, and a,d for the first two factors, both at least one. In the project's normalized dual at μ = 2 the unit mass at j has value

$$
  a d t / 8 - (t^2+3)/512 \;\ge\; 15/128 \;>\; 23/256.
$$

The identity holds with shared auxiliary coordinates across clauses, assuming the four residual slots within each clause have distinct indices. The multiplier is rational and independent of the spin throughout its region. It works for every positive inverse temperature. The satisfiable comparison of 1/16 uses the project's calibration b = m^16 with m ≥ 2. Lean proves the region count, the dual identity, weak duality with the primal on every residual fiber, and coverage of the whole closed spin box exactly when the formula is unsatisfiable. See ledger rows 9601–9602.

## All positive penalty weights

Sonnet’s concurrent §160 proves the sharp threshold for weights μ ≥ 3/32. Section 163 identifies the other endpoint and combines the two. The sharp sign-rounding threshold on the normalized objective at every μ > 0 is

$$
T(μ)=\min\left(\frac18-\frac{1}{64μ},\;\frac14-\frac{7}{256μ}\right).
$$

On a closed clause region the wrong third factor ranges from 1 to 2. The two endpoint values cross at μ = 3/32. The explicit clause multiplier certifies T(μ) throughout the region and sign rounding succeeds strictly below it. Both endpoint values occur for one positive clause on three distinct variables. Its two witness spin vectors are (0,0,0) and (0,0,−1). For μ ≤ 3/32 the second endpoint gives the sharp value; this can be negative. A positive decision gap above the satisfying offset 1/16 at b = m^16 requires μ > 1/4. See rows 9460–9461 and 9611. The threshold family explains why the sheet can use μ = 2: it gives a positive constant gap with simple rational bounds. Other weights also work. The balanced weight μ = log m improves the residual conditioning; selecting a global coverage certificate remains a separate algorithmic task.

## Certifying the union

A complementary pair of signed boxes can cover their resolvent. A backward-reference DAG ending in the empty set of sign restrictions therefore certifies the entire domain. Variable elimination is complete. For a supplied order, let w be the largest number of other variables in the active clauses containing the current pivot. After tautology removal and deduplication, each other variable has three states inside a clause. At each pivot there are at most 9^w candidate pairs and 3^w distinct new consistent clauses. With n pivots this gives at most n·9^w pairs, and at most m+n·3^w nodes including input clauses. Scans, explicit signed sets and parent indices have polynomial overhead in these quantities and the explicit input dimensions. Thus an order with w logarithmic in input size gives a polynomial construction. Given only an arbitrary formula the complete fallback may take exponential time. Lean bounds candidate pairs and distinct outputs. Its replay theorem also allows redundant sound joins. The Python checker requires both complementary pivot literals at each resolution step, as used by the elimination constructor. Python execution is cross-checked by enumeration and independent witness replay. See rows 9602–9604.

A proposed cut on k Boolean coordinates can be checked by adding at most 2^k boxes describing the retained predicate. The augmented system covers exactly when every model of the original formula satisfies that predicate. This supplies an independently checkable safety condition for Boolean witnesses, including parity predicates. Progress and a polynomial sequence of chosen cuts remain additional obligations. See row 9605.

Pure resolution has an established limitation here. Odd-charge Tseitin formulas on connected trivalent expanders require exponentially long resolution proofs. This applies directly to the executable's ordinary resolution certificates. The project records this lower bound as published mathematics. [Ben-Sasson and Wigderson, Lemma 4.2 and Corollary 4.5](https://people.inf.ethz.ch/emo/SatSem05/Papers/BensassonWidgerson01.pdf)

The second certificate type addresses that family directly. Verify the four forbidden Boolean patterns for every claimed parity triple against the original clauses. If each variable occurs an even number of times in the selected triples and the right-hand sides sum to one modulo two, summing the equations gives a contradiction. Sign rounding transfers this proof to the whole real cover. In particular, for a trivalent graph with odd total charge, selecting all vertex blocks uses one triple per vertex and counts every edge twice. The executable finds dependencies by Gaussian elimination with provenance on the explicit complete triples. For a consistent system it back-substitutes in ascending pivot order and checks the assignment against every original clause. This decides both outcomes in polynomial time when the input is a conjunction of complete three-variable parity blocks. On mixed inputs a failed candidate goes to elimination. More general implications of arbitrary CNFs remain outside this extraction procedure. See row 9610.

## How many fixed multipliers can be necessary?

At a Boolean point violating just clause j, the normalized dual of a fixed multiplier p is at most p[j] + 1/16 at β = 16 log m. The entropy allowance is at most log(m)/β, and the square penalty in the dual is nonnegative. Consequently certification above 23/256 requires p[j] > 7/256. Unit total mass limits a fixed multiplier to 36 distinct isolated violations. An unsatisfiable chain of implications with opposite forced endpoints realizes every clause as a unique violation, by setting a prefix of variables true. In this family q fixed multipliers require m ≤ 36q. The m-region construction thus has linear size of the correct order in this certificate model. The Lean chain uses repeated slots for unit and binary clauses. The executable tests a separate exact-three-distinct-variable padding. See row 9606.

The spin box itself is convex. Its moment image fails convexity as soon as two distinct spin coordinates exist. The midpoint of the all-positive and all-negative lifts has zero singleton moments and pair moment one, which no product lift realizes. This corrects the interpretation previously attached to §141. The segment theorem there concerns the full convex moment body.

## Other Sheet 007 gates

| Gate | Advance | Remaining mathematical or implementation claim |
|---|---|---|
| C-01, C-02 | Previous normalized variational and rounding results retained | The normalization conditions remain part of the statements |
| C-03 | A local minimum on a full open rectangle forces a separately affine function to be constant everywhere. Every interior point of a nonconstant distinct-slot clause energy therefore has arbitrarily close strict descent | Finding a quantitatively large feasible move for the proposed nonlinear dynamics |
| C-04 | For the stated Wigner density, the cumulative mass divided by ε³ tends to 32/(3π²). An explicit fifth-order error follows from the Gaussian bound | A spacing law for actual zeta zeros |
| C-05 | Direct parity-block certificates and a constructive extractor for explicit complete triples | General extraction and the claimed end-to-end packed implementation bound |
| C-06 | Checkable Boolean cut safety and exact elimination cofactors | Adaptive selection with polynomial total cost |
| C-07 | Exact regionwise dual certificates and fixed-multiplier capacity | A fast coverage decision on every input |
| C-08 | The equation ax²+by=g over the closed integer interval [L,U], b>0, has an exact prime-power test on at most min(b,U+1−L) consecutive candidates, with truncated natural subtraction | Polynomial bit time for binary-encoded intervals and moduli, including the claimed reduction |
| C-09 | An executable decider with independently replayable answers and width-sensitive work bounds | A general uniform polynomial implementation in the proposed machine model |
| C-10 | Either geometric resolution or a parity obstruction proves the same continuous lower bound | A uniform polynomial-cost procedure deciding every instance |

The source extraction, all 20 submitted theorem statements, all 10 gate labels and the source bytes remain available in the original review. Repository-wide partial and open rows are generated from the canonical Lean ledger. [Source review](SHEET007_REVIEW.md) · [Pending claims](PENDING_PROOFS.tsv)

## Refined proof path

For arbitrary input, generate the clause boxes. A checked satisfying assignment directly gives the low-cost lift. A checked cover gives the high-cost bound and certifies unsatisfiability. Explicit parity extraction and bounded-width elimination now implement two sufficient cases. To finish the positive path, give a deterministic procedure with polynomial bit cost on every input which either finds a satisfying vertex or establishes coverage. Polynomial-size UNSAT certificates without a polynomial-time constructor would be a different milestone. JQ97 remains the existing question addressing this gap. [Question record](QUESTIONS_CODEX_JQ93_ONWARD.md)

## Reproduce the executable checks

Run `python3 -IB tools/check_sheet007_cover.py` from the repository root. The test compares results against exhaustive assignment enumeration for 2,048 two-variable formulas and 400 seeded formulas. It checks all 256 subsets of the eight signed three-variable clauses on the full ternary spin grid, including every zero-coordinate boundary. It also exercises empty inputs, both outcomes, width cutoffs, incorrect proof references, corrupted parity witnesses and arbitrary variable orders. A 258-variable padded implication chain has 518 genuine 3-clauses, yields 1,027 resolution steps and attempts 2,061 pairs at width three. A 192-variable circular ladder with 512 clauses has a direct 128-row parity certificate. These examples exercise different proof systems. [Constructor and independent checker](../tools/sheet007_clause_cover.py)

For C-08 the integer witness finder checks divisibility by the full modulus directly. It returns the least admissible x and its y, and caps the upper endpoint by an integer square root when a is positive. The tests compare all 15,120 small parameter tuples against independent two-coordinate enumeration. Runtime depends on the number of scanned candidates. [Interval witness finder](../tools/sheet007_interval_root.py)

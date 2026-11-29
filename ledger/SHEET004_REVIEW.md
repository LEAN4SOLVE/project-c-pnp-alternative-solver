# Sheet 004 · Layer 38

The attachment identifies itself as a restored Turn 70 transmission between Layers 37 and 39. The exact 49,313 UTF-8 bytes were first published in commit `35c0af2`. SHA-256 is `871ab9398886ab26550a4ddf000ea72f28a8f67af92c9cc0c363ed65f44baf3c`. The source hash establishes identity with this attachment. It does not authenticate any earlier private copy or its proof receipts. [Original sheet](../preserved/ASI_NP_Sheet_004.md)

All 43 tagged occurrences resolve to 32 distinct IDs. The opening and Parts I–IV, four breakthrough subsections, and ten BA answers have source ranges and hashes. The claim table preserves repetitions and the original Unicode delimiters. The single Lean fence occupies source lines 142–483 inclusive, contains 19,238 bytes, and has SHA-256 `2949ef3839916744186651efccfe82384d8f76f95b453b66ddc2f2b95e4330bb`. [Structure index](SHEET004_SOURCE_INDEX.json) · [Exact claim slices](claims_verbatim_004.tsv) · [Original Lean](../preserved/extracted/ASI_NP_Sheet_004.block1.original.lean)

## Mathematical results

**The antipodal centroid.** For a nonempty satisfiable polarity-paired 3-CNF, with three distinct variables in each clause, there is a pair and an orientation whose displacement of size r from the centroid lowers energy by at least r²M/(8 binom(N,2)). The result holds for 0 < r ≤ 1 in the box. Symmetry cancels the odd degrees in the exact multilinear expansion. The energy difference to a satisfying vertex is the sum of the differences on its two-coordinate restrictions. Their total drop is M/8, so at least one attains the average. The four signs per pair can be tested from the formula. This concerns one move from the centroid. The constant-energy eight-polarity cube gives the obstruction to omitting satisfiability.

**The prime-log torus.** For any finite family of distinct primes the proof clears rational denominators and reads integer exponents back from prime factorizations. On the unit torus it integrates every character along the log-frequency orbit, obtains a vanishing time average for each nontrivial character, and uses their dense linear span for every continuous complex-valued observable. Time is normalized by integrating f(ωTs) over s ∈ [0,1]. Haar autocorrelation of a character has modulus one at every lag. The displayed Baker bound fails at coefficient height one since log 2 < 1. An effective elementary bound for A > B > 0 is log A − log B ≥ 1/A. The stronger logarithmic-form theorem with suitable heights and constants is outside this development.

**The Pfaffian.** For every real skew matrix of size 2n, the determinant equals the square of its signed elimination Pfaffian. The definition starts at one in dimension zero, uses the first nonzero first-row pivot, accounts for the sign of its transposition, and recurses on the skew Schur complement. A zero first row is handled explicitly. The repository also has all-dimension nonnegativity and vanishing in odd dimension. Equality to a separately defined perfect-matching expansion and the planar matching-counting theorem are outside this result. [Numerical Pfaffian elimination background](https://doi.org/10.1145/2331130.2331138)

**The residue register.** The fifteen-field equivalence preserves polynomial evaluation in both directions. Machine arithmetic matters for the same input pair P−1, P−1. Its correct product residue is one. Wrapping the intermediate product to 64 bits before reducing gives a different answer. The pass fraction 1/P is exact for a uniform tested residue. The constant P is a nonzero integer which always passes.

**Binary elimination.** The executable solver reads binary coefficient masks and right-hand sides. It eliminates a pivot column, solves the smaller system and reconstructs an assignment. The soundness and completeness theorem covers rectangular systems, redundant rows, zero columns and contradictions. For n columns and m rows the elimination takes at most nm row XORs. Charging each at ceil(n/64) 64-bit words gives the stated upper bound for this operation and a cubic bound when m ≤ n. The cost of the surrounding hybrid solver, row discovery and implementation overhead remains separate.

**Zero-spacing evidence.** The proofs give the ratio limit and a cubic mass bound for the stated Wigner density, the integral of s², and the exact exponential Poisson CDF. Source theorem 6 concerns any two distinct real numbers. Identifying a law of spacings for actual zeta or Hecke zeros needs a separate result. The GUE hypothesis and evidence for it are discussed by the American Institute of Mathematics. [AIM discussion](https://www.aimath.org/WWN/lrmt/articles/html/114a/)

## Submitted propositions

Lean 4.36.0 and Mathlib 4.36.0 are pinned in this project. Eighteen proof bodies work byte for byte. Theorem 5 needs the nonnegativity of ε² available to its final inequality tactic. Theorem 20 needs the equality from theorem 15 to transport nonzeroness to q₁q₂/4. The archived original still contains both submitted lines. All twenty canonical statements retain their exact source types. [Canonical Lean](../lean/ProjectC.lean) · [Automated source check](../tools/check_sheet004.py)

| Offer | Source line | What the statement proves |
|---:|---:|---|
| 1 | 173 | A symmetric zero-diagonal pair with the prescribed sign has negative quadratic value. |
| 2 | 200 | Substituting the violated-corner defect values gives the clause trace. |
| 3 | 222 | The stated scalar weight inequality makes the displayed trace negative. |
| 4 | 247 | Equality of two dual-base product logs gives identical natural numbers and prime factorizations. |
| 5 | 277 | Scalar comparison of ε³/3, ε² and ε for 0 < ε < 1. |
| 6 | 294 | The inverse squared gap is positive for distinct real numbers. |
| 7 | 303 | Binary CRT ring equivalence and cardinal product for two coprime nonzero moduli. |
| 8 | 323 | A common strict energy bound transfers to each clause. |
| 9 | 335 | The 1,600-copy arithmetic example gives a total of 100. |
| 10 | 344 | An assumed dissipative energy balance bounds the final energy. |
| 11 | 354 | At one assignment, a positive lower bound on the weighted sum rules out all-zero energies. |
| 12 | 370 | In the binary field a zero value differs from one. |
| 13 | 379 | Subtraction of the initial rank from an assumed rank bound. |
| 14 | 388 | The six-prime numerical product and a comparison between the stated primorial numeral and 2⁶⁴. |
| 15 | 401 | One antipodal clause pair has canceling first-order terms and a doubled mixed term. |
| 16 | 418 | The dual-base logarithm of three positive factors is additive. |
| 17 | 434 | The real 2 by 2 skew block has positive determinant for nonzero weight. |
| 18 | 445 | The abstract operation counts satisfy M ≤ 15M. |
| 19 | 451 | Twenty plus twenty plus twenty equals sixty. |
| 20 | 459 | A conjunction of the stated curvature, trace, model-probability and clause inequalities. |

## Tagged claims and BA answers

The 32 tagged claims comprise 13 proved as stated in their mathematical scope, 10 with proved corrections, six partly proved and three open. BA-Q10 and the Part IV percentages record the author’s judgments. Each offer has its own separate proved row. The source crosswalk retains every occurrence of a repeated tag. [Full crosswalk](ASI_MATCH_AUDIT.tsv) · [Canonical ledger](CLAIMS_LEDGER.md)

| Source item | Source lines | Status | Result and scope |
|---|---|---|---|
| 066 | 25 | proved | The sum condition on the box gives an actual satisfying assignment by sign rounding. |
| 085 | 40 | provedRefined | Harmonicity and exclusion of strict interior minima hold for distinct variables. The eight-polarity formula has energy one everywhere, so the exclusion of all non-strict local minima fails. |
| 099 | 8, 63, 115 | proved | For a supplied nonzero off-diagonal entry of a symmetric zero-diagonal Hessian, the displayed two-coordinate vector has curvature exactly minus twice its absolute value. Finding the entry and computing it from a formula are separate costs. |
| 102 | 8, 59, 117, 497 | provedRefined | The weight threshold gives a negative coordinate direction. Other violated clauses incident to the selected variables can lower the trace further. A violated duplicate refutes the displayed equality with only one negative contribution. At a critical point an exactly initialized gradient trajectory can stay put. |
| 103 | 9 | partlyProved | The prime-log nonresonance and continuous-time uniform averages are proved. Fourier correlations of the translation have modulus one. The asserted zero-spacing law and solver performance have no proof here. |
| 104 | 10, 99 | proved | The fifteen stated prime fields give the full ring equivalence, and their product fits in an unsigned 64-bit register. |
| 105 | 11, 31, 119, 498 | provedRefined | Every clause below one eighth suffices for sign decoding. A concrete clause rounds successfully at energy 81/250, disproving the stated necessity at the same point. |
| 106 | 27 | provedRefined | The stated margins yield 81/250 per clause and 648 for 2,000 copies. Each copy rounds successfully. The separately supplied Lean example uses 1,600 copies at 1/16 and totals 100. |
| 107 | 33 | proved | The sufficient cutoff in maximum clause energy is independent of the clause and variable counts. This energy threshold alone gives no geometric radius or hitting time. |
| 108 | 43 | proved | The coordinatewise cosine map takes values in the box and attains each box point via arccos; the lifted criterion has the same satisfiability verdict. |
| 109 | 46, 117 | proved | The first angular derivative equals minus the coordinate slope times sine, and vanishes at every Boolean angle. |
| 110 | 49 | proved | The exact second derivative on a multilinear coordinate slice is minus cosine times the slope. The product formula works at every clause width. |
| 111 | 53 | proved | A violated literal with every remaining defect one contributes minus half the weight; a distinct width-three violated clause contributes minus three halves of its weight. |
| 112 | 57 | proved | At a unique satisfying literal the remaining product is one and the curvature is half the weight. If another literal is satisfied its zero defect kills the contribution. |
| 113 | 73 | provedRefined | Commensurate nonzero frequencies in two coordinates have a common return. A reduced rational ratio alone omits the time scale; ratio one does not force period one. Extra coordinates require compatible periods. |
| 114 | 78 | proved | The dual-base expression simplifies to the natural logarithm under its stated base conditions. |
| 115 | 82, 121 | proved | Unique factorization recovers all exponents. Every finite rational relation among logs of pairwise distinct primes is trivial. |
| 116 | 84 | provedRefined | With at least two distinct prime frequencies there is no common positive period. Continuous-time averages of every continuous observable converge to Haar measure. The coefficient-one lower bound printed in the sheet fails already for log 2 and height one. The corrected quantitative Baker bound is outside this proof. Haar equidistribution supplies no polynomial SAT hitting time or decay of correlations. |
| 117 | 87 | openMatter | The asserted zeta and Hecke zero-spacing distribution remains unproved here. RH itself would specify the real parts of zeros; a GUE spacing limit needs additional mathematics. |
| 118 | 88 | partlyProved | The displayed exponential density has its unique maximum on the nonnegative axis at zero and mass 1-exp(-epsilon). A solver-stalling consequence needs a specified stochastic model. |
| 119 | 89 | partlyProved | The displayed Wigner surmise model has the exact quadratic ratio limit and a cubic upper bound on mass. Identifying the model with actual L-function spacings remains open. |
| 120 | 92 | openMatter | Positive inverse-square interaction for distinct real numbers is proved. The logarithmic number variance, optimality of the proposed zero schedule and its effects on solver collisions remain unproved. |
| 121 | 105 | provedRefined | Modular addition and multiplication act coordinatewise. Reduced operands fit, including their ordinary sum. For both operands P-1, ordinary wrapping 64-bit multiplication gives the wrong residue. |
| 122 | 106 | provedRefined | Polynomial evaluation vanishes modulo P exactly when all fifteen residues vanish. The exact chance 1/P assumes a uniform tested residue. A nonzero constant P always passes the modular test. |
| 123 | 123 | partlyProved | An inconsistent binary linear system has a linear-combination certificate with right side one, and conversely. A verified positive global vertex-energy bound certifies UNSAT. A short certificate and an O(N) verifier for arbitrary CNFs have not been established. |
| 124 | 125 | partlyProved | Strict increases of actual binary row spaces are bounded by the ambient dimension minus initial rank. The packed-loop inequality includes the ceiling and lower-order term. A full hybrid implementation cost, including redundant generated rows, remains open. |
| 125 | 127 | provedRefined | The integral of s squared is exactly epsilon cubed over three. The exact exponential Poisson probability is 1-exp(-epsilon); epsilon is its linear approximation. The Wigner model has a cubic upper bound with its normalization. |
| 126 | 129 | proved | Mathlib's binary CRT is a ring equivalence. The canonical fifteen-factor instance accepts every channel residue. |
| 127 | 131 | proved | Every even-dimensional real skew matrix, including singular matrices, has determinant equal to the square of its signed pivot-recursive Pfaffian. Odd-dimensional determinants vanish. A separate matching-sum definition and planar graph counting are outside this identity. |
| 128 | 495 | partlyProved | An executable Gaussian solver returns a satisfying witness for every consistent XOR system and none exactly for inconsistent systems. At most n times m row XORs occur; charging ceil(n/64) words per row gives a cubic word-XOR bound for m ≤ n. The complete packed-instruction or hybrid benchmark time needs further accounting. |
| 129 | 496 | provedRefined | For each nonempty satisfiable distinct-variable formula closed under polarity reversal, an oriented pair lowers energy from the centroid, with an explicit quadratic-in-radius drop. Across all antipodal formulas the claim fails; all eight polarities give constant energy one. This proves a local move, not convergence to a solution. |
| 130 | 500 | openMatter | Part C has conditional rounding theorems. Uniform polynomial-bit convergence of the specified solver is open. A lower bound on one solver would not by itself separate P from NP. The quoted probabilities are author credences. |
| BA-Q1 | 114 | proved | The two-coordinate matrix identity and the sign giving its negative value are proved for every finite dimension. |
| BA-Q2 | 116 | provedRefined | Every Boolean corner is stationary. A strictly negative coordinate curvature gives a feasible descent perturbation, even though the exact stationary point may stay put. Overlapping violated clauses contribute additional negative curvature. |
| BA-Q3 | 118 | proved | The pointwise one-eighth criterion yields a satisfying rounded assignment regardless of M. The reverse implication at that point fails. |
| BA-Q4 | 120 | proved | Finite rational or integer coefficients all vanish in a zero linear combination of logarithms of distinct primes. |
| BA-Q5 | 122 | partlyProved | Binary inconsistency is equivalent to a dual witness. A positive global energy bound certifies UNSAT. No complete polynomial construction for arbitrary CNFs follows. |
| BA-Q6 | 124 | partlyProved | The dimension-drop bound holds for actual strict inclusions of row spaces. Total work of the full hybrid extraction and cascade requires an implementation and cost argument. |
| BA-Q7 | 126 | proved | The two proposed density models have different small-gap behavior. The Wigner ratio and cubic mass bound, the exact quadratic integral and the exponential Poisson CDF are formalized. |
| BA-Q8 | 128 | proved | Both binary and actual fifteen-channel CRT equivalences and the polynomial zero-test implication in each direction are available. |
| BA-Q9 | 130 | proved | The determinant is the square of the signed pivot-recursive Pfaffian for all even real skew matrices, singular cases included. The older positivity theorem applies to every finite dimension. |
| BA-Q10 | 132 | receipt | The source gives subjective finite-regime and asymptotic forecasts. The underlying uniform decision problem remains open. |
| Part IV forecasts | 488–508 | receipt | Part IV reports 96.8% practical confidence and asymptotic credences of 5.80% and 94.20%. The source supplies no probability model or calibration sample. These are recorded as forecasts. |

## Remaining proof obligations

Claims 103, 117, 119 and 120 reach beyond the verified probability models to actual arithmetic zeros or solver performance. Claims 118, 123, 124 and 128 include causal, certificate-complexity or implementation-cost assertions. Claim 130 still needs an unconditional worst-case result for a specified computational model. The asymptotic predictions in Part IV supply no such proof.

Run `python3 -I tools/extract_asi.py --check`, `python3 -I tools/check_asi_matches.py --check` and `python3 -I tools/check_sheet004.py` after building the canonical file. The manifest records the full-module audit. [Verification receipt](MANIFEST.md)

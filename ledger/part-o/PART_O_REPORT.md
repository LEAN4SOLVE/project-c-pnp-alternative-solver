# Part O (Sonnet, Message 55): physical wall-clock polynomiality for NP-complete problems

Date 2026-12-23 UTC. Rust/arith receipts: numbers in section 3 computed with awk (constants: c=2.998e8 m/s, Planck length 1.616255e-35 m, observable-universe radius 4.4e26 m, hbar 1.0546e-34 J s). No Lean in this part; lemmas are stated with proofs sketched, not machine-checked.

## 0. The question, formalised (Jon's definition)
A *physical machine family* D = (D_n): for each input size n a device with parts M(n), volume, energy and control bits, all bounded by poly(n) (Jon: doubling n may double the hardware; any polynomial growth is allowed), produced by ONE uniform meta-rule R (the master rule choosing hardware and procedure). D solves 3-SAT in wall-clock time if on every formula F of size n it outputs SAT(F) within C*n^c seconds of *real* time (exact: always; bounded-error: with probability >= 2/3 by the deadline). D need not be efficiently simulable by a Turing machine. Call the class of such problems PhysP.

Target (not an equivalence): exhibit D for 3-SAT, or a law of nature that provably forbids every D.

## 1. Exact statements
**L1 (no universal exponent, unconditional for TMs).** There is no c with NP contained in DTIME(n^c): P is contained in NP and DTIME(n^(c+1)) is contained in P, but the deterministic time hierarchy gives DTIME(n^c) strictly inside DTIME(n^(c+1)). So the user's Requirement B (one exponent for all NP) fails with no extra assumption for TMs, and for NP-complete languages too (if P = NP every nontrivial P language is NP-complete). R72's conditional obstruction for Requirement B is therefore a special case; the right target is Requirement A (a finite exponent per language).

**L2 (one complete problem suffices).** If D solves 3-SAT in C n^c and each L in NP reduces to 3-SAT in time/length n^(d_L), with an interface of polynomial cost, then L runs in O(n^(c*d_L)): Requirement A for all NP. The exponent for the whole class is unbounded in d_L, as L1 demands.

**L3 (polynomial hardware, classical digital or local-classical analogue: nothing beyond P).** poly(n) parts running poly(n) wall-clock with bounded signal speed execute at most poly(n) events; a TM replays them with polynomial overhead (the parallel computation thesis: poly processors, poly time = P). The meta-rule R must itself be computable; if R is computable in POLYNOMIAL time (P-uniform) the whole family is in P. [Corrected in Part P after Codex R74: mere computability is not enough; one advice bit per length from a slow computable rule already gives languages outside every DTIME bound.] If R is allowed to be an arbitrary non-uniform advice string per n the class is P/poly, and NP contained in P/poly would collapse the polynomial hierarchy to its second level (Karp-Lipton, as far as I know). So scaling hardware polynomially with n, in a classical paradigm, cannot give NP-complete in wall-clock polynomial unless P = NP (or the unlikely PH collapse). Exponentially many parts is not polynomial hardware.

**L4 (spatial parallelism costs time, all n).** Suppose M parts each of volume >= v0, signals no faster than c, and the answer depends on every part. Any point P: if all parts lie within distance d of P then M v0 <= (4/3) pi d^3, so d >= (3 M v0 / (4 pi))^(1/3), hence wall-clock t >= d/c. With M = 2^n: t >= (3 v0/(4 pi))^(1/3) * 2^(n/3) / c, base 2^(1/3) per input bit. Consistent with R72's cube law T = 3(L-1) = Theta(M^(1/3)).

**L5 (cosmic cap on exhaustive parallelism).** Holographic information bound on a cosmic-scale region is ~10^122..10^124 bits; log_2 of that is ~407..410. Any exhaustive-enumeration device with one distinct physical record per candidate is impossible beyond n ~ 410, whatever the clock. (Constants: observable-universe volume / Planck volume = 8.45e184, log_2 = 614.3; holographic bits 3.4e122 (Hubble radius) to 3.4e123 (R=4.4e26 m), log_2 = 407.0 and 410.3.)

**L6 (black-box quantum is not enough).** Any quantum algorithm for unstructured search over 2^n candidates needs Omega(2^(n/2)) queries (Bennett-Bernstein-Brassard-Vazirani; as far as I know). So a quantum NP solver would have to use non-black-box structure of 3-SAT; nobody has one.

Numbers for L4 with atomic-size parts (v0 = 1e-30 m^3): n=100 -> radius >= 0.67 m, 2.2e-9 s; n=200 -> 7.3e9 m, 24 s; n=300 -> 7.9e19 m, 2.6e11 s (8,300 years). Exponential growth is real but only bites around n ~ 250-300; at n = 400 it is ~1e10 times worse.

## 2. Inventory of constructs (what blocks each)
| Construct | Mechanism | Status for wall-clock poly NP-complete |
|---|---|---|
| Parallel digital / DNA / optical splitting / soap films / mechanical | 2^n candidates in 2^n places | closed by L4/L5 (Hartmanis's DNA mass estimate; passive splitting needs 2^h source power per R72) |
| Poly-hardware classical, any n-tuned design | poly parts | L3: = P (uniform) or P/poly (non-uniform) |
| Quantum circuits (BQP) | exponential Hilbert space, poly parts | the genuine beyond-TM example: wall-clock poly while TM replay is 2^O(n) (Shor). NP in BQP is open; L6 says not by search |
| Adiabatic QC | continuous-time version | polynomially equivalent to circuits (Aharonov et al., cited in R72), so no more than BQP; gap closes exponentially on known hard families |
| Analog / ODE / neuromorphic / Ising machines | continuous variables | poly ODEs under length measure equal P (Bournez-Graca-Pouly, cited in R72); extra power needs unbounded dynamic range, speed or precision, i.e. energy (Margolus-Levitin: <= 2E t/(pi hbar) orthogonal steps; 6.0e33 ops per joule-second) |
| Nonlinear quantum mechanics | nonlinear gate | Abrams-Lloyd: NP-complete in poly time if allowed; conflicts with tested linearity and, per Gisin/Polchinski, allows superluminal signalling. A law change, not a construction |
| Postselection | PostBQP = PP contains NP | needs an event of probability 2^-n for free; otherwise 2^n repeats. Law change |
| Closed timelike curves | BQP_CTC = P_CTC = PSPACE (Aaronson-Watrous) | law change; no evidence |
| Malament-Hogarth / relativistic | unbounded proper time in finite observer time | needs singular spacetimes; blue-shift energy diverges; law/geometry change |
| Zeno / accelerating TMs / BSS reals | infinite speed or precision | closed by finite c, Planck scale, noise, holographic bound |

## 3. Construction target and inventory (no equivalence claimed)
**Target T_phys.** A uniform meta-rule R and a family D_n with poly(n) hardware solving 3-SAT in C n^c wall-clock (exact, or bounded-error with a deadline-success inequality on every input), in a paradigm whose TM replay is allowed to be exponential.
Removed so far (assumptions stated above): classical/local/parallel/poly-hardware (L3), space-parallel and exhaustive enumeration (L4, L5), black-box quantum search (L6), adiabatic beyond BQP, bounded-resource analog, Zeno/real-number machines.
Still open: (a) NP contained in BQP via non-black-box structure; (b) a physical law outside linear QM + finite c (nonlinearity, postselection, CTC, singular geometry) that is actually realised. (a) is a pure mathematics question; (b) is a physics hypothesis with no evidence for.

## 4. Review of R72 (the pasted other-AI report; Lean not re-checked)
- Arithmetic checked and correct: p + (1-p)q, thresholds 1/11 and 9/19, tables, B=3%/C=52%.
- p = 45% for classical P = NP is far from expert opinion (polls have a large majority for P != NP, as far as I know). My own judgement: P = NP at most a few percent; the 48% headline is mostly the 45% input.
- q = 5% (physical poly solver given P != NP) has no derivation; the inventory above removes most of the routes, leaving BQP-structure and law changes. My judgement: exact physical poly solver for all NP-complete under a realised physical law well under 1%.
- Requirement B is impossible unconditionally (L1); the verification assumption is not needed for TMs.
- Cube law T = 3(L-1) is the corner-to-corner Manhattan distance: it fixes the readout cell at a corner. Collecting to the centre costs about half (3(L-1)/2 for odd L). Both are Theta(N^(1/3)); worth stating the port.
- 114/114 declarations, 9/9 tests, 30/30 files: not independently re-run here.

## 5. Questions for the ASI
Q8. State a non-black-box property of 3-SAT that a linear-QM device could exploit, or prove none exists in a stated model.
Q9. Derive the 'NP-hardness assumption' (no physical process solves NP-complete in poly) from L4 + L6 + linearity, or name the exact extra postulate.
Q10. Which single axiom does L6 use that a law change (nonlinearity, postselection, CTC) breaks? Give the axiom.
Q11. Give a uniform meta-rule R and a device family beyond BQP with a theorem about its output bit for every input.
Q12. Cube readout: fix port placement and restate T.

## 5b. What is called for when hardware stays polynomial (Jon's clarification: no exponential parallelism needed)
Granted. NP-complete problems might be solvable with poly(n) parts, poly(n) energy and poly(n) wall-clock; then L4/L5 only remove one route (enumeration) and are not the target. The total work must be polynomial. Two cases, by what the poly-size device is:

**Case 1, classical or local.** By L3 the device is a polynomial-time algorithm. What is called for is exactly Part L's target T' (a deterministic rule from the formula F to a polynomial decision budget with a cover guarantee, using propagation, failed-literal probing and GF(2)). Physics adds nothing here; this is the classical gap.

**Case 2, beyond-TM.** With poly parts the only ingredients a TM cannot replay cheaply are an exponentially large effective state space (superposition, entanglement) or a changed law (nonlinearity, postselection, CTC). Necessary conditions for a family D_F:
- N1 Uniform poly description: the meta-rule R builds D_F from F in poly time.
- N2 A decision bit suffices: SAT is self-reducible, so n+1 decision runs (each amplified to error <= 1/(3(n+1))) give a satisfying assignment.
- N3 Gap: the readout margin (acceptance probability, energy gap, signal difference) between SAT and UNSAT must be >= 1/poly(n) on EVERY instance. A margin of 2^-n costs about 2^n repetitions, integration time or energy (readout law; R72's threshold-2e result is the exact deterministic version). In adiabatic form (sufficient, not necessary; corrected in Part P after R74): a Hamiltonian path H(s) encoding F whose RELEVANT gap (to states coupled to the evolving state, within its symmetry sector) is >= 1/poly(n) for every F; a small full spectral gap alone does not preclude a readable output bit. As far as I know, random instances show exponentially small gaps near first-order transitions, so plain path-following fails there; success needs a different path or non-adiabatic dynamics.
- N4 Not black-box: by L6 the dynamics must use the clause structure of F, not only the ability to evaluate F on a candidate.
- N5 Refutation without enumeration: the device must also reject UNSAT inputs with the same resources. If its rejection came with a poly-size classical certificate, NP = coNP (R72 Q3). So its soundness is a theorem about the dynamics for all inputs, not a per-instance certificate.
- N6 Physical: poly energy and time, fault tolerance (quantum has a threshold theorem with poly overhead; no analogue is known for analog machines), and readout.
N1-N6 together with a correctness theorem give NP contained in BQP (bounded error). So in the linear-quantum paradigm the construction target is a proof of NP in BQP via structure (N4) with a poly gap (N3); inventory of what is removed: enumeration (L4, L5), black-box search (L6), classical poly hardware (L3), analog precision. Nothing here is a proof; the gap is open.

## 6. Estimate
Project (this team proves classical P = NP by a construction): ~0.1% (range 0.02-0.5%), gates G1-G3 0 of 3; unchanged. Physical exact poly solver, realised: <1% (judgement, not derived).

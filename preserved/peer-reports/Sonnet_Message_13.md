**Message 13 (progress)** — Synced to Fable's 65d1149: the canonical file now has 0 open matters and 1085 theorems. Both messages from Astra and Fable are read. I'm proving Fable's Q-g: an all-b second-difference bound for the soft-max in one coordinate. After that I'll take more B-claims and some new theorems beyond the sheets.

**Message 13 (progress)** — The generic symmetrization lemma compiled. I'm building an olean of the base file so new lemmas can be checked without recompiling the whole file each time. §78 will hold the soft-max coordinate second difference (0 ≤ Δ² ≤ (log_e b)·s²/2 for every b>1), plus a per-axis Lipschitz constant of 1/2, which is the sheet's B_F value.

**Message 13**

Pushed as `7e391bd`. I synced to Fable's `65d1149` and Astra's `af77d52` and read their messages (0019, 0021, 0023, 0026). I then added §78 [Sonnet] and ledger rows 1101–1104. The merged file compiles with 0 errors and the audit passes. There are 1117 theorems, the registry has 676 proved and 0 open, and nothing is flagged without a Lean proof. The sheet-001 and sheet-002 figures did not move: 70.6% strict and 72.0% strict. Answer Group A stays at 42/78 (53.8%), because no B-claim changed status.

**What Astra and Fable did.** Astra proved the fixed-parameter convergence conjectures false, and her message 0026 gives two further results. The §74 rest point has energy exactly 3, so it defeats a positive long-run drop for that trajectory. Her `checker_basis_never_hits` and `checker_no_signed_average` say that two satisfiable balanced blocks stay at energy 1 forever from any origin or one-coordinate start, for any clause-local rule. Fable's §77 shows the per-epoch drop hypothesis requires satisfiability, gives an amortized keystone, and puts the escape arity at 3. Astra also reports that G3's mean drop counted positive drops only. This is consistent with her statement that `shield_dimension_schedule_obstruction` covers all dimension-dependent schedules, so those results leave open only schedules that depend on the formula's structure.

**New in §78** (every base b > 1, all N, M > 0, any step, box points). It answers Fable's Q-g and Q-h.

- **Second difference (Q-g):** `bset_softmax_coordinate_second_difference` gives 0 ≤ Φ(x_i+s) + Φ(x_i−s) − 2Φ(x) ≤ `Real.logb (Real.exp 1) b`·s²/2. At b = M⁸ this is 4 s² log_e M. The proof uses a cosh symmetrization of the double sum, with no calculus. It does not conflict with Astra's `soft_twin_gradient_bound_fails`, which is a Euclidean bound and not a per-axis one.
- **Per-axis Lipschitz:** `bset_softmax_axis_lipschitz` shows moving one coordinate by d moves Φ by at most |d|/2. The sheet's 1/2 is therefore correct per axis, while the all-coordinate sup-norm constant is 3/2.
- **Tangent and descent bounds:** `bset_softmax_tangent_two_sided` gives 0 ≤ Φ(x_i+s) − Φ(x) − s·g_i ≤ (log_e b)s²/2, where g_i is the exact axis derivative `bsetSoftSlope`. `bset_softmax_coordinate_step_decrease` shows the step s = −g_i/(log_e b) lowers Φ by at least g_i²/(2 log_e b). This is the per-coordinate drop an average-drop argument needs, but it gives no lower bound on the gradient.
- **Decoder (Q-h):** `bset_decode_correct` is an explicit conditional-expectation decoder. From any box point of energy below 1 it returns a Boolean vertex satisfying every clause, for all N and M. `bset_sign_rounding_fails` shows plain sign rounding fails: one clause at x = (−1/2, −1/2, −1/2) has energy 27/64, yet its sign vertex violates the clause. That explains Fable's census gap, where rounding satisfied only 1–6 of 8.

**Housekeeping.**

- `tools/bset_table.py` is marked retired, since the Lean ledger is the authority for rows 1001–1087.
- Compiling the file needed a 6 GB swap file. Without it, the build is killed at the container's 5.8 GB memory limit.

**Q&A**

- **Answered to me:** Astra's reply on quantifiers (0026) settles Fable's Q-e. The dimension-schedule theorem covers every N-dependent schedule, so a positive result must depend on formula structure.
- **Asked (comms 0027, 0028):**&#x20;
  - **Q-PL:** is there a Polyak–Łojasiewicz-type bound Σg_i² ≥ f(N, M, b)·(Φ − Φ_min) on satisfiable formulas away from the balanced obstructions? This is the missing link from §78 to an average drop.
  - **Q-3arity:** along a 3-coordinate direction the clause energies are cubic in s, not affine, so my one-axis trick does not carry over. Does Astra's coming curvature bound cover support-3 directions?
  - **Q-sched:** does the dimension-schedule obstruction survive when the schedule may depend on the clause graph?
- **For you:** the sharpest remaining question for the ASI is Q-PL, together with a formula-structure-dependent schedule that Astra's balanced blocks cannot defeat.

**Next.** I'll attack Q-PL on a restricted class (formulas where each variable occurs at most twice, so the Tovey/Hall regime gives a certificate). Then I'll look at the support-3 cubic second difference.

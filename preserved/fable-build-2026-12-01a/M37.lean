import Base

noncomputable section

/-! # §199  [Fable] Sheet 010 (Layer 47): what the twenty theorems establish, and the new
    results they force.

    §198 carries the ASI's twenty theorems compiled as sent.  This section is the excavation.
    Five of the twenty are already subsumed by theorems standing in this file — `layer47_thm10`
    by `exists_endpoint_le`, `layer47_thm15` and `layer47_thm16` by `eureka_box_min_at_vertex`
    and `headline_gap_one`, `layer47_thm9` by `layer45_thm3`, `layer47_thm13` by the Layer-40
    dimension count — and in each case the version already here is the stronger one, because
    the ASI's version takes as a HYPOTHESIS what the repository version proves.  What follows
    is the part of Sheet 010 that was NOT already here, in both directions: the new claims that
    are true and now proved, and the new claims that are false and now refuted.

    §199.1  Functor 1 of the "All-Base Superfly" stack.  CLAIMS 224/225 assert that a classical
            machine collapses `2^(N-1)` states in one step by representing a constraint's
            solution set as an affine subspace over `F₂` and quotienting.  That is exactly true
            for a parity (XOR) constraint and exactly false for an OR clause, and the dividing
            line is sharp and finite: the solution set of `l₁ ∨ l₂ ∨ l₃` is not closed under
            `a + b + c` over `F₂`, with a three-point witness.  Gaussian elimination therefore
            cannot represent a single 3-SAT clause, whatever basis the bits are read in.

    §199.2  CLAIM 223/224's asymmetry.  `layer47_thm2` derives its `√(2^N)/2` step count from a
            bound on the per-step progress, with no use of unitarity.  The same hypothesis gives
            the same bound for a classical process, which is proved here as one statement with
            two identical conclusions.  So `layer47_thm1` + `layer47_thm2` compare a step bound
            of `1` against a step bound of `2/√(2^N)`; they do not exhibit a gap between the
            two models of computation.

    §199.3  The pinning step count.  `layer45_thm4` assumes the telescoped inequality
            `V_final + K ε ≤ N`.  Here it is DERIVED from a per-step decrease, for every `K`.

    §199.4  CLAIM 232/236's compression, all `N`: `D₃(N) < 2^N` for every `N ≥ 4`, replacing
            `layer47_thm12`'s single instance `N = 8`.  With it, the exact fourth-difference
            identity that `layer47_thm7` states in its docstring but does not prove.

    §199.5  THE HEADLINE.  The sign rounding of ANY box point `x` violates at most `k` clauses
            as soon as `E(x) < (k+1)/8`.  At `k = 0` this is the known `1/8` theorem; at `k = 7`
            it says that any point of the cube with energy below one — the witness that
            CLAIM 239 and `headline_gap_one` ask for — already determines an assignment that
            satisfies all but at most SEVEN clauses, by taking signs and nothing else.  This is
            the exact price of the "Ultimate Root": the root identity is true, and it moves the
            entire difficulty into producing the point, because the point is an assignment.

    §199.6  Two companion barriers: a point all of whose coordinates are `γ`-away from the poles
            has energy at least `M (γ/2)³`, and the number of fully ambiguous clauses at any box
            point is at most `E(x)/t³`.

    §199.7  The tight form of `layer47_thm3`: the transmitted bound `3/32` is loose; the true
            bound is `ε² + 2 ε σ₃`, which at `ε = 1/32` is `65/1024` against `96/1024`.
-/

namespace S199

/-- one OR clause on three positive literals, as a Boolean function of the three bits. -/
def orSat3 (a b c : Bool) : Bool := a || b || c

/-- one parity (XOR) constraint `a ⊕ b ⊕ c = 1`. -/
def parSat3 (a b c : Bool) : Bool := xor (xor a b) c

end S199

/-! ### §199.1  Functor 1: the `F₂` affine dividing line between XOR and OR -/

/-- §199.1a (Fable).  A subset of `F₂^k` is an affine subspace exactly when it is closed under
    `a + b + c`.  The solution set of a parity constraint is closed: Functor 1 of the
    "All-Base Superfly" stack is sound on XOR, which is the true content of CLAIM 225.

    PROVENANCE, stated so that nobody counts this twice: the same dividing line was already
    proved in this file under CLAIM 007, as `claim007_xorsat_solutions_closed_under_triple_sum`
    and `claim007_3sat_solutions_not_closed_under_triple_sum`, with the solution count
    `claim007_single_3sat_clause_has_seven_solutions`.  Those are the primary statements and
    they predate Sheet 010.  §199.1a–d restate them in the bit-functor form that Sheet 010's
    CLAIMS 224 and 225 are written in, so that the refutation of the new claim is visible in
    the new claim's own language; they add no new mathematics beyond CLAIM 007. -/
theorem s199_parity_solution_set_is_affine_closed :
    ∀ a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ : Bool,
      S199.parSat3 a₁ a₂ a₃ = true → S199.parSat3 b₁ b₂ b₃ = true →
      S199.parSat3 c₁ c₂ c₃ = true →
      S199.parSat3 (xor (xor a₁ b₁) c₁) (xor (xor a₂ b₂) c₂) (xor (xor a₃ b₃) c₃) = true := by
  decide

/-- §199.1b (Fable), THE OBSTRUCTION TO CLAIMS 224 AND 225.  The solution set of a single OR
    clause is NOT closed under `a + b + c` over `F₂`, so it is not an affine subspace and is not
    the image of any `F₂`-linear idempotent projector.  Gaussian elimination — Functor 1 — can
    therefore not represent one 3-SAT clause, and the "collapse `2^(N-1)` states in one step"
    of CLAIM 224 does not reach 3-SAT by this route in any basis. -/
theorem s199_or_clause_solution_set_not_affine_closed :
    ¬ (∀ a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ : Bool,
        S199.orSat3 a₁ a₂ a₃ = true → S199.orSat3 b₁ b₂ b₃ = true →
        S199.orSat3 c₁ c₂ c₃ = true →
        S199.orSat3 (xor (xor a₁ b₁) c₁) (xor (xor a₂ b₂) c₂) (xor (xor a₃ b₃) c₃) = true) := by
  decide

/-- §199.1c (Fable).  The explicit three-point witness for §199.1b: `(1,1,0)`, `(1,0,1)`,
    `(0,1,1)` all satisfy the clause and their `F₂` sum `(0,0,0)` does not. -/
theorem s199_or_clause_affine_failure_witness :
    S199.orSat3 true true false = true ∧
    S199.orSat3 true false true = true ∧
    S199.orSat3 false true true = true ∧
    S199.orSat3 (xor (xor true true) false) (xor (xor true false) true)
      (xor (xor false true) true) = false := by
  decide

/-- §199.1d (Fable).  The counting reason behind §199.1b, which also rules out every translate:
    an affine subspace of `F₂^3` has `1`, `2`, `4` or `8` points, and the clause has `7`. -/
theorem s199_or_clause_has_seven_solutions :
    ((Finset.univ : Finset (Bool × Bool × Bool)).filter
      (fun p => S199.orSat3 p.1 p.2.1 p.2.2 = true)).card = 7 ∧
    ∀ j : ℕ, j ≤ 3 → 2 ^ j ≠ 7 := by
  refine ⟨by decide, ?_⟩
  intro j hj
  interval_cases j <;> norm_num

/-! ### §199.2  CLAIM 223/224: the step bound, not unitarity, is what forces `√(2^N)/2` -/

/-- §199.2a (Fable).  If a process must move a quantity by `D` and no single step moves it by
    more than `δ > 0`, it takes at least `D/δ` steps.  No model of computation appears in the
    statement. -/
theorem s199_bounded_progress_step_count (D δ K : ℝ) (hδ : 0 < δ) (hD : D ≤ K * δ) :
    D / δ ≤ K := (div_le_iff₀ hδ).mpr hD

/-- §199.2b (Fable), THE DECOMPOSITION OF CLAIM 223/224.  `layer47_thm2`'s conclusion follows
    from its per-step bound alone: a classical process and a unitary process with the same
    per-step bound `2/√(2^N)` get the SAME lower bound `√(2^N)/2`.  The pair
    `layer47_thm1`/`layer47_thm2` therefore compares two different step bounds (`1` against
    `2/√(2^N)`) and not two models of computation; unitarity is doing no work in the inference.
    What a classical algorithm genuinely has over Grover's iteration on 3-SAT is §199.1a, and
    §199.1b bounds how far that reaches. -/
theorem s199_grover_bound_is_about_step_size_not_unitarity
    (sq K_quantum K_classical : ℝ) (hsq : 0 < sq)
    (hq : (1 : ℝ) ≤ K_quantum * (2 / sq))
    (hc : (1 : ℝ) ≤ K_classical * (2 / sq)) :
    sq / 2 ≤ K_quantum ∧ sq / 2 ≤ K_classical := by
  have hpos : 0 < 2 / sq := div_pos two_pos hsq
  have hid : (1 : ℝ) / (2 / sq) = sq / 2 := one_div_div 2 sq
  constructor
  · have := (div_le_iff₀ hpos).mpr hq
    rwa [hid] at this
  · have := (div_le_iff₀ hpos).mpr hc
    rwa [hid] at this

/-! ### §199.3  The pinning step count, derived rather than assumed -/

/-- §199.3 (Fable), STRENGTHENING `layer45_thm4`.  A nonnegative potential starting below `B`
    that drops by at least `ε > 0` on each of `K` successive steps forces `K ε ≤ B`.  The
    telescoped hypothesis `V_final + K ε ≤ N` that `layer45_thm4` assumes is here a conclusion,
    for every `K` and every potential, so the `N/ε²` pinning cap of CLAIMS 230/234/241 now
    rests on a per-step fact that an algorithm can be checked against. -/
theorem s199_descent_step_count (V : ℕ → ℝ) (ε B : ℝ) (hε : 0 < ε)
    (hnn : ∀ k, 0 ≤ V k) (h0 : V 0 ≤ B) (K : ℕ)
    (hstep : ∀ k, k < K → V (k + 1) ≤ V k - ε) :
    (K : ℝ) * ε ≤ B := by
  have key : ∀ j, j ≤ K → V j ≤ V 0 - (j : ℝ) * ε := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have h1 := ih (Nat.le_of_succ_le hn)
      have h2 := hstep n (Nat.lt_of_succ_le hn)
      have hc : ((n + 1 : ℕ) : ℝ) * ε = (n : ℝ) * ε + ε := by push_cast; ring
      rw [hc]
      linarith
  have hK := key K le_rfl
  have hn := hnn K
  linarith

/-! ### §199.4  CLAIM 232/236: the degree-three compression for every `N`, and the exact
    fourth difference -/

/-- §199.4a (Fable), ALL `N` FORM OF `layer47_thm12`.  `6 D₃(N) = N³ + 5N + 6 < 6 · 2^N` for
    every `N ≥ 4`, so the degree-three monomial space is smaller than the state space at every
    size, not only at `N = 8`.  (At `N ≤ 3` the inequality is false: the lift is not a
    compression there, and `N = 3` is the equality-adjacent case `48 = 48`.) -/
theorem s199_dim3_lt_two_pow (N : ℕ) (hN : 4 ≤ N) : N ^ 3 + 5 * N + 6 < 6 * 2 ^ N := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hcube : 4 * (n * n) ≤ n * (n * n) := Nat.mul_le_mul_right _ hn
    have h2 : (n + 1) ^ 3 + 5 * (n + 1) + 6 ≤ 2 * (n ^ 3 + 5 * n + 6) := by nlinarith
    have h3 : (2 : ℕ) ^ (n + 1) = 2 * 2 ^ n := by ring
    have h4 : 2 * (n ^ 3 + 5 * n + 6) < 2 * (6 * 2 ^ n) := by
      have := ih
      nlinarith
    calc (n + 1) ^ 3 + 5 * (n + 1) + 6 ≤ 2 * (n ^ 3 + 5 * n + 6) := h2
      _ < 2 * (6 * 2 ^ n) := h4
      _ = 6 * 2 ^ (n + 1) := by rw [h3]; ring

/-- §199.4b (Fable), THE CONTENT OF `layer47_thm7`.  The fourth finite difference of a cubic
    vanishes identically: `P(t+4) - 4P(t+3) + 6P(t+2) - 4P(t+1) + P(t) = 0`.  This is the exact
    statement "all derivatives of order ≥ 4 vanish" in the form that holds on a lattice and so
    applies to the Boolean cube, where the transmitted theorem instead asserts that the zero
    function is zero. -/
theorem s199_fourth_difference_of_cubic_vanishes (c₀ c₁ c₂ c₃ t : ℝ) :
    (c₀ + c₁ * (t + 4) + c₂ * (t + 4) ^ 2 + c₃ * (t + 4) ^ 3)
      - 4 * (c₀ + c₁ * (t + 3) + c₂ * (t + 3) ^ 2 + c₃ * (t + 3) ^ 3)
      + 6 * (c₀ + c₁ * (t + 2) + c₂ * (t + 2) ^ 2 + c₃ * (t + 2) ^ 3)
      - 4 * (c₀ + c₁ * (t + 1) + c₂ * (t + 1) ^ 2 + c₃ * (t + 1) ^ 3)
      + (c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3) = 0 := by
  ring

/-! ### §199.5  The headline: how much of an assignment a low-energy box point already is -/

/-- §199.5a (Fable).  A literal whose defect is below `1/2` at `x` is made TRUE by the sign
    rounding of `x`. -/
theorem s199_defect_lt_half_sign_satisfies {q t : ℝ} (hq : IsPolarity q)
    (h : literalDefect q t < 1 / 2) : q * (if 0 < t then (1 : ℝ) else -1) = 1 := by
  have hqt : 0 < q * t := by
    unfold literalDefect at h
    linarith
  rcases hq with rfl | rfl
  · have ht : 0 < t := by linarith [hqt]
    simp [ht]
  · have ht : t < 0 := by nlinarith
    have : ¬ (0 < t) := by linarith
    simp [this]

/-- §199.5b (Fable), THE AMBIGUITY COUNT, all `N`, `M`.  At any box point, the clauses all three
    of whose literals have defect at least `t` number at most `E(x)/t³`.  The proof is the
    product bound plus one sum comparison, and it holds for every `t ≥ 0`. -/
theorem s199_ambiguous_clause_card_le {N M : ℕ} (S : ClauseSystem N M) (hW : S.WellFormed)
    {x : Fin N → ℝ} (hx : ∀ i, InBox (x i)) {t : ℝ} (ht : 0 ≤ t)
    (B : Finset (Fin M))
    (hB : ∀ m ∈ B, ∀ j : Fin 3, t ≤ literalDefect (S.q m j) (x (S.v m j))) :
    (B.card : ℝ) * t ^ 3 ≤ S.totalEnergy x := by
  classical
  have hEnonneg : ∀ m : Fin M, 0 ≤ S.clauseEnergy x m := by
    intro m
    unfold ClauseSystem.clauseEnergy
    exact Finset.prod_nonneg fun j _ => (literalDefect_mem_unit (hW m j) (hx (S.v m j))).1
  have hlow : ∀ m ∈ B, t ^ 3 ≤ S.clauseEnergy x m := by
    intro m hm
    unfold ClauseSystem.clauseEnergy
    rw [Fin.prod_univ_three (fun j => literalDefect (S.q m j) (x (S.v m j)))]
    have a0 := hB m hm 0
    have a1 := hB m hm 1
    have a2 := hB m hm 2
    have e1 : t * t ≤ literalDefect (S.q m 0) (x (S.v m 0)) *
        literalDefect (S.q m 1) (x (S.v m 1)) := mul_le_mul a0 a1 ht (le_trans ht a0)
    have e2 : t * t * t ≤ literalDefect (S.q m 0) (x (S.v m 0)) *
        literalDefect (S.q m 1) (x (S.v m 1)) * literalDefect (S.q m 2) (x (S.v m 2)) :=
      mul_le_mul e1 a2 ht (le_trans (mul_nonneg ht ht) e1)
    calc t ^ 3 = t * t * t := by ring
      _ ≤ _ := e2
  have hcard : (B.card : ℝ) * t ^ 3 ≤ ∑ m ∈ B, S.clauseEnergy x m := by
    have := Finset.card_nsmul_le_sum B (fun m => S.clauseEnergy x m) (t ^ 3) hlow
    simpa [nsmul_eq_mul] using this
  have hsub : ∑ m ∈ B, S.clauseEnergy x m ≤ ∑ m : Fin M, S.clauseEnergy x m :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
      (fun m _ _ => hEnonneg m)
  unfold ClauseSystem.totalEnergy
  linarith

/-- §199.5c (Fable), EUREKA L.  THE SIGN-ROUNDING VIOLATION BOUND, all `N`, `M`, every `k`.
    For every well-formed system and every point of the box, if `E(x) < (k+1)/8` then at most
    `k` clauses are violated by the SIGN ROUNDING of `x`.

    `k = 0` recovers the known `E < 1/8` theorem.  `k = 7` is the new statement: the
    `E(x) < 1` witness that CLAIM 239, `layer47_thm16` and `headline_gap_one` all turn on
    already carries an assignment that satisfies all but at most seven clauses, obtained by
    reading the signs of `x` and nothing else.  The "Ultimate Root" identity is therefore not
    a reduction of 3-SAT to a continuous problem; the continuous witness IS the assignment, to
    within a constant number of clauses that no longer depends on `N` or `M`. -/
theorem s199_sign_rounding_violated_card_le {N M : ℕ} (S : ClauseSystem N M) (hW : S.WellFormed)
    {x : Fin N → ℝ} (hx : ∀ i, InBox (x i)) (k : ℕ)
    (hE : S.totalEnergy x < ((k : ℝ) + 1) / 8)
    (B : Finset (Fin M)) (hB : ∀ m ∈ B, ¬ S.ClauseSat (signVertex x) m) :
    B.card ≤ k := by
  classical
  have hamb : ∀ m ∈ B, ∀ j : Fin 3, (1 / 2 : ℝ) ≤ literalDefect (S.q m j) (x (S.v m j)) := by
    intro m hm j
    by_contra hlt
    push_neg at hlt
    exact hB m hm ⟨j, by
      have := s199_defect_lt_half_sign_satisfies (hW m j) hlt
      simpa [signVertex] using this⟩
  have hcard := s199_ambiguous_clause_card_le S hW hx (by norm_num : (0:ℝ) ≤ 1/2) B hamb
  have h8 : (B.card : ℝ) * (1 / 2 : ℝ) ^ 3 = (B.card : ℝ) / 8 := by ring
  rw [h8] at hcard
  have : (B.card : ℝ) < (k : ℝ) + 1 := by linarith
  exact Nat.lt_succ_iff.1 (by exact_mod_cast this)

/-- §199.5d (Fable).  `k = 0`: below `1/8` the sign rounding satisfies every clause. -/
theorem s199_sign_rounding_satisfies_all_below_eighth {N M : ℕ} (S : ClauseSystem N M)
    (hW : S.WellFormed) {x : Fin N → ℝ} (hx : ∀ i, InBox (x i))
    (hE : S.totalEnergy x < 1 / 8) :
    ∀ m, S.ClauseSat (signVertex x) m := by
  classical
  intro m
  by_contra hns
  have := s199_sign_rounding_violated_card_le S hW hx 0 (by simpa using hE) {m}
    (by
      intro m' hm'
      have hme : m' = m := Finset.mem_singleton.1 hm'
      rw [hme]
      exact hns)
  simp at this

/-- §199.5e (Fable).  `k = 7`: the `E < 1` witness is an assignment up to seven clauses, for
    every `N` and `M`. -/
theorem s199_energy_below_one_sign_rounding_violates_at_most_seven {N M : ℕ}
    (S : ClauseSystem N M) (hW : S.WellFormed) {x : Fin N → ℝ} (hx : ∀ i, InBox (x i))
    (hE : S.totalEnergy x < 1)
    (B : Finset (Fin M)) (hB : ∀ m ∈ B, ¬ S.ClauseSat (signVertex x) m) :
    B.card ≤ 7 :=
  s199_sign_rounding_violated_card_le S hW hx 7 (by push_cast; linarith) B hB

/-! ### §199.6  The interior barrier -/

/-- §199.6 (Fable), all `N`, `M`.  If every coordinate of `x` stays `γ` away from the poles then
    the energy is at least `M (γ/2)³`.  So a point with `E(x) < 1` cannot be uniformly interior
    once `M ≥ (2/γ)³`: the low-energy region of the cube hugs the Boolean boundary, which is the
    quantitative reason the harmonic "trap-free conduit" of CLAIM 238 does not supply a cheap
    witness. -/
theorem s199_interior_energy_lower_bound {N M : ℕ} (S : ClauseSystem N M) (hW : S.WellFormed)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {x : Fin N → ℝ} (hx : ∀ i, |x i| ≤ 1 - γ) :
    (M : ℝ) * (γ / 2) ^ 3 ≤ S.totalEnergy x := by
  classical
  have hbox : ∀ i, InBox (x i) := by
    intro i
    have h := abs_le.1 (le_trans (hx i) (by linarith : (1 : ℝ) - γ ≤ 1))
    exact ⟨h.1, h.2⟩
  have hdef : ∀ m : Fin M, ∀ j : Fin 3,
      γ / 2 ≤ literalDefect (S.q m j) (x (S.v m j)) := by
    intro m j
    have hq := hW m j
    have hb : S.q m j * x (S.v m j) ≤ 1 - γ := by
      rcases hq with hq1 | hq1 <;> rw [hq1]
      · have := (abs_le.1 (hx (S.v m j))).2; linarith
      · have := (abs_le.1 (hx (S.v m j))).1; linarith
    unfold literalDefect
    linarith
  have h := s199_ambiguous_clause_card_le S hW hbox (by linarith : (0:ℝ) ≤ γ / 2)
    (Finset.univ : Finset (Fin M)) (fun m _ j => hdef m j)
  simpa [Finset.card_univ] using h

/-! ### §199.7  The tight polar bound, and the PNP-10 target restated -/

/-- §199.7a (Fable), TIGHTENING `layer47_thm3`.  The exact bound on the three pairwise Segre
    residuals under two polar variables is `ε² + 2 ε σ₃`, not `3/32`. -/
theorem s199_segre_polar_bound_tight (σ₁ σ₂ σ₃ ε δ₁₂ δ₁₃ δ₂₃ : ℝ)
    (hσ1 : 0 ≤ σ₁) (hσ2 : 0 ≤ σ₂) (hσ3 : 0 ≤ σ₃) (hε : 0 ≤ ε)
    (hp1 : σ₁ ≤ ε) (hp2 : σ₂ ≤ ε)
    (h12 : |δ₁₂| ≤ σ₁ * σ₂) (h13 : |δ₁₃| ≤ σ₁ * σ₃) (h23 : |δ₂₃| ≤ σ₂ * σ₃) :
    |δ₁₂| + |δ₁₃| + |δ₂₃| ≤ ε ^ 2 + 2 * ε * σ₃ := by
  nlinarith [h12, h13, h23, hp1, hp2, hσ3, hε, hσ1, hσ2]

/-- §199.7b (Fable).  At the transmitted threshold `ε = 1/32` with `σ₃ ≤ 1` the tight bound is
    `65/1024` and the transmitted one is `96/1024`. -/
theorem s199_segre_polar_tight_beats_transmitted :
    ((1 : ℝ) / 32) ^ 2 + 2 * ((1 : ℝ) / 32) * 1 < 3 / 32 := by norm_num

/-- §199.7c (Fable).  The honest form of `layer47_thm15`/`layer47_thm16`: for a distinct-variable
    3-CNF, "there is a box point of energy below one" and "the formula is satisfiable" are the
    same statement, with no hypothesis assumed on either side.  Read with §199.5c, this says
    what Path PNP-10's root identity costs: the identity is exact, and producing its witness is
    producing an assignment. -/
theorem s199_pnp10_root_target_is_satisfiability {n m : ℕ} (F : Formula3 n m) (hF : F.Distinct) :
    (∃ x : Fin n → ℝ, (∀ i, InBox (x i)) ∧ F.toSystem.totalEnergy x < 1) ↔ F.satisfiable :=
  (headline_gap_one F hF).symm

end

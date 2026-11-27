import PCBase
noncomputable section
open Real

/-! # §83  [Sonnet] Answer Group B — the model-level claims.
Nothing here is the ASI's text; each theorem is stated about the real objects `ClauseSystem`, `totalEnergy`, `literalDefect`,
`forceOnFirst`, `memBounded`.  Lines B-131/B-132/B-134 (degree-three termination), B-116 (continuous unit propagation),
B-121 (equal-copy diagonal), B-106/B-107 (memory balance), B-108 (epoch count), B-109 (repeated literal), B-113 (restart bound),
B-125 (active-variable compaction). -/

/-- [Sonnet] B-132: the slot-`k` affine coefficients of clause `m` at `x` (value) and along `δ` (slope). -/
def lineA {N M : ℕ} (S : ClauseSystem N M) (x : Fin N → ℝ) (m : Fin M) (k : Fin 3) : ℝ :=
  literalDefect (S.q m k) (x (S.v m k))

def lineB {N M : ℕ} (S : ClauseSystem N M) (δ : Fin N → ℝ) (m : Fin M) (k : Fin 3) : ℝ :=
  -(S.q m k) * δ (S.v m k) / 2

/-- [Sonnet] B-132: the first (gradient), second (Hessian) and third (cubic tensor) Taylor coefficients of the TOTAL energy at
`x` along `δ`; the cubic one is a sum of the clause triple products `-q q q δ δ δ / 8` (B-130). -/
def bsetLineC1 {N M : ℕ} (S : ClauseSystem N M) (x δ : Fin N → ℝ) : ℝ :=
  ∑ m : Fin M, (lineB S δ m 0 * lineA S x m 1 * lineA S x m 2 + lineA S x m 0 * lineB S δ m 1 * lineA S x m 2
    + lineA S x m 0 * lineA S x m 1 * lineB S δ m 2)

def bsetLineC2 {N M : ℕ} (S : ClauseSystem N M) (x δ : Fin N → ℝ) : ℝ :=
  ∑ m : Fin M, (lineB S δ m 0 * lineB S δ m 1 * lineA S x m 2 + lineB S δ m 0 * lineA S x m 1 * lineB S δ m 2
    + lineA S x m 0 * lineB S δ m 1 * lineB S δ m 2)

def bsetLineC3 {N M : ℕ} (S : ClauseSystem N M) (δ : Fin N → ℝ) : ℝ :=
  ∑ m : Fin M, lineB S δ m 0 * lineB S δ m 1 * lineB S δ m 2

/-- [Sonnet] B-132 (all `N`, `M`; no hypothesis on the clause system): along ANY line the total energy is an exact cubic
polynomial in the parameter; there is no fourth-order term. -/
theorem bset_line_cubic {N M : ℕ} (S : ClauseSystem N M) (x δ : Fin N → ℝ) (t : ℝ) :
    S.totalEnergy (fun i => x i + t * δ i) =
      S.totalEnergy x + t * bsetLineC1 S x δ + t ^ 2 * bsetLineC2 S x δ + t ^ 3 * bsetLineC3 S δ := by
  have hm : ∀ m : Fin M, S.clauseEnergy (fun i => x i + t * δ i) m = S.clauseEnergy x m
      + t * (lineB S δ m 0 * lineA S x m 1 * lineA S x m 2 + lineA S x m 0 * lineB S δ m 1 * lineA S x m 2
        + lineA S x m 0 * lineA S x m 1 * lineB S δ m 2)
      + t ^ 2 * (lineB S δ m 0 * lineB S δ m 1 * lineA S x m 2 + lineB S δ m 0 * lineA S x m 1 * lineB S δ m 2
        + lineA S x m 0 * lineB S δ m 1 * lineB S δ m 2)
      + t ^ 3 * (lineB S δ m 0 * lineB S δ m 1 * lineB S δ m 2) := by
    intro m
    simp only [ClauseSystem.clauseEnergy, Fin.prod_univ_three, literalDefect, lineA, lineB]
    ring
  unfold ClauseSystem.totalEnergy bsetLineC1 bsetLineC2 bsetLineC3
  rw [Finset.sum_congr rfl (fun m _ => hm m)]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- [Sonnet] B-130: the cubic coefficient is exactly the sum of the clause triple products `-(q₀ q₁ q₂) δ δ δ / 8`;
it does not depend on the base point `x`. -/
theorem bset_cubic_coefficient_formula {N M : ℕ} (S : ClauseSystem N M) (δ : Fin N → ℝ) :
    bsetLineC3 S δ = ∑ m : Fin M, -(S.q m 0 * S.q m 1 * S.q m 2) * (δ (S.v m 0) * δ (S.v m 1) * δ (S.v m 2)) / 8 := by
  unfold bsetLineC3 lineB
  refine Finset.sum_congr rfl (fun m _ => ?_)
  ring

/-- [Sonnet] B-131 (all `N`, `M`): if the three Taylor coefficients vanish in EVERY direction at one point, the energy is
constant on all of `ℝ^N`. -/
theorem bset_taylor_vanishing_implies_constant {N M : ℕ} (S : ClauseSystem N M) (x : Fin N → ℝ)
    (h : ∀ δ : Fin N → ℝ, bsetLineC1 S x δ = 0 ∧ bsetLineC2 S x δ = 0 ∧ bsetLineC3 S δ = 0) (y : Fin N → ℝ) :
    S.totalEnergy y = S.totalEnergy x := by
  have := bset_line_cubic S x (fun i => y i - x i) 1
  obtain ⟨h1, h2, h3⟩ := h (fun i => y i - x i)
  have e : (fun i => x i + 1 * (y i - x i)) = y := by funext i; ring
  rw [e, h1, h2, h3] at this
  linarith

/-- [Sonnet] B-131/B-134 UNSAT certificate (all `N`, `M`; polarities `±1`): if the three coefficients vanish in every direction
at a point of positive energy, NO Boolean vertex satisfies every clause. -/
theorem bset_taylor_unsat_certificate {N M : ℕ} (S : ClauseSystem N M) (hW : S.WellFormed) (x : Fin N → ℝ)
    (hx : 0 < S.totalEnergy x)
    (h : ∀ δ : Fin N → ℝ, bsetLineC1 S x δ = 0 ∧ bsetLineC2 S x δ = 0 ∧ bsetLineC3 S δ = 0) :
    ¬ ∃ y : Fin N → ℝ, IsBoolVertex y ∧ ∀ m, S.ClauseSat y m := by
  classical
  rintro ⟨y, hy, hsat⟩
  have hc := claim035_vertex_energy_counts_violated_clauses S hW hy
  have h0 : (Finset.univ.filter fun m => ¬ S.ClauseSat y m).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro m _; exact not_not.2 (hsat m)
  rw [h0] at hc
  have := bset_taylor_vanishing_implies_constant S x h y
  simp only [Nat.cast_zero] at hc
  linarith

/-- [Sonnet] B-133/B-134 (all `N`, `M`): on a satisfiable system at a point `x` of positive energy, the three Taylor
coefficients along `δ = s - x` (`s` a zero-energy point) sum to `-E(x)`; hence they are not all zero and at least one is
negative.  (This is existence of a nonzero coefficient of order `≤ 3` for the dense direction; it is NOT a bound on the drop of
any single sparse step, which is the content of Keystone PNP-1 and stays a matter.) -/
theorem bset_taylor_dichotomy {N M : ℕ} (S : ClauseSystem N M) (x s : Fin N → ℝ)
    (hs : S.totalEnergy s = 0) (hx : 0 < S.totalEnergy x) :
    bsetLineC1 S x (fun i => s i - x i) + bsetLineC2 S x (fun i => s i - x i) + bsetLineC3 S (fun i => s i - x i)
        = -S.totalEnergy x ∧
    (bsetLineC1 S x (fun i => s i - x i) < 0 ∨ bsetLineC2 S x (fun i => s i - x i) < 0 ∨
      bsetLineC3 S (fun i => s i - x i) < 0) ∧
    ¬ (bsetLineC1 S x (fun i => s i - x i) = 0 ∧ bsetLineC2 S x (fun i => s i - x i) = 0 ∧
      bsetLineC3 S (fun i => s i - x i) = 0) := by
  have := bset_line_cubic S x (fun i => s i - x i) 1
  have e : (fun i => x i + 1 * (s i - x i)) = s := by funext i; ring
  rw [e, hs] at this
  have hsum : bsetLineC1 S x (fun i => s i - x i) + bsetLineC2 S x (fun i => s i - x i)
      + bsetLineC3 S (fun i => s i - x i) = -S.totalEnergy x := by linarith
  refine ⟨hsum, ?_, ?_⟩
  · by_contra hc
    push_neg at hc
    obtain ⟨a, b, c⟩ := hc
    linarith
  · rintro ⟨a, b, c⟩
    rw [a, b, c] at hsum
    linarith

/-! ## B-116  continuous unit propagation -/

/-- [Sonnet] B-116 (all values): when the other two literals of a clause are at their violated boundary
(`q x = -1`, defect `1`), the primal force on the remaining variable is the CONSTANT `a q / 2`. -/
theorem bset_unit_clause_force (a q₁ q₂ x₂ q₃ x₃ : ℝ) (h2 : q₂ * x₂ = -1) (h3 : q₃ * x₃ = -1) :
    forceOnFirst a q₁ q₂ x₂ q₃ x₃ = a * q₁ / 2 := by
  unfold forceOnFirst literalDefect
  rw [h2, h3]
  ring

/-- one clamped Euler step of the unit force on slot 1 (weight `a`, step `h`, polarity `q`). -/
def bsetUnitStep (a h q x : ℝ) : ℝ := max (-1) (min 1 (x + h * (a * q / 2)))

/-- [Sonnet] B-116: one clamped step moves `q x` up by `h a / 2` and stops at `1`. -/
theorem bset_unit_step_spin (a h q x : ℝ) (hq : q = 1 ∨ q = -1) (hc : 0 ≤ h * a) (hx0 : -1 ≤ q * x) :
    q * bsetUnitStep a h q x = min 1 (q * x + h * a / 2) ∧ -1 ≤ q * bsetUnitStep a h q x ∧
      q * bsetUnitStep a h q x ≤ 1 := by
  unfold bsetUnitStep
  rcases hq with rfl | rfl
  · simp only [one_mul, max_def, min_def] at hx0 ⊢
    split_ifs <;> refine ⟨?_, ?_, ?_⟩ <;> linarith
  · simp only [max_def, min_def] at hx0 ⊢
    split_ifs <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- [Sonnet] B-116: after `K` clamped steps the spin `q x` equals `min 1 (q x₀ + K h a / 2)`. -/
theorem bset_unit_iter_spin (a h q x₀ : ℝ) (hq : q = 1 ∨ q = -1) (hc : 0 ≤ h * a) (hx0 : -1 ≤ q * x₀) (hx1 : q * x₀ ≤ 1)
    (K : ℕ) : q * (bsetUnitStep a h q)^[K] x₀ = min 1 (q * x₀ + K * (h * a / 2)) ∧
      -1 ≤ q * (bsetUnitStep a h q)^[K] x₀ := by
  induction K with
  | zero => simp only [Function.iterate_zero, id_eq, Nat.cast_zero, zero_mul, add_zero]; exact ⟨(min_eq_right hx1).symm, hx0⟩
  | succ K ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hle : q * (bsetUnitStep a h q)^[K] x₀ ≤ 1 := by rw [ih1]; exact min_le_left _ _
    obtain ⟨s1, s2, -⟩ := bset_unit_step_spin a h q _ hq hc ih2
    rw [Function.iterate_succ_apply']
    refine ⟨?_, s2⟩
    rw [s1, ih1]
    push_cast
    have hpos : 0 ≤ h * a / 2 := by linarith
    simp only [min_def]
    split_ifs <;> nlinarith

/-- [Sonnet] B-116 (all `N`; any weight `a > 0`, step `h > 0`): the discrete flow reaches the satisfying boundary `q x = 1`
of a unit clause in `K` ticks as soon as `K h a ≥ 4`. -/
theorem bset_unit_propagation_arrives (a h q x₀ : ℝ) (K : ℕ) (hq : q = 1 ∨ q = -1) (ha : 0 < a) (hh : 0 < h)
    (hx0 : -1 ≤ q * x₀) (hx1 : q * x₀ ≤ 1) (hK : 4 ≤ (K : ℝ) * (h * a)) :
    q * (bsetUnitStep a h q)^[K] x₀ = 1 ∧ literalDefect q ((bsetUnitStep a h q)^[K] x₀) = 0 := by
  have hc : 0 ≤ h * a := (mul_pos hh ha).le
  obtain ⟨e, -⟩ := bset_unit_iter_spin a h q x₀ hq hc hx0 hx1 K
  have : 1 ≤ q * x₀ + K * (h * a / 2) := by linarith
  rw [min_eq_left this] at e
  exact ⟨e, by unfold literalDefect; rw [e]; norm_num⟩

/-! ## B-121  equal-copy diagonal -/

open Fin.NatCast in
/-- [Sonnet] B-121 (every cycle length `n+1`): if every cyclic implication `b k → b (k+1)` holds, all copies are equal. -/
theorem bset_cyclic_implications_force_equal {n : ℕ} (b : Fin (n + 1) → Bool)
    (h : ∀ k : Fin (n + 1), b k = true → b (k + 1) = true) : ∀ i j, b i = b j := by
  by_cases hex : ∃ j0, b j0 = true
  · obtain ⟨j0, hj0⟩ := hex
    have key : ∀ m : ℕ, b (j0 + (m : Fin (n + 1))) = true := by
      intro m
      induction m with
      | zero => simpa using hj0
      | succ m ih =>
        have := h _ ih
        rw [Nat.cast_succ, ← add_assoc]
        exact this
    have hall : ∀ i, b i = true := by
      intro i
      have := key (i - j0).val
      rwa [Fin.cast_val_eq_self, add_sub_cancel] at this
    intro i j; rw [hall i, hall j]
  · push_neg at hex
    intro i j
    have hi : b i = false := by simpa using hex i
    have hj : b j = false := by simpa using hex j
    rw [hi, hj]

/-! ## B-109 / B-125 / B-106 / B-107 / B-108 / B-113 -/

/-- [Sonnet] B-109: on a Boolean spin the squared literal defect equals the defect (`d² = d`). -/
theorem bset_repeated_literal_idempotent (q σ : ℝ) (hq : IsPolarity q) (hσ : σ = 1 ∨ σ = -1) :
    literalDefect q σ * literalDefect q σ = literalDefect q σ := by
  unfold literalDefect IsPolarity at *
  rcases hq with rfl | rfl <;> rcases hσ with rfl | rfl <;> norm_num

/-- [Sonnet] B-125 (all `N`, `M`): the set of variables that occur in some clause has at most `3 M` elements. -/
theorem bset_active_variables_card_le {N M : ℕ} (S : ClauseSystem N M) :
    (Finset.univ.image (fun p : Fin M × Fin 3 => S.v p.1 p.2)).card ≤ 3 * M := by
  have := Finset.card_image_le (s := (Finset.univ : Finset (Fin M × Fin 3))) (f := fun p => S.v p.1 p.2)
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at this
  omega

/-- [Sonnet] B-106 (any `M`): the exact balance identity of the bounded memory law summed over clauses. -/
theorem bset_total_memory_balance {M : ℕ} (γ δ : ℝ) (C a : Fin M → ℝ) :
    ∑ m, memBounded γ δ (C m) (a m) = γ * ((∑ m, C m) - δ * ∑ m, (a m - 1)) := by
  unfold memBounded
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- [Sonnet] B-107: with `δ = 0` the total memory grows at rate `γ E`, at least `γ` while the energy is `≥ 1`. -/
theorem bset_total_memory_clock {M : ℕ} (γ : ℝ) (hγ : 0 < γ) (C a : Fin M → ℝ) (hE : 1 ≤ ∑ m, C m) :
    γ ≤ ∑ m, memBounded γ 0 (C m) (a m) := by
  rw [bset_total_memory_balance]; simp only [zero_mul, sub_zero]; nlinarith

/-- [Sonnet] B-108 (any sequence): if each epoch lowers a nonnegative energy by at least `ε > 0`, then `K ε ≤ E 0`
(so `K ≤ E 0 / ε`: the number of epochs is proportional to the initial energy). -/
theorem bset_epoch_count_bound (E : ℕ → ℝ) (ε : ℝ) (hε : 0 < ε) (hnn : ∀ k, 0 ≤ E k)
    (hdrop : ∀ k, E (k + 1) ≤ E k - ε) (K : ℕ) : (K : ℝ) * ε ≤ E 0 ∧ (K : ℝ) ≤ E 0 / ε := by
  have h : ∀ K : ℕ, E K ≤ E 0 - K * ε := by
    intro K
    induction K with
    | zero => simp
    | succ K ih => have := hdrop K; push_cast; linarith
  have h1 : (K : ℝ) * ε ≤ E 0 := by have := hnn K; have := h K; linarith
  exact ⟨h1, (le_div_iff₀ hε).2 h1⟩

/-- [Sonnet] B-113 (any `R`, `0 ≤ p ≤ 1`): the failure probability of `R` independent starts of success probability `p`
is at most `exp (-(R p))`, and is `≤ 1/2` once `R p ≥ log_e 2`. -/
theorem bset_restart_failure_bound (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (R : ℕ) :
    (1 - p) ^ R ≤ Real.exp (-((R : ℝ) * p)) ∧
      (Real.logb (Real.exp 1) 2 ≤ (R : ℝ) * p → (1 - p) ^ R ≤ 1 / 2) := by
  have h1 : 1 - p ≤ Real.exp (-p) := by have := Real.add_one_le_exp (-p); linarith
  have h2 : (1 - p) ^ R ≤ Real.exp (-((R : ℝ) * p)) := by
    calc (1 - p) ^ R ≤ (Real.exp (-p)) ^ R := pow_le_pow_left₀ (by linarith) h1 R
      _ = Real.exp (-((R : ℝ) * p)) := by rw [← Real.exp_nat_mul]; ring_nf
  refine ⟨h2, fun h => ?_⟩
  have h3 : Real.exp (-((R : ℝ) * p)) ≤ Real.exp (-Real.logb (Real.exp 1) 2) := Real.exp_le_exp.2 (by linarith)
  have h4 : Real.exp (-Real.logb (Real.exp 1) 2) = 1 / 2 := by
    have : Real.logb (Real.exp 1) 2 = Real.log 2 := by simp [Real.logb]
    rw [this, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  linarith

/-! ## B-091 / B-092 / Q-PL / Q-p -/

/-- [Sonnet] B-091 (Schaefer, the concrete obstruction): the solution set of the clause `x₀ ∨ x₁ ∨ x₂` is NOT closed under
the ternary XOR `a ⊕ b ⊕ c`, whereas every solution set of a system of XOR equations (an affine subspace of `𝔽₂³`) is.
Hence no choice of affine change of variables makes an OR clause an XOR system. -/
theorem bset_or_clause_not_xor_definable :
    ∃ a b c : Fin 3 → Bool, (a 0 || a 1 || a 2) = true ∧ (b 0 || b 1 || b 2) = true ∧ (c 0 || c 1 || c 2) = true ∧
      ((xor (xor (a 0) (b 0)) (c 0)) || (xor (xor (a 1) (b 1)) (c 1)) || (xor (xor (a 2) (b 2)) (c 2))) = false :=
  ⟨![true, false, false], ![false, true, false], ![true, true, false], by decide, by decide, by decide, by decide⟩

/-- [Sonnet] B-092 (all values): every clause energy is an exact linear functional of the monomials `1, x_i, x_i x_j,
x_i x_j x_k`: `8 C = 1 - Σ q x + Σ q q x x - q q q x x x`. -/
theorem bset_clause_monomial_expansion {N M : ℕ} (S : ClauseSystem N M) (x : Fin N → ℝ) (m : Fin M) :
    8 * S.clauseEnergy x m =
      1 - (S.q m 0 * x (S.v m 0) + S.q m 1 * x (S.v m 1) + S.q m 2 * x (S.v m 2))
        + (S.q m 0 * x (S.v m 0) * (S.q m 1 * x (S.v m 1)) + S.q m 0 * x (S.v m 0) * (S.q m 2 * x (S.v m 2))
          + S.q m 1 * x (S.v m 1) * (S.q m 2 * x (S.v m 2)))
        - S.q m 0 * x (S.v m 0) * (S.q m 1 * x (S.v m 1)) * (S.q m 2 * x (S.v m 2)) := by
  simp only [ClauseSystem.clauseEnergy, Fin.prod_univ_three, literalDefect]
  ring

/-- [Sonnet] Q-p (first half): the energy ITSELF has zero second difference along every axis (it is affine there), so the
per-axis second-difference requirement is met with constant `0`; the requirement `{Ψ < θ} ⊆ {E < 1}` is met with `Ψ = E`,
`θ = 1`.  What neither property gives is a descent rule that avoids the vertex traps. -/
theorem bset_energy_axis_second_difference_zero {N M : ℕ} (S : ClauseSystem N M) (hS : S.Distinct) (x : Fin N → ℝ)
    (i : Fin N) (t : ℝ) :
    S.totalEnergy (Function.update x i (x i + t)) + S.totalEnergy (Function.update x i (x i - t))
      - 2 * S.totalEnergy x = 0 := by
  rw [totalEnergy_update_exact S hS x i (x i + t), totalEnergy_update_exact S hS x i (x i - t)]
  ring

/-- the two-clause, degree-two, balanced formula `(x₀ ∨ x₁ ∨ x₂) ∧ (¬x₀ ∨ ¬x₁ ∨ ¬x₂)` -/
def bsetDegTwoF : Formula3 3 2 :=
  ![(![0, 1, 2], ![false, false, false]), (![0, 1, 2], ![true, true, true])]

/-- [Sonnet] Q-PL on the restricted class (each variable in at most two clauses — the Tovey/Hall regime, hence ALWAYS
satisfiable): the Polyak–Łojasiewicz inequality `‖∇E‖² ≥ μ (E − min E)` FAILS at the centroid for every `μ > 0`, because the
centroid is a rest point (zero force) of positive energy `1/4`, while the formula is satisfiable (`min E = 0`). -/
theorem bset_PL_fails_in_degree_two_class :
    bsetDegTwoF.Distinct ∧ bsetDegTwoF.satisfiable ∧ (∀ i, (bsetDegTwoF.occurrences i).card ≤ 2) ∧
    bsetDegTwoF.toSystem.Balanced ∧ bsetDegTwoF.toSystem.totalEnergy (fun _ => 0) = 1 / 4 ∧
    (∀ i, bsetDegTwoF.toSystem.force (fun _ => 1) (fun _ => 0) i = 0) ∧
    ∀ μ : ℝ, 0 < μ → (∑ i, (bsetDegTwoF.toSystem.force (fun _ => 1) (fun _ => 0) i) ^ 2) <
      μ * bsetDegTwoF.toSystem.totalEnergy (fun _ => 0) := by
  have hbal : bsetDegTwoF.toSystem.Balanced := by
    intro i
    fin_cases i <;> simp [Formula3.toSystem, bsetDegTwoF, Fin.sum_univ_succ]
  have hF : ∀ i, bsetDegTwoF.toSystem.force (fun _ => 1) (fun _ => 0) i = 0 :=
    fun i => force_at_origin_of_balanced _ hbal 1 i
  have hE : bsetDegTwoF.toSystem.totalEnergy (fun _ => 0) = 1 / 4 := by
    rw [totalEnergy_origin]; norm_num
  refine ⟨?_, ⟨![true, true, false], by decide⟩, ?_, hbal, hE, hF, ?_⟩
  · intro j; revert j; decide
  · intro i; revert i; decide
  · intro μ hμ
    simp only [hF, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, hE]
    positivity

#print axioms bset_PL_fails_in_degree_two_class
#print axioms bset_unit_propagation_arrives
#print axioms bset_taylor_dichotomy
#print axioms bset_cyclic_implications_force_equal
#print axioms bset_restart_failure_bound

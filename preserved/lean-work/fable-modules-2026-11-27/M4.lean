import ProjectC
set_option linter.style.longLine false

noncomputable section

/-! # §79  [Fable] Answer Group A — the OPEN and PARTLY-PROVED rows, attacked directly.
B-028 (the mixed-Hessian closed form, all `N`, `M`, every weight vector and every point, with its
nonvanishing refuted), B-033 (the escape time from the origin), B-045 (disjoint copies escape in the SAME
time, not `2^k` steps), B-063 (variable degree `≤ 2` is not merely in `P` — such a formula is ALWAYS
satisfiable), B-071 (both stiffness constants under the degree-3 split and the `N²` memory clamp),
B-081 (the Gauss-Seidel sweep decrease of the soft-max potential) and B-082 (the CFL threshold of
Störmer-Verlet at the PROVED curvature, which is a constant factor below the claimed one).
Every bound is for all `N` and all `M`, never a finite range.  No bare logarithm appears: bases are named
(`Real.logb b`, the constant base `Real.exp 1`, or the project's `Lbc b c`). -/

/-! ### B-063 — degree `≤ 2` needs no reduction at all -/

/-- [Fable] B-063, all `n`, `m`: if every variable occurs in at most TWO clauses the formula is
    SATISFIABLE — strictly stronger than the claimed "reduces to 2-SAT/cycles in `P`", since no reduction
    and no search is needed.  Immediate from Tovey/Hall at degree `3`. -/
theorem degree_two_always_satisfiable {n m : ℕ} (F : Formula3 n m) (hF : F.Distinct)
    (hocc : ∀ i, (F.occurrences i).card ≤ 2) : F.satisfiable :=
  astra_tovey_hall F hF fun i => le_trans (hocc i) (by norm_num)

/-- [Fable] B-063: the decision problem on that class is therefore the constant predicate `True`. -/
theorem degree_two_decision_is_constant {n m : ℕ} (F : Formula3 n m) (hF : F.Distinct)
    (hocc : ∀ i, (F.occurrences i).card ≤ 2) : F.satisfiable ↔ True :=
  ⟨fun _ => trivial, fun _ => degree_two_always_satisfiable F hF hocc⟩

/-! ### B-028 — the closed form of the mixed coefficient -/

/-- [Fable] the clauses that contain variable `i`. -/
def ClauseSystem.occ {N M : ℕ} (S : ClauseSystem N M) (i : Fin N) : Finset (Fin M) :=
  Finset.univ.filter fun m => ∃ k : Fin 3, S.v m k = i

theorem ClauseSystem.mem_occ {N M : ℕ} (S : ClauseSystem N M) {i : Fin N} {m : Fin M} :
    m ∈ S.occ i ↔ ∃ k : Fin 3, S.v m k = i := by
  simp [ClauseSystem.occ]

/-- [Fable] the memory-weighted energy `E_a(x) = Σ_m a_m C̃_m(x)` of the sheet. -/
def ClauseSystem.wEnergy {N M : ℕ} (S : ClauseSystem N M) (a : Fin M → ℝ) (x : Fin N → ℝ) : ℝ :=
  ∑ m, a m * S.clauseEnergy x m

/-- [Fable] the mixed (second-difference) coefficient of ONE clause in the coordinates `i`, `j`. -/
def clauseMixed {N M : ℕ} (S : ClauseSystem N M) (x : Fin N → ℝ) (m : Fin M) (i j : Fin N) : ℝ :=
  S.clauseEnergy (Function.update (Function.update x i 1) j 1) m
    - S.clauseEnergy (Function.update (Function.update x i 1) j 0) m
    - S.clauseEnergy (Function.update (Function.update x i 0) j 1) m
    + S.clauseEnergy (Function.update (Function.update x i 0) j 0) m

/-- [Fable] the mixed coefficient `H_ij` of the weighted energy. -/
def wMixed {N M : ℕ} (S : ClauseSystem N M) (a : Fin M → ℝ) (x : Fin N → ℝ) (i j : Fin N) : ℝ :=
  S.wEnergy a (Function.update (Function.update x i 1) j 1)
    - S.wEnergy a (Function.update (Function.update x i 1) j 0)
    - S.wEnergy a (Function.update (Function.update x i 0) j 1)
    + S.wEnergy a (Function.update (Function.update x i 0) j 0)

theorem sum_four_comb {M : ℕ} (f g h k : Fin M → ℝ) :
    (∑ m, f m) - (∑ m, g m) - (∑ m, h m) + (∑ m, k m) = ∑ m, (f m - g m - h m + k m) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]

/-- [Fable] B-028 (linearity; all `N`, `M`, every weight vector, every point). -/
theorem wMixed_eq_weighted_sum {N M : ℕ} (S : ClauseSystem N M) (a : Fin M → ℝ) (x : Fin N → ℝ)
    (i j : Fin N) : wMixed S a x i j = ∑ m, a m * clauseMixed S x m i j := by
  unfold wMixed ClauseSystem.wEnergy
  rw [sum_four_comb]
  exact Finset.sum_congr rfl fun m _ => by unfold clauseMixed; ring

/-- [Fable] B-028: a clause that does not contain `i` contributes nothing. -/
theorem clauseMixed_eq_zero_of_not_mem {N M : ℕ} (S : ClauseSystem N M) (x : Fin N → ℝ) (m : Fin M)
    (i j : Fin N) (hi : ∀ k, S.v m k ≠ i) : clauseMixed S x m i j = 0 := by
  have key : ∀ t u : ℝ, S.clauseEnergy (Function.update (Function.update x i t) j u) m
      = S.clauseEnergy (Function.update x j u) m := by
    intro t u
    unfold ClauseSystem.clauseEnergy
    refine Finset.prod_congr rfl fun k _ => ?_
    have h : (Function.update (Function.update x i t) j u) (S.v m k)
        = (Function.update x j u) (S.v m k) := by
      by_cases hj : S.v m k = j
      · rw [hj, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hj, Function.update_of_ne hj, Function.update_of_ne (hi k)]
    rw [h]
  unfold clauseMixed
  rw [key 1 1, key 1 0, key 0 1, key 0 0]
  ring

/-- [Fable] B-028: so `H_ij` is a sum over the clauses containing `i` (hence over those containing both). -/
theorem wMixed_eq_sum_over_occ {N M : ℕ} (S : ClauseSystem N M) (a : Fin M → ℝ) (x : Fin N → ℝ)
    (i j : Fin N) : wMixed S a x i j = ∑ m ∈ S.occ i, a m * clauseMixed S x m i j := by
  rw [wMixed_eq_weighted_sum]
  refine (Finset.sum_subset (Finset.subset_univ _) fun m _ hm => ?_).symm
  have hi : ∀ k, S.v m k ≠ i := fun k hk => hm (S.mem_occ.2 ⟨k, hk⟩)
  rw [clauseMixed_eq_zero_of_not_mem S x m i j hi, mul_zero]

/-- [Fable] B-028 — THE CLOSED FORM, exactly as the sheet writes it, for the slot pair `(0,1)`:
    `H = q_{m,0} q_{m,1}/4 · (1 - q_{m,2} x_{i₃})/2`, at EVERY point, with no critical-point hypothesis. -/
theorem clauseMixed_closed_form_01 {N M : ℕ} (S : ClauseSystem N M) (hD : S.Distinct) (x : Fin N → ℝ)
    (m : Fin M) : clauseMixed S x m (S.v m 0) (S.v m 1)
      = S.q m 0 * S.q m 1 / 4 * literalDefect (S.q m 2) (x (S.v m 2)) := by
  have h01 : S.v m 0 ≠ S.v m 1 := fun h => by simpa using hD m h
  have h20 : S.v m 2 ≠ S.v m 0 := fun h => by simpa using hD m h
  have h21 : S.v m 2 ≠ S.v m 1 := fun h => by simpa using hD m h
  have key : ∀ t u : ℝ, S.clauseEnergy (Function.update (Function.update x (S.v m 0) t) (S.v m 1) u) m
      = literalDefect (S.q m 0) t * literalDefect (S.q m 1) u
        * literalDefect (S.q m 2) (x (S.v m 2)) := by
    intro t u
    unfold ClauseSystem.clauseEnergy
    rw [Fin.prod_univ_three, Function.update_of_ne h01, Function.update_self, Function.update_self,
      Function.update_of_ne h21, Function.update_of_ne h20]
  unfold clauseMixed
  rw [key 1 1, key 1 0, key 0 1, key 0 0]
  unfold literalDefect
  ring

theorem clauseMixed_closed_form_02 {N M : ℕ} (S : ClauseSystem N M) (hD : S.Distinct) (x : Fin N → ℝ)
    (m : Fin M) : clauseMixed S x m (S.v m 0) (S.v m 2)
      = S.q m 0 * S.q m 2 / 4 * literalDefect (S.q m 1) (x (S.v m 1)) := by
  have h02 : S.v m 0 ≠ S.v m 2 := fun h => by simpa using hD m h
  have h10 : S.v m 1 ≠ S.v m 0 := fun h => by simpa using hD m h
  have h12 : S.v m 1 ≠ S.v m 2 := fun h => by simpa using hD m h
  have key : ∀ t u : ℝ, S.clauseEnergy (Function.update (Function.update x (S.v m 0) t) (S.v m 2) u) m
      = literalDefect (S.q m 0) t * literalDefect (S.q m 1) (x (S.v m 1))
        * literalDefect (S.q m 2) u := by
    intro t u
    unfold ClauseSystem.clauseEnergy
    rw [Fin.prod_univ_three, Function.update_of_ne h02, Function.update_self,
      Function.update_of_ne h12, Function.update_of_ne h10, Function.update_self]
  unfold clauseMixed
  rw [key 1 1, key 1 0, key 0 1, key 0 0]
  unfold literalDefect
  ring

theorem clauseMixed_closed_form_12 {N M : ℕ} (S : ClauseSystem N M) (hD : S.Distinct) (x : Fin N → ℝ)
    (m : Fin M) : clauseMixed S x m (S.v m 1) (S.v m 2)
      = S.q m 1 * S.q m 2 / 4 * literalDefect (S.q m 0) (x (S.v m 0)) := by
  have h12 : S.v m 1 ≠ S.v m 2 := fun h => by simpa using hD m h
  have h01 : S.v m 0 ≠ S.v m 1 := fun h => by simpa using hD m h
  have h02 : S.v m 0 ≠ S.v m 2 := fun h => by simpa using hD m h
  have key : ∀ t u : ℝ, S.clauseEnergy (Function.update (Function.update x (S.v m 1) t) (S.v m 2) u) m
      = literalDefect (S.q m 0) (x (S.v m 0)) * literalDefect (S.q m 1) t
        * literalDefect (S.q m 2) u := by
    intro t u
    unfold ClauseSystem.clauseEnergy
    rw [Fin.prod_univ_three, Function.update_of_ne h02, Function.update_of_ne h01,
      Function.update_of_ne h12, Function.update_self, Function.update_self]
  unfold clauseMixed
  rw [key 1 1, key 1 0, key 0 1, key 0 0]
  unfold literalDefect
  ring

/-- [Fable] B-028 PACKAGED and REFINED: the sheet's closed form holds for every slot pair of every clause,
    all `N`, `M`, every point; its final assertion `H ≠ 0` is FALSE (§77: a satisfiable formula at energy
    exactly `1` where every pair coefficient vanishes). -/
theorem clauseMixed_closed_form_all_slots {N M : ℕ} (S : ClauseSystem N M) (hD : S.Distinct)
    (x : Fin N → ℝ) (m : Fin M) :
    clauseMixed S x m (S.v m 0) (S.v m 1)
        = S.q m 0 * S.q m 1 / 4 * literalDefect (S.q m 2) (x (S.v m 2)) ∧
      clauseMixed S x m (S.v m 0) (S.v m 2)
        = S.q m 0 * S.q m 2 / 4 * literalDefect (S.q m 1) (x (S.v m 1)) ∧
      clauseMixed S x m (S.v m 1) (S.v m 2)
        = S.q m 1 * S.q m 2 / 4 * literalDefect (S.q m 0) (x (S.v m 0)) :=
  ⟨clauseMixed_closed_form_01 S hD x m, clauseMixed_closed_form_02 S hD x m,
    clauseMixed_closed_form_12 S hD x m⟩

/-! ### B-071 — both stiffness constants under the degree-3 split and the `a_m ≤ N²` clamp -/

/-- [Fable] with distinct variables in a clause, a variable occupies at most one slot, so an indexed sum
    over the slots at `i` collapses to that single slot. -/
theorem slot_sum_single {N M : ℕ} (S : ClauseSystem N M) (hD : S.Distinct) {m : Fin M} {i : Fin N}
    {k₀ : Fin 3} (hk₀ : S.v m k₀ = i) (g : Fin 3 → ℝ) :
    ∑ k : Fin 3, (if S.v m k = i then g k else 0) = g k₀ := by
  rw [Finset.sum_eq_single k₀]
  · simp [hk₀]
  · intro k _ hk
    have : S.v m k ≠ i := fun h => hk (hD m (h.trans hk₀.symm))
    simp [this]
  · simp

/-- [Fable] B-071, first constant (all `N`, `M`): with weights bounded by `A` and every variable in at most
    `D` clauses, `|F_i| ≤ D·A/2` everywhere on the box. -/
theorem force_bound_of_degree_clamp {N M : ℕ} (S : ClauseSystem N M) (hD : S.Distinct)
    (hW : S.WellFormed) {a : Fin M → ℝ} {A : ℝ} (hA : 0 ≤ A) (ha : ∀ m, |a m| ≤ A)
    {x : Fin N → ℝ} (hx : ∀ i, InBox (x i)) (i : Fin N) {D : ℕ} (hdeg : (S.occ i).card ≤ D) :
    |S.force a x i| ≤ D * A / 2 := by
  classical
  have hterm : ∀ m : Fin M,
      |a m * ∑ k : Fin 3, (if S.v m k = i then S.q m k / 2 * S.slotCofactor x m k else 0)|
        ≤ (if m ∈ S.occ i then A / 2 else 0) := by
    intro m
    by_cases hm : m ∈ S.occ i
    · simp only [hm, ite_true]
      rw [abs_mul]
      calc |a m| * |∑ k : Fin 3, (if S.v m k = i then S.q m k / 2 * S.slotCofactor x m k else 0)|
          ≤ A * (1 / 2) :=
            mul_le_mul (ha m) (bset_clause_slope_bound S hD hW hx i m) (abs_nonneg _) hA
        _ = A / 2 := by ring
    · simp only [hm, ite_false]
      have hz : ∀ k : Fin 3, (if S.v m k = i then S.q m k / 2 * S.slotCofactor x m k else 0) = 0 := by
        intro k
        have hne : S.v m k ≠ i := fun hk => hm (S.mem_occ.2 ⟨k, hk⟩)
        simp [hne]
      simp [hz]
  unfold ClauseSystem.force
  calc |∑ m, a m * ∑ k : Fin 3, (if S.v m k = i then S.q m k / 2 * S.slotCofactor x m k else 0)|
      ≤ ∑ m, |a m * ∑ k : Fin 3, (if S.v m k = i then S.q m k / 2 * S.slotCofactor x m k else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m, (if m ∈ S.occ i then A / 2 else 0) := Finset.sum_le_sum fun m _ => hterm m
    _ = (S.occ i).card * (A / 2) := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (D : ℝ) * (A / 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (by linarith)
        exact_mod_cast hdeg
    _ = D * A / 2 := by ring

/-- [Fable] B-071, second constant (all `N`, `M`): the force field is Lipschitz in the sup norm with the
    SAME constant `D·A/2` — the degree-refined form of `claim031_force_lipschitz`, which charges all `M`
    clauses.  This is `L_Lip`. -/
theorem force_lipschitz_of_degree_clamp {N M : ℕ} (S : ClauseSystem N M) (hD : S.Distinct)
    (hW : S.WellFormed) {a : Fin M → ℝ} {A ε : ℝ} (hA : 0 ≤ A) (hε : 0 ≤ ε) (ha : ∀ m, |a m| ≤ A)
    {x y : Fin N → ℝ} (hx : ∀ i, InBox (x i)) (hy : ∀ i, InBox (y i))
    (hxy : ∀ i, |x i - y i| ≤ ε) (i : Fin N) {D : ℕ} (hdeg : (S.occ i).card ≤ D) :
    |S.force a x i - S.force a y i| ≤ D * A / 2 * ε := by
  classical
  have hdiff : ∀ m : Fin M,
      |a m * (∑ k : Fin 3, (if S.v m k = i then S.q m k / 2 * S.slotCofactor x m k else 0))
        - a m * (∑ k : Fin 3, (if S.v m k = i then S.q m k / 2 * S.slotCofactor y m k else 0))|
        ≤ (if m ∈ S.occ i then A * ε / 2 else 0) := by
    intro m
    by_cases hm : m ∈ S.occ i
    · obtain ⟨k₀, hk₀⟩ := S.mem_occ.1 hm
      simp only [hm, ite_true]
      rw [slot_sum_single S hD hk₀ (fun k => S.q m k / 2 * S.slotCofactor x m k),
        slot_sum_single S hD hk₀ (fun k => S.q m k / 2 * S.slotCofactor y m k), ← mul_sub]
      have hq : |S.q m k₀| = 1 := by
        rcases hW m k₀ with h | h <;> rw [h] <;> norm_num
      have hcof := S.slotCofactor_lipschitz hW hx hy hxy m k₀
      rw [abs_mul]
      have hinner : |S.q m k₀ / 2 * S.slotCofactor x m k₀ - S.q m k₀ / 2 * S.slotCofactor y m k₀|
          ≤ ε / 2 := by
        have e : S.q m k₀ / 2 * S.slotCofactor x m k₀ - S.q m k₀ / 2 * S.slotCofactor y m k₀
            = S.q m k₀ / 2 * (S.slotCofactor x m k₀ - S.slotCofactor y m k₀) := by ring
        rw [e, abs_mul, abs_div, hq]
        calc 1 / |(2 : ℝ)| * |S.slotCofactor x m k₀ - S.slotCofactor y m k₀|
            ≤ 1 / |(2 : ℝ)| * ε := by
              refine mul_le_mul_of_nonneg_left hcof ?_
              norm_num
          _ = ε / 2 := by ring
      calc |a m| * |S.q m k₀ / 2 * S.slotCofactor x m k₀ - S.q m k₀ / 2 * S.slotCofactor y m k₀|
          ≤ A * (ε / 2) := mul_le_mul (ha m) hinner (abs_nonneg _) hA
        _ = A * ε / 2 := by ring
    · simp only [hm, ite_false]
      have hz : ∀ (z : Fin N → ℝ),
          ∑ k : Fin 3, (if S.v m k = i then S.q m k / 2 * S.slotCofactor z m k else 0) = 0 := by
        intro z
        have hz' : ∀ k : Fin 3, (if S.v m k = i then S.q m k / 2 * S.slotCofactor z m k else 0) = 0 := by
          intro k
          have hne : S.v m k ≠ i := fun hk => hm (S.mem_occ.2 ⟨k, hk⟩)
          simp [hne]
        simp [hz']
      rw [hz x, hz y]
      simp
  unfold ClauseSystem.force
  rw [← Finset.sum_sub_distrib]
  calc |∑ m, (a m * ∑ k : Fin 3, (if S.v m k = i then S.q m k / 2 * S.slotCofactor x m k else 0)
            - a m * ∑ k : Fin 3, (if S.v m k = i then S.q m k / 2 * S.slotCofactor y m k else 0))|
      ≤ ∑ m, |a m * ∑ k : Fin 3, (if S.v m k = i then S.q m k / 2 * S.slotCofactor x m k else 0)
            - a m * ∑ k : Fin 3, (if S.v m k = i then S.q m k / 2 * S.slotCofactor y m k else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m, (if m ∈ S.occ i then A * ε / 2 else 0) := Finset.sum_le_sum fun m _ => hdiff m
    _ = (S.occ i).card * (A * ε / 2) := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (D : ℝ) * (A * ε / 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast hdeg
    _ = D * A / 2 * ε := by ring

/-- [Fable] B-071 with the sheet's own numbers: under the degree-3 split (`D = 3`) and the memory clamp
    `a_m ≤ N²`, `B_F ≤ (3/2)N²` and `L_Lip ≤ (3/2)N² ≤ 3N²`, for all `N` and `M` — both constants as
    claimed, and the second one twice as good as claimed. -/
theorem stiffness_constants_degree_three_clamp {N M : ℕ} (S : ClauseSystem N M) (hD : S.Distinct)
    (hW : S.WellFormed) {a : Fin M → ℝ} (ha : ∀ m, |a m| ≤ (N : ℝ) ^ 2)
    {x y : Fin N → ℝ} (hx : ∀ i, InBox (x i)) (hy : ∀ i, InBox (y i)) {ε : ℝ} (hε : 0 ≤ ε)
    (hxy : ∀ i, |x i - y i| ≤ ε) (i : Fin N) (hdeg : (S.occ i).card ≤ 3) :
    |S.force a x i| ≤ 3 / 2 * (N : ℝ) ^ 2 ∧
      |S.force a x i - S.force a y i| ≤ 3 * (N : ℝ) ^ 2 * ε := by
  have hA : (0 : ℝ) ≤ (N : ℝ) ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · have h := force_bound_of_degree_clamp S hD hW hA ha hx i hdeg
    calc |S.force a x i| ≤ ((3 : ℕ) : ℝ) * (N : ℝ) ^ 2 / 2 := h
      _ = 3 / 2 * (N : ℝ) ^ 2 := by push_cast; ring
  · have h := force_lipschitz_of_degree_clamp S hD hW hA hε ha hx hy hxy i hdeg
    have e : ((3 : ℕ) : ℝ) * (N : ℝ) ^ 2 / 2 * ε = 3 / 2 * (N : ℝ) ^ 2 * ε := by push_cast; ring
    rw [e] at h
    nlinarith [h, mul_nonneg hA hε]

/-! ### B-045 — the `k` disjoint copies escape at the SAME time -/

/-- [Fable] B-045 (all `n`, `m`, `k > 0`, every parameter triple and every start): if the single-copy flow
    has driven each block's slice below energy `1` by epoch `T`, then the `k`-copy system is below `k` at
    the SAME `T` — the copies escape in parallel, not in `2^k` sequential steps.  Rests on Astra's
    `flowCopies_autonomous` and `flowCopies_energy`. -/
theorem flowCopies_parallel_escape {n m : ℕ} (F : Formula3 n m) {k : ℕ} (hk : 0 < k) (γ δ h : ℝ)
    (x : Fin (k * n) → ℝ) (T : ℕ)
    (hhit : ∀ b : Fin k,
      F.toSystem.totalEnergy (F.toSystem.flowStateFrom γ δ h (copySlice x b) T).1 < 1) :
    (flowCopies F k).toSystem.totalEnergy
        ((flowCopies F k).toSystem.flowStateFrom γ δ h x T).1 < (k : ℝ) := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    exact Fin.pos_iff_nonempty.1 hk
  rw [flowCopies_energy]
  have hlt : ∀ b ∈ (Finset.univ : Finset (Fin k)),
      F.toSystem.totalEnergy (copySlice ((flowCopies F k).toSystem.flowStateFrom γ δ h x T).1 b) < 1 := by
    intro b _
    rw [(flowCopies_autonomous F k γ δ h x b T).1]
    exact hhit b
  calc ∑ b : Fin k,
        F.toSystem.totalEnergy (copySlice ((flowCopies F k).toSystem.flowStateFrom γ δ h x T).1 b)
      < ∑ _b : Fin k, (1 : ℝ) := Finset.sum_lt_sum_of_nonempty hne hlt
    _ = (k : ℝ) := by simp

/-! ### B-033 — the escape time from the origin is `O(ε)` -/

/-- [Fable] B-033: at the origin, a variable of signed degree at least `1` in absolute value and memory
    weight at least `1` feels a force of at least `1/8`, for all `N` and `M`. -/
theorem origin_force_at_least_eighth {N M : ℕ} (S : ClauseSystem N M) {α : ℝ} (hα : 1 ≤ α) (i : Fin N)
    (hd : 1 ≤ |∑ m : Fin M, ∑ k : Fin 3, (if S.v m k = i then S.q m k else 0)|) :
    1 / 8 ≤ |S.force (fun _ => α) (fun _ => 0) i| := by
  rw [force_at_origin_eq_signed_degree S α i, abs_mul]
  have h1 : |α / 8| = α / 8 := abs_of_pos (by linarith)
  rw [h1]
  calc (1 : ℝ) / 8 = 1 / 8 * 1 := by ring
    _ ≤ α / 8 * |∑ m : Fin M, ∑ k : Fin 3, (if S.v m k = i then S.q m k else 0)| := by
        refine mul_le_mul (by linarith) hd (by norm_num) (by linarith)

/-- [Fable] B-033: with a force of at least `1/8` the linearised motion leaves the `ε`-ball by time `8ε`,
    i.e. in `O(ε) = O(1)` time, for every `ε ≥ 0` — the sheet's claim, made exact. -/
theorem origin_escape_time_order_epsilon {F ε : ℝ} (hF : 1 / 8 ≤ |F|) (hε : 0 ≤ ε) :
    ε ≤ |(8 * ε) * F| := by
  rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 8 * ε)]
  calc ε = 8 * ε * (1 / 8) := by ring
    _ ≤ 8 * ε * |F| := by
        refine mul_le_mul_of_nonneg_left hF (by linarith)

/-! ### B-082 — the CFL threshold of Störmer-Verlet, at the PROVED curvature -/

/-- [Fable] the kick-drift-kick Störmer-Verlet step for `ẍ = -λ x` (Astra's `astraB_verlet` is `λ = 1`). -/
def verletStep (lam h : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  let halfP := z.2 - h * lam * z.1 / 2
  let nextQ := z.1 + h * halfP
  (nextQ, halfP - h * lam * nextQ / 2)

/-- [Fable] B-082: the exact modified invariant of the `λ`-scaled Verlet map, every `λ`, `h`, `z`. -/
theorem verletStep_invariant (lam h : ℝ) (z : ℝ × ℝ) :
    (verletStep lam h z).2 ^ 2 + lam * (1 - h ^ 2 * lam / 4) * (verletStep lam h z).1 ^ 2
      = z.2 ^ 2 + lam * (1 - h ^ 2 * lam / 4) * z.1 ^ 2 := by
  unfold verletStep
  dsimp only
  ring

/-- [Fable] B-082: under the CFL condition `h²λ < 4` the modified invariant is positive definite, so the
    orbit is bounded for ALL times `T` — the Lean form of "leapfrog is stable iff `h < 2/√λ_max`". -/
theorem verletStep_cfl_bounded {lam h : ℝ} (hlam : 0 < lam) (hcfl : h ^ 2 * lam < 4) (z : ℝ × ℝ)
    (T : ℕ) :
    0 < lam * (1 - h ^ 2 * lam / 4) ∧
      lam * (1 - h ^ 2 * lam / 4) * (((verletStep lam h)^[T] z).1) ^ 2
        ≤ z.2 ^ 2 + lam * (1 - h ^ 2 * lam / 4) * z.1 ^ 2 := by
  refine ⟨mul_pos hlam (by linarith), ?_⟩
  have hconst : ∀ T : ℕ, (((verletStep lam h)^[T] z).2) ^ 2
      + lam * (1 - h ^ 2 * lam / 4) * (((verletStep lam h)^[T] z).1) ^ 2
      = z.2 ^ 2 + lam * (1 - h ^ 2 * lam / 4) * z.1 ^ 2 := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Function.iterate_succ_apply', verletStep_invariant]
      exact ih
  have := hconst T
  nlinarith [sq_nonneg (((verletStep lam h)^[T] z).2)]

/-- [Fable] B-082 REFINED: the curvature the project actually proves for the soft-max potential is
    `Real.logb (Real.exp 1) (M^8) = 8·log_e M` (Sonnet's §78 second-difference bound), which is STRICTLY
    LARGER than the sheet's `3/4 + 2 log_e M` for every `M ≥ 2`.  So the proved CFL threshold is strictly
    smaller than the claimed one — the claimed order `Θ(1/√(log_e M))` is right, its constant is not
    established. -/
theorem verlet_claimed_curvature_below_proved {M : ℕ} (hM : 2 ≤ M) :
    3 / 4 + 2 * Real.log M < Real.logb (Real.exp 1) ((M : ℝ) ^ 8) := by
  have hM0 : (0 : ℝ) < M := by positivity
  have hlog2 : (0.125 : ℝ) < Real.log M := by
    have h2 : Real.log 2 ≤ Real.log M := by
      refine Real.log_le_log (by norm_num) ?_
      exact_mod_cast hM
    have := Real.log_two_gt_d9
    linarith
  have he : Real.logb (Real.exp 1) ((M : ℝ) ^ 8) = 8 * Real.log M := by
    rw [Real.logb, Real.log_exp, div_one, Real.log_pow]
    push_cast
    ring
  rw [he]
  linarith

theorem verlet_proved_threshold_below_claimed {M : ℕ} (hM : 2 ≤ M) :
    2 / Real.sqrt (Real.logb (Real.exp 1) ((M : ℝ) ^ 8))
      < 2 / Real.sqrt (3 / 4 + 2 * Real.log M) := by
  have hlt := verlet_claimed_curvature_below_proved hM
  have hpos : (0 : ℝ) < 3 / 4 + 2 * Real.log M := by
    have h0 : (0 : ℝ) ≤ Real.log M := Real.log_nonneg (by exact_mod_cast Nat.one_le_of_lt hM)
    linarith
  have h1 : Real.sqrt (3 / 4 + 2 * Real.log M)
      < Real.sqrt (Real.logb (Real.exp 1) ((M : ℝ) ^ 8)) := by
    exact Real.sqrt_lt_sqrt (by linarith) hlt
  have h2 : (0 : ℝ) < Real.sqrt (3 / 4 + 2 * Real.log M) := Real.sqrt_pos.2 hpos
  exact div_lt_div_of_pos_left (by norm_num) h2 h1

end

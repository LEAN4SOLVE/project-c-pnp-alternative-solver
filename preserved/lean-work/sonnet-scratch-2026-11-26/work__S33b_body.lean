
/-! ## §33b  [Sonnet] Sheet 002 — bridges, non-vacuity, and the claims the sheet states in prose -/

/-- [Sonnet] CLAIM 061/063: the sheet's concrete clause, as the file's `Clause3` (polarity `b` ↔ negation flag `!b`). -/
def ConcreteClause3.toClause3 {N : ℕ} (c : ConcreteClause3 N) : Clause3 N :=
  (![c.v₁, c.v₂, c.v₃], ![!c.b₁, !c.b₂, !c.b₃])

/-- [Sonnet] CLAIM 061/063: evaluation of the sheet's clause = holding of the file's clause. -/
theorem evalConcreteClause3_iff_holds {N : ℕ} (c : ConcreteClause3 N) (x : Fin N → Bool) :
    evalConcreteClause3 c x = true ↔ c.toClause3.holds x := by
  unfold evalConcreteClause3 Clause3.holds ConcreteClause3.toClause3
  simp [Fin.exists_fin_succ, Bool.or_eq_true, beq_iff_eq, or_assoc]

/-- [Sonnet] the sheet's formula (a list) as the file's `Formula3` (a function on `Fin length`). -/
def listFormula {N : ℕ} (Φ : List (ConcreteClause3 N)) : Formula3 N Φ.length :=
  fun j => (Φ.get j).toClause3

theorem evalConcreteFormula3_iff_satBy {N : ℕ} (Φ : List (ConcreteClause3 N)) (x : Fin N → Bool) :
    evalConcreteFormula3 Φ x = true ↔ (listFormula Φ).satBy x := by
  unfold evalConcreteFormula3 Formula3.satBy listFormula
  rw [List.all_eq_true]
  constructor
  · intro h j
    exact (evalConcreteClause3_iff_holds _ _).1 (h _ (List.get_mem Φ j))
  · intro h c hc
    obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hc
    exact (evalConcreteClause3_iff_holds _ _).2 (h j)

/-- [Sonnet] CLAIM 061/063: the sheet's `IsSatisfiable3` is exactly the file's `Formula3.satisfiable`. -/
theorem IsSatisfiable3_iff_formula3 {N : ℕ} (Φ : List (ConcreteClause3 N)) :
    IsSatisfiable3 Φ ↔ (listFormula Φ).satisfiable := by
  unfold IsSatisfiable3 Formula3.satisfiable
  exact exists_congr fun x => evalConcreteFormula3_iff_satBy Φ x

/-- [Sonnet] CLAIM 063 (exact equivalence, all `N` and all formula lengths): discrete satisfaction of the sheet's
    formula by a Boolean vector `x` ⇔ the continuous cubic violation energy of its spin encoding is exactly `0`. -/
theorem claim063_eval_true_iff_spin_energy_zero {N : ℕ} (Φ : List (ConcreteClause3 N)) (x : Fin N → Bool) :
    evalConcreteFormula3 Φ x = true ↔ (listFormula Φ).toSystem.totalEnergy (spinOf x) = 0 := by
  classical
  rw [evalConcreteFormula3_iff_satBy]
  have h := claim035_vertex_energy_counts_violated_clauses (listFormula Φ).toSystem
    (listFormula Φ).toSystem_wellFormed (spinOf_isBoolVertex x)
  rw [h, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro hs j _
    exact not_not.2 (((listFormula Φ).clauseSat_spinOf_iff x j).2 (hs j))
  · intro hs j
    exact ((listFormula Φ).clauseSat_spinOf_iff x j).1 (not_not.1 (hs (Finset.mem_univ j)))

/-- [Sonnet] CLAIM 062 NON-VACUITY: a concrete computable decider exists and agrees with `IsSatisfiable3` on
    EVERY formula (so a solver claim must agree with this `Bool`). -/
def satDecider {N : ℕ} (Φ : List (ConcreteClause3 N)) : Bool :=
  decide (∃ x : Fin N → Bool, evalConcreteFormula3 Φ x = true)

theorem satDecider_correct {N : ℕ} (Φ : List (ConcreteClause3 N)) :
    satDecider Φ = true ↔ IsSatisfiable3 Φ := by
  unfold satDecider IsSatisfiable3
  exact decide_eq_true_iff

/-- [Sonnet] the sheet's thm1 docstring promises these two facts but the sheet's theorem does not prove them. -/
theorem IsSatisfiable3_nil (N : ℕ) : IsSatisfiable3 ([] : List (ConcreteClause3 N)) :=
  ⟨fun _ => true, by simp [evalConcreteFormula3]⟩

/-- the contradictory 8-clause cube: every sign pattern on variables 0,1,2. -/
def cube8 : List (ConcreteClause3 3) :=
  [⟨0, true, 1, true, 2, true⟩, ⟨0, true, 1, true, 2, false⟩, ⟨0, true, 1, false, 2, true⟩, ⟨0, true, 1, false, 2, false⟩,
   ⟨0, false, 1, true, 2, true⟩, ⟨0, false, 1, true, 2, false⟩, ⟨0, false, 1, false, 2, true⟩, ⟨0, false, 1, false, 2, false⟩]

theorem cube8_unsatisfiable : ¬ IsSatisfiable3 cube8 := by
  unfold IsSatisfiable3 cube8
  decide

/-- [Sonnet] CLAIM 066/067/068 at the level of the SHEET's formula type: energy `< 1/8` anywhere in the box ⇒
    hardware sign-bit extraction `x_i ≥ 0`-style decoding satisfies EVERY clause. -/
theorem claim066_sign_rounding_satisfies_concrete_formula {N : ℕ} (Φ : List (ConcreteClause3 N))
    {x : Fin N → ℝ} (hx : ∀ i, InBox (x i)) (hE : (listFormula Φ).toSystem.totalEnergy x < 1 / 8) :
    evalConcreteFormula3 Φ (fun i => decide (0 < x i)) = true :=
  (evalConcreteFormula3_iff_satBy Φ _).2 (headline_decoded_assignment_satisfies (listFormula Φ) hx hE)

/-- [Sonnet] CLAIM 068 (the clause-level inequality, stated for the file's own energy): if all three literals have the
    wrong sign then the clause energy is at least `1/8`. (`one_univ_pnp_thm5` is the same fact for raw reals.) -/
theorem claim068_wrong_sign_clause_energy_ge_eighth {N M : ℕ} (S : ClauseSystem N M) (x : Fin N → ℝ) (m : Fin M)
    (h : ∀ k, S.q m k * x (S.v m k) ≤ 0) : 1 / 8 ≤ S.clauseEnergy x m := by
  have := one_univ_pnp_thm5_wrong_sign_clause_forces_energy_at_least_one_eighth
    (S.q m 0) (x (S.v m 0)) (S.q m 1) (x (S.v m 1)) (S.q m 2) (x (S.v m 2)) (h 0) (h 1) (h 2)
  have e : S.clauseEnergy x m = ((1 - S.q m 0 * x (S.v m 0)) / 2) * ((1 - S.q m 1 * x (S.v m 1)) / 2) *
      ((1 - S.q m 2 * x (S.v m 2)) / 2) := by
    unfold ClauseSystem.clauseEnergy literalDefect; rw [Fin.prod_univ_three]
  rw [e]; exact this.2.2.2

/-! ### CLAIM 065 (the Keystone) — precise encodings, a refutation of its symmetric-start reading, an open matter -/

/-- [Sonnet] CLAIM 065 read with the sheet's own rounding threshold `1/8` and generic starts (by measure). -/
def KeystoneEighth : Prop :=
  ∃ γ δ h : ℝ, 0 < γ ∧ 0 < δ ∧ 0 < h ∧ h * γ * δ ≤ 1 ∧ ∃ c k : ℕ, ∀ n m (F : Formula3 n m),
    F.Distinct → F.satisfiable →
      ENNReal.ofReal ((2 : ℝ) ^ n / 2) ≤ MeasureTheory.volume
        {x₀ : Fin n → ℝ | (∀ i, InBox (x₀ i)) ∧ ∃ T : ℕ, T ≤ c * (n + m) ^ k + c ∧
          F.toSystem.totalEnergy (F.toSystem.flowStateFrom γ δ h x₀ T).1 < 1 / 8}

/-- [Sonnet] CLAIM 065 read from the SYMMETRIC (origin) start. -/
def KeystoneEighthFromOrigin : Prop :=
  ∃ γ δ h : ℝ, ∃ c k : ℕ, ∀ n m (F : Formula3 n m), F.Distinct → F.satisfiable →
    ∃ T : ℕ, T ≤ c * (n + m) ^ k + c ∧ F.toSystem.totalEnergy (F.toSystem.flowState γ δ h T).1 < 1 / 8

/-- [Sonnet] REFUTATION in Lean of the origin-start reading of CLAIM 065 (for every parameter choice). -/
theorem keystone_origin_start_false : ¬ KeystoneEighthFromOrigin := by
  rintro ⟨γ, δ, h, c, k, hck⟩
  obtain ⟨T, -, hE⟩ := hck 6 8 balancedF balancedF_distinct balancedF_satisfiable
  rw [flowState_origin_energy_constant _ balancedF_balanced] at hE
  norm_num at hE

/-- [Sonnet] the sheet's `1/8` Keystone is at least as strong as open matter 032 (`E < 1/8` ⇒ `E < 1`). -/
theorem keystoneEighth_implies_032 : KeystoneEighth → FlowPolynomialConvergence := by
  rintro ⟨γ, δ, h, hγ, hδ, hh, hhγδ, c, k, hck⟩
  refine ⟨γ, δ, h, hγ, hδ, hh, hhγδ, c, k, fun n m F hF hs => le_trans (hck n m F hF hs) ?_⟩
  refine MeasureTheory.measure_mono fun x₀ hx₀ => ⟨hx₀.1, ?_⟩
  obtain ⟨T, hT, hE⟩ := hx₀.2
  exact ⟨T, hT, by linarith⟩

/-- [Sonnet] OPEN MATTER 065: the sheet's Keystone (generic-start, `1/8` form).  PROOF OR DISPROOF PENDING. -/
theorem open_matter_065_keystone_eighth : KeystoneEighth := by
  sorry

/-! ### CLAIMS 049–051: ranges of the fixed-point state (all `N`) -/

/-- [Sonnet] interval clamp (`clamp_{[lo,hi]}`) stays in `[lo, hi]` — the memory clamp of CLAIM 049 step 4. -/
theorem clamp_interval_mem (lo hi t : ℝ) (h : lo ≤ hi) :
    lo ≤ max lo (min hi t) ∧ max lo (min hi t) ≤ hi :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

/-- [Sonnet] CLAIM 050 (momentum range, all steps): with damping `β ∈ [0,1)`, forces bounded by `Fmax`, and
    `Δt·Fmax ≤ (1-β)·B`, the momentum recursion `p ← β p + Δt F` never leaves `[-B, B]` once started inside. -/
theorem claim050_momentum_stays_in_range (β Δt Fmax B : ℝ) (hβ0 : 0 ≤ β) (hΔ : 0 ≤ Δt)
    (hB : Δt * Fmax ≤ (1 - β) * B) (p F : ℕ → ℝ) (hp0 : |p 0| ≤ B) (hF : ∀ t, |F t| ≤ Fmax)
    (hrec : ∀ t, p (t + 1) = β * p t + Δt * F t) : ∀ t, |p t| ≤ B := by
  intro t
  induction t with
  | zero => exact hp0
  | succ t ih =>
    rw [hrec t]
    calc |β * p t + Δt * F t| ≤ |β * p t| + |Δt * F t| := abs_add_le _ _
      _ = β * |p t| + Δt * |F t| := by rw [abs_mul, abs_mul, abs_of_nonneg hβ0, abs_of_nonneg hΔ]
      _ ≤ β * B + Δt * Fmax := by
          gcongr
          · exact hF t
      _ ≤ B := by nlinarith

/-- [Sonnet] CLAIM 050 instantiated with the sheet's range `B = N³`. -/
theorem claim050_momentum_cubic_range (N : ℕ) (β Δt Fmax : ℝ) (hβ0 : 0 ≤ β) (hΔ : 0 ≤ Δt)
    (hB : Δt * Fmax ≤ (1 - β) * (N : ℝ) ^ 3) (p F : ℕ → ℝ) (hp0 : p 0 = 0) (hF : ∀ t, |F t| ≤ Fmax)
    (hrec : ∀ t, p (t + 1) = β * p t + Δt * F t) : ∀ t, |p t| ≤ (N : ℝ) ^ 3 :=
  claim050_momentum_stays_in_range β Δt Fmax _ hβ0 hΔ hB p F (by rw [hp0]; simp) hF hrec

/-- [Sonnet] CLAIM 051 (no exponential precision blow-up): an integer register value of magnitude at most `N³`
    fits in `⌊log_2 (N³)⌋ + 1` bits, which is `O(log_2 N)`. -/
theorem claim051_register_width_log_bound (N : ℕ) (v : ℤ) (hv : v.natAbs ≤ N ^ 3) :
    v.natAbs < 2 ^ (Nat.log 2 (N ^ 3) + 1) :=
  lt_of_le_of_lt hv (Nat.lt_pow_succ_log_self (by norm_num) _)

theorem claim051_width_at_most_three_log_two_plus_two (N : ℕ) : Nat.log 2 (N ^ 3) ≤ 3 * Nat.log 2 N + 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have h1 : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
    have h2 : N ^ 3 < 2 ^ ((Nat.log 2 N + 1) * 3) := by
      rw [pow_mul]; exact Nat.pow_lt_pow_left h1 (by norm_num : (3:ℕ) ≠ 0)
    have h3 : Nat.log 2 (N ^ 3) < (Nat.log 2 N + 1) * 3 := by
      rw [Nat.log_lt_iff_lt_pow (by norm_num) (pow_ne_zero 3 hN.ne')]; exact h2
    omega

/-! ### CLAIMS 054, 059, 071 and Substrate #2: the bit-level facts -/

/-- [Sonnet] bitwise majority gate of the sheet: `(a & b) | (b & c) | (a & c)`. -/
def maj3 (a b c : BitVec 64) : BitVec 64 := (a &&& b) ||| (b &&& c) ||| (a &&& c)

def majBool (x y z : Bool) : Bool := (x && y) || (y && z) || (x && z)

/-- [Sonnet] CLAIM 059/071, THEOREM 12: lane `i` of the register majority is the majority of lane `i` of the inputs. -/
theorem maj3_lane (a b c : BitVec 64) (i : ℕ) (hi : i < 64) :
    (maj3 a b c).getLsbD i = majBool (a.getLsbD i) (b.getLsbD i) (c.getLsbD i) := by
  simp [maj3, majBool, BitVec.getLsbD_or, BitVec.getLsbD_and]

theorem majBool_iff_two_of_three : ∀ x y z : Bool, majBool x y z = true ↔ 2 ≤ x.toNat + y.toNat + z.toNat := by decide

/-- [Sonnet] CLAIM 059: the backbone mask `(a&b&c) | (~a&~b&~c)` has bit `i` set exactly when all three lanes agree. -/
def backboneMask (a b c : BitVec 64) : BitVec 64 := (a &&& b &&& c) ||| (~~~a &&& ~~~b &&& ~~~c)

theorem backboneMask_lane (a b c : BitVec 64) (i : ℕ) (hi : i < 64) :
    (backboneMask a b c).getLsbD i = true ↔ (a.getLsbD i = b.getLsbD i ∧ b.getLsbD i = c.getLsbD i) := by
  simp only [backboneMask, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
    Bool.true_and, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> decide

/-- [Sonnet] SUBSTRATE #2 (Zhegalkin / ANF): a clause is `1 ⊕ ∏ (1 ⊕ lᵢ)` over GF(2). -/
theorem clause_zhegalkin : ∀ l₁ l₂ l₃ : Bool,
    (l₁ || l₂ || l₃) = xor true (xor true l₁ && (xor true l₂ && xor true l₃)) := by decide

/-- [Sonnet] CLAIM 054: the 4-clause CNF of `x₁ ⊕ x₂ ⊕ x₃ = 1` forbids exactly the four even-parity assignments. -/
def xor3Cnf (a b c : Bool) : Bool :=
  (a || b || c) && (a || !b || !c) && (!a || b || !c) && (!a || !b || c)

theorem xor3Cnf_iff_parity : ∀ a b c : Bool, xor3Cnf a b c = true ↔ xor (xor a b) c = true := by decide

/-- [Sonnet] CLAIM 054 (the local structure): from every satisfying assignment of the parity gadget, flipping ANY single
    bit lands on an assignment that violates exactly one of the four clauses. -/
def xor3Violated (a b c : Bool) : ℕ :=
  (if (a || b || c) then 0 else 1) + (if (a || !b || !c) then 0 else 1) +
  (if (!a || b || !c) then 0 else 1) + (if (!a || !b || c) then 0 else 1)

theorem claim054_single_flip_from_solution_violates_exactly_one :
    ∀ a b c : Bool, xor3Cnf a b c = true →
      xor3Violated (!a) b c = 1 ∧ xor3Violated a (!b) c = 1 ∧ xor3Violated a b (!c) = 1 := by decide

/-! ### Fable's questions QA, QB, QD (comms 0002) -/

/-- [Sonnet] QB: the energy at the origin is `M/8`, and some Boolean vertex does at least as well. -/
theorem exists_vertex_energy_le_origin {N M : ℕ} (S : ClauseSystem N M) (hS : S.Distinct) :
    ∃ y : Fin N → ℝ, IsBoolVertex y ∧ S.totalEnergy y ≤ (M : ℝ) / 8 := by
  obtain ⟨y, hy, hle⟩ := rounding_to_vertex S hS (x := fun _ => (0 : ℝ)) (fun _ => ⟨by norm_num, by norm_num⟩)
  exact ⟨y, hy, by rw [← totalEnergy_origin S]; exact hle⟩

/-- [Sonnet] QB (strict form, all `N`, `M ≥ 1`): for a satisfiable well-formed system some vertex lies STRICTLY below
    the origin's energy, so the balanced origin is never a minimum. -/
theorem satisfiable_system_has_vertex_strictly_below_origin {N M : ℕ} (S : ClauseSystem N M) (hW : S.WellFormed)
    (hM : 0 < M) {y : Fin N → ℝ} (hy : IsBoolVertex y) (hsat : ∀ m, S.ClauseSat y m) :
    S.totalEnergy y < S.totalEnergy (fun _ => 0) := by
  classical
  rw [totalEnergy_origin, claim035_vertex_energy_counts_violated_clauses S hW hy]
  have : (Finset.univ.filter fun m => ¬ S.ClauseSat y m) = ∅ := by
    ext m; simp [hsat m]
  rw [this]; simp; exact_mod_cast hM

/-- [Sonnet] QA: one greedy-rounding step sets coordinate `i` to the sign of its force. -/
noncomputable def ClauseSystem.greedyStep {N M : ℕ} (S : ClauseSystem N M) (x : Fin N → ℝ) (i : Fin N) : Fin N → ℝ :=
  Function.update x i (if 0 ≤ S.force (fun _ => 1) x i then 1 else -1)

/-- [Sonnet] QA: greedy rounding = `N` sequential sign-of-force steps. -/
noncomputable def ClauseSystem.greedyRound {N M : ℕ} (S : ClauseSystem N M) (x : Fin N → ℝ) : Fin N → ℝ :=
  (List.finRange N).foldl S.greedyStep x

theorem ClauseSystem.greedyStep_spec {N M : ℕ} (S : ClauseSystem N M) (hS : S.Distinct) {x : Fin N → ℝ}
    (hx : ∀ i, InBox (x i)) (i : Fin N) :
    (∀ j, InBox (S.greedyStep x i j)) ∧ (S.greedyStep x i i = 1 ∨ S.greedyStep x i i = -1) ∧
      (∀ j, j ≠ i → S.greedyStep x i j = x j) ∧ S.totalEnergy (S.greedyStep x i) ≤ S.totalEnergy x := by
  unfold ClauseSystem.greedyStep
  have hE := totalEnergy_update_exact S hS x i (if 0 ≤ S.force (fun _ => 1) x i then 1 else -1)
  refine ⟨?_, ?_, fun j hj => Function.update_of_ne hj _ _, ?_⟩
  · intro j
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self]; split_ifs <;> constructor <;> norm_num
    · simp only [Function.update_of_ne hj]; exact hx j
  · simp only [Function.update_self]; split_ifs <;> simp
  · rw [hE]
    obtain ⟨h1, h2⟩ := hx i
    split_ifs with hF
    · nlinarith
    · push Not at hF; nlinarith

/-- [Sonnet] QA (all `N`, `M`; distinct): greedy rounding returns a Boolean vertex of energy at most `E(x)`. -/
theorem ClauseSystem.greedyRound_vertex_and_energy {N M : ℕ} (S : ClauseSystem N M) (hS : S.Distinct)
    {x : Fin N → ℝ} (hx : ∀ i, InBox (x i)) :
    IsBoolVertex (S.greedyRound x) ∧ S.totalEnergy (S.greedyRound x) ≤ S.totalEnergy x := by
  have key : ∀ (l : List (Fin N)) (x : Fin N → ℝ), (∀ i, InBox (x i)) →
      (∀ i, InBox ((l.foldl S.greedyStep x) i)) ∧ (∀ i ∈ l, (l.foldl S.greedyStep x) i = 1 ∨ (l.foldl S.greedyStep x) i = -1) ∧
      (∀ i, i ∉ l → (l.foldl S.greedyStep x) i = x i) ∧ S.totalEnergy (l.foldl S.greedyStep x) ≤ S.totalEnergy x := by
    intro l
    induction l with
    | nil => intro x hx; exact ⟨hx, by simp, by simp, le_rfl⟩
    | cons a l ih =>
      intro x hx
      simp only [List.foldl_cons]
      obtain ⟨b1, b2, b3, b4⟩ := S.greedyStep_spec hS hx a
      obtain ⟨c1, c2, c3, c4⟩ := ih (S.greedyStep x a) b1
      refine ⟨c1, ?_, ?_, le_trans c4 b4⟩
      · intro i hi
        by_cases hil : i ∈ l
        · exact c2 i hil
        · have hia : i = a := by simpa [hil] using hi
          subst hia
          rw [c3 i hil]; exact b2
      · intro i hi
        have hia : i ≠ a := fun e => hi (by simp [e])
        have hil : i ∉ l := fun e => hi (List.mem_cons_of_mem _ e)
        rw [c3 i hil, b3 i hia]
  obtain ⟨-, k2, -, k4⟩ := key (List.finRange N) x hx
  exact ⟨fun i => k2 i (List.mem_finRange i), k4⟩

/-- [Sonnet] QD (counting form of the planted majority bias): over the 7 satisfying sign patterns, the signed count
    (`+1` agree with planted, `-1` disagree) of any fixed literal is exactly `+1`, i.e. mean `1/7`. -/
theorem planted_pattern_signed_sum (k : Fin 3) :
    (∑ p ∈ Finset.univ.filter (fun p : Fin 3 → Bool => ∃ j, p j = true), (if p k then (1 : ℤ) else -1)) = 1 := by
  fin_cases k <;> decide

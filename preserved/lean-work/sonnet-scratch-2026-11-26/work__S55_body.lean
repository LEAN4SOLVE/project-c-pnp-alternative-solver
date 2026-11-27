/-! # §55 [GPT Astra] ASI Answer Group A (B-set): pinning step, sharp gap-one threshold, harmonic energy and
    pair-flip curvature, soft-max sandwich, floor truncation, Tovey/Hall satisfiability.
    Every statement is for ALL `N`, `M` (or all `b`, `d`); no finite instance is a goal except the sharpness witness. -/

/-- [GPT Astra] B-013/B-016 (conditional-expectation pinning step, all `N`, `M`): inside the box, one of the two
    endpoint values of coordinate `i` does not increase the energy. -/
theorem astra_pin_endpoint {N M : ℕ} (S : ClauseSystem N M) (hS : S.Distinct) (x : Fin N → ℝ) (i : Fin N)
    (hx : InBox (x i)) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ S.totalEnergy (Function.update x i s) ≤ S.totalEnergy x := by
  obtain ⟨h1, h2⟩ := hx
  by_cases hF : 0 ≤ S.force (fun _ => 1) x i
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [totalEnergy_update_exact S hS x i 1]
    nlinarith [mul_nonneg (sub_nonneg.2 h2) hF]
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [totalEnergy_update_exact S hS x i (-1)]
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 + x i) (by linarith : (0:ℝ) ≤ -S.force (fun _ => 1) x i)]

/-- [GPT Astra] B-013…B-019, B-031 (decoder, all `n`, `m`; distinct variables): any box point of energy `< 1`
    yields a satisfying Boolean assignment (the conditional-expectation decoder is `headline_gap_one`). -/
theorem astra_decoder_exists {n m : ℕ} (F : Formula3 n m) (hF : F.Distinct) {x : Fin n → ℝ}
    (hx : ∀ i, InBox (x i)) (hE : F.toSystem.totalEnergy x < 1) : ∃ a : Fin n → Bool, F.satBy a :=
  (headline_gap_one F hF).2 ⟨x, hx, hE⟩

/-- [GPT Astra] B-003 witness: the 8 clauses on 3 variables, one per sign pattern (clause `j` is violated exactly
    by the assignment whose bits spell `j`). -/
def astraCube8 : Formula3 3 8 := fun j => (fun k => k, fun k => decide ((j.val / 2 ^ k.val) % 2 = 1))

theorem astraCube8_distinct : astraCube8.Distinct := fun _ => fun _ _ h => h

theorem astraCube8_unsat : ¬ astraCube8.satisfiable := by
  unfold Formula3.satisfiable Formula3.satBy Clause3.holds astraCube8
  decide

theorem astraCube8_origin_energy : astraCube8.toSystem.totalEnergy (fun _ => 0) = 1 := by
  simp [ClauseSystem.totalEnergy, ClauseSystem.clauseEnergy, literalDefect, Formula3.toSystem,
    Fin.prod_univ_three, Fin.sum_univ_eight]
  norm_num

/-- [GPT Astra] B-003 (gap-one threshold is SHARP): below `1` the energy decodes (`headline_gap_one`), but for every
    `θ > 1` there is a distinct-variable unsatisfiable formula whose energy dips below `θ` at a box point. -/
theorem astra_gap_one_threshold_sharp :
    ∀ θ : ℝ, 1 < θ → ∃ F : Formula3 3 8, F.Distinct ∧ ¬ F.satisfiable ∧
      ∃ x : Fin 3 → ℝ, (∀ i, InBox (x i)) ∧ F.toSystem.totalEnergy x < θ := fun θ hθ =>
  ⟨astraCube8, astraCube8_distinct, astraCube8_unsat, fun _ => 0, fun _ => ⟨by norm_num, by norm_num⟩,
    by rw [astraCube8_origin_energy]; exact hθ⟩

/-- [GPT Astra] B-005 (harmonic energy, all `N`, `M`; distinct): the discrete Laplacian in every coordinate vanishes. -/
theorem astra_energy_harmonic_coord {N M : ℕ} (S : ClauseSystem N M) (hS : S.Distinct) (x : Fin N → ℝ)
    (i : Fin N) (s : ℝ) :
    S.totalEnergy (Function.update x i (x i + s)) + S.totalEnergy (Function.update x i (x i - s))
      = 2 * S.totalEnergy x := by
  rw [totalEnergy_update_exact S hS x i, totalEnergy_update_exact S hS x i]; ring

theorem astra_energy_laplacian_zero {N M : ℕ} (S : ClauseSystem N M) (hS : S.Distinct) (x : Fin N → ℝ) (s : ℝ) :
    ∑ i : Fin N, (S.totalEnergy (Function.update x i (x i + s)) + S.totalEnergy (Function.update x i (x i - s))
      - 2 * S.totalEnergy x) = 0 :=
  Finset.sum_eq_zero fun i _ => by rw [astra_energy_harmonic_coord S hS x i s]; ring

/-- [GPT Astra] energy is affine in each coordinate, expressed through the two endpoint values. -/
theorem astra_energy_affine_coord {N M : ℕ} (S : ClauseSystem N M) (hS : S.Distinct) (y : Fin N → ℝ)
    (i : Fin N) (t : ℝ) :
    S.totalEnergy (Function.update y i t) = S.totalEnergy (Function.update y i 0)
      + t * (S.totalEnergy (Function.update y i 1) - S.totalEnergy (Function.update y i 0)) := by
  rw [totalEnergy_update_exact S hS y i t, totalEnergy_update_exact S hS y i 0,
    totalEnergy_update_exact S hS y i 1]; ring

/-- [GPT Astra] the energy on the `(x_i, x_j)` plane through `x`. -/
noncomputable def astraGrid {N M : ℕ} (S : ClauseSystem N M) (x : Fin N → ℝ) (i j : Fin N) (t u : ℝ) : ℝ :=
  S.totalEnergy (Function.update (Function.update x i t) j u)

/-- [GPT Astra] the mixed (Hessian) coefficient `H_ij` of the multilinear energy. -/
noncomputable def astraMixed {N M : ℕ} (S : ClauseSystem N M) (x : Fin N → ℝ) (i j : Fin N) : ℝ :=
  astraGrid S x i j 1 1 - astraGrid S x i j 1 0 - astraGrid S x i j 0 1 + astraGrid S x i j 0 0

/-- [GPT Astra] B-005 (bilinearity, all `N`, `M`; `i ≠ j`). -/
theorem astra_energy_bilinear {N M : ℕ} (S : ClauseSystem N M) (hS : S.Distinct) (x : Fin N → ℝ)
    {i j : Fin N} (hij : i ≠ j) (t u : ℝ) :
    astraGrid S x i j t u = astraGrid S x i j 0 0 + t * (astraGrid S x i j 1 0 - astraGrid S x i j 0 0)
      + u * (astraGrid S x i j 0 1 - astraGrid S x i j 0 0) + t * u * astraMixed S x i j := by
  have hu : ∀ t' v, astraGrid S x i j t' v = astraGrid S x i j t' 0 + v * (astraGrid S x i j t' 1 - astraGrid S x i j t' 0) :=
    fun t' v => astra_energy_affine_coord S hS (Function.update x i t') j v
  have ht : ∀ t' v, astraGrid S x i j t' v = astraGrid S x i j 0 v + t' * (astraGrid S x i j 1 v - astraGrid S x i j 0 v) := by
    intro t' v
    unfold astraGrid
    rw [Function.update_comm hij t' v x, Function.update_comm hij 0 v x, Function.update_comm hij 1 v x]
    exact astra_energy_affine_coord S hS (Function.update x j v) i t'
  unfold astraMixed
  rw [hu t u, ht t 0, ht t 1]
  ring

/-- [GPT Astra] the grid at the base point is the energy at `x`. -/
theorem astraGrid_base {N M : ℕ} (S : ClauseSystem N M) (x : Fin N → ℝ) (i j : Fin N) :
    astraGrid S x i j (x i) (x j) = S.totalEnergy x := by
  unfold astraGrid; simp

/-- [GPT Astra] B-005 (pair-flip curvature, all `N`, `M`; `i ≠ j`): along `v = e_i + τ e_j` the second difference
    of the energy is exactly `2 τ H_ij s²`. -/
theorem astra_pair_flip_second_difference {N M : ℕ} (S : ClauseSystem N M) (hS : S.Distinct) (x : Fin N → ℝ)
    {i j : Fin N} (hij : i ≠ j) (s τ : ℝ) :
    astraGrid S x i j (x i + s) (x j + τ * s) + astraGrid S x i j (x i - s) (x j - τ * s) - 2 * S.totalEnergy x
      = 2 * τ * astraMixed S x i j * s ^ 2 := by
  have h1 := astra_energy_bilinear S hS x hij (x i + s) (x j + τ * s)
  have h2 := astra_energy_bilinear S hS x hij (x i - s) (x j - τ * s)
  have h3 := astra_energy_bilinear S hS x hij (x i) (x j)
  have h0 := astraGrid_base S x i j
  linear_combination h1 + h2 - 2 * h3 + 2 * h0

/-- [GPT Astra] B-005 (pair-flip escape direction): a sign `τ = ±1` makes the second difference exactly `-2|H_ij| s²`
    (for `s = 1` this is `vᵀHv = -2|H_ij|` with `v = e_i - sign(H_ij) e_j`). -/
theorem astra_pair_flip_negative_curvature {N M : ℕ} (S : ClauseSystem N M) (hS : S.Distinct) (x : Fin N → ℝ)
    {i j : Fin N} (hij : i ≠ j) (s : ℝ) :
    ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧
      astraGrid S x i j (x i + s) (x j + τ * s) + astraGrid S x i j (x i - s) (x j - τ * s) - 2 * S.totalEnergy x
        = -2 * |astraMixed S x i j| * s ^ 2 := by
  by_cases hH : 0 ≤ astraMixed S x i j
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [astra_pair_flip_second_difference S hS x hij, abs_of_nonneg hH]; ring
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [astra_pair_flip_second_difference S hS x hij, abs_of_neg (not_le.1 hH)]; ring

/-- [GPT Astra] B-022…B-026 (soft-max sandwich, base `b > 1`, all `M > 0`): `V = log_b(Σ b^{C_m})` lies between
    `max C` and `max C + log_b M`. -/
theorem astra_softmax_lower {M : ℕ} {b : ℝ} (hb : 1 < b) (C : Fin M → ℝ) (m : Fin M) :
    C m ≤ Real.logb b (∑ k, b ^ C k) := by
  have hpos : ∀ k, 0 < b ^ C k := fun k => Real.rpow_pos_of_pos (by linarith) _
  have hle : b ^ C m ≤ ∑ k, b ^ C k :=
    Finset.single_le_sum (f := fun k => b ^ C k) (fun k _ => (hpos k).le) (Finset.mem_univ m)
  exact (Real.le_logb_iff_rpow_le hb (lt_of_lt_of_le (hpos m) hle)).2 hle

theorem astra_softmax_upper {M : ℕ} (hM : 0 < M) {b : ℝ} (hb : 1 < b) (C : Fin M → ℝ) (c : ℝ)
    (hc : ∀ m, C m ≤ c) :
    Real.logb b (∑ k, b ^ C k) ≤ c + Real.logb b (M : ℝ) := by
  have hb0 : 0 < b := by linarith
  have hpos : ∀ k, 0 < b ^ C k := fun k => Real.rpow_pos_of_pos hb0 _
  have hsum : 0 < ∑ k, b ^ C k := Finset.sum_pos (fun k _ => hpos k) ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hle : ∑ k, b ^ C k ≤ (M : ℝ) * b ^ c := by
    calc ∑ k, b ^ C k ≤ ∑ _k : Fin M, b ^ c :=
          Finset.sum_le_sum fun k _ => Real.rpow_le_rpow_of_exponent_le hb.le (hc k)
      _ = (M : ℝ) * b ^ c := by simp
  calc Real.logb b (∑ k, b ^ C k) ≤ Real.logb b ((M : ℝ) * b ^ c) := Real.logb_le_logb_of_le hb hsum hle
    _ = c + Real.logb b (M : ℝ) := by
        rw [Real.logb_mul hMr.ne' (Real.rpow_pos_of_pos hb0 _).ne', Real.logb_rpow hb0 hb.ne']; ring

/-- [GPT Astra] B-024 (`b = M^8`, all `M ≥ 2`): `log_{M^8}(M) = 1/8`. -/
theorem astra_logb_pow8_self {M : ℕ} (hM : 2 ≤ M) : Real.logb ((M : ℝ) ^ 8) (M : ℝ) = 1 / 8 := by
  have hMr : (1 : ℝ) < M := by exact_mod_cast hM
  have hlog : 0 < Real.log (M : ℝ) := Real.log_pos hMr
  rw [Real.logb, Real.log_pow]
  push_cast
  field_simp

/-- [GPT Astra] B-022…B-026 capstone (all `M ≥ 2`, `b = M^8`): the soft-max over `M` integer-or-real clause scores
    exceeds the true maximum by at most `1/8`. -/
theorem astra_softmax_gap_eighth {M : ℕ} (hM : 2 ≤ M) (C : Fin M → ℝ) :
    ∃ m0 : Fin M, (∀ m, C m ≤ C m0) ∧ C m0 ≤ Real.logb ((M : ℝ) ^ 8) (∑ k, ((M : ℝ) ^ 8) ^ C k) ∧
      Real.logb ((M : ℝ) ^ 8) (∑ k, ((M : ℝ) ^ 8) ^ C k) ≤ C m0 + 1 / 8 := by
  have hMr : (1 : ℝ) < M := by exact_mod_cast hM
  have hb : (1 : ℝ) < (M : ℝ) ^ 8 := one_lt_pow₀ hMr (by norm_num)
  have : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  obtain ⟨m0, -, hm0⟩ := Finset.exists_max_image Finset.univ C Finset.univ_nonempty
  refine ⟨m0, fun m => hm0 m (Finset.mem_univ m), astra_softmax_lower hb C m0, ?_⟩
  have := astra_softmax_upper (by omega) hb C (C m0) fun m => hm0 m (Finset.mem_univ m)
  rwa [astra_logb_pow8_self hM] at this

/-- [GPT Astra] soft-max weights are a probability vector (all `b`, `M > 0`). -/
theorem astra_softmax_weights_sum_one {M : ℕ} (hM : 0 < M) {b : ℝ} (hb : 0 < b) (C : Fin M → ℝ) :
    ∑ m, b ^ C m / ∑ k, b ^ C k = 1 := by
  have hsum : 0 < ∑ k, b ^ C k :=
    Finset.sum_pos (fun k _ => Real.rpow_pos_of_pos hb _) ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  rw [← Finset.sum_div]; exact div_self hsum.ne'

/-- [GPT Astra] B-025 (`thm5`): the weight `a* = b/(b+M-1)` exceeds `1/2` exactly when `b > M-1`; in particular at
    `b = M^8` for every real `M ≥ 1`. -/
theorem astra_weight_above_half {b M : ℝ} (hb : 0 < b) (hM1 : 1 ≤ M) (hM : M - 1 < b) : 1 / 2 < b / (b + M - 1) := by
  have hd : 0 < b + M - 1 := by linarith
  rw [lt_div_iff₀ hd]; linarith

theorem astra_weight_above_half_pow8 {M : ℝ} (hM : 1 ≤ M) : 1 / 2 < M ^ 8 / (M ^ 8 + M - 1) :=
  astra_weight_above_half (by positivity) hM (by nlinarith [le_self_pow₀ hM (by norm_num : (8 : ℕ) ≠ 0)])

/-- [GPT Astra] B-004/B-067 (floor truncation, all integers `x` and all divisors `d > 0`; `d = 2^k` is `x >> k`):
    `0 ≤ x/d - ⌊x/d⌋ ≤ (d-1)/d`. -/
theorem astra_floor_div_error (x d : ℤ) (hd : 0 < d) :
    0 ≤ (x : ℝ) / d - ((x / d : ℤ) : ℝ) ∧ (x : ℝ) / d - ((x / d : ℤ) : ℝ) ≤ ((d : ℝ) - 1) / d := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hdecomp : (x : ℝ) = d * ((x / d : ℤ) : ℝ) + ((x % d : ℤ) : ℝ) := by
    exact_mod_cast (Int.mul_ediv_add_emod x d).symm
  have hr0 : (0 : ℝ) ≤ ((x % d : ℤ) : ℝ) := by exact_mod_cast Int.emod_nonneg x hd.ne'
  have hr1 : ((x % d : ℤ) : ℝ) ≤ (d : ℝ) - 1 := by
    have := Int.emod_lt_of_pos x hd
    have : x % d ≤ d - 1 := by omega
    exact_mod_cast this
  have key : (x : ℝ) / d - ((x / d : ℤ) : ℝ) = ((x % d : ℤ) : ℝ) / d := by
    rw [hdecomp]; field_simp; ring
  rw [key]
  exact ⟨div_nonneg hr0 hdr.le, div_le_div_of_nonneg_right hr1 hdr.le⟩

theorem astra_shift10_error (x : ℤ) :
    0 ≤ (x : ℝ) / 1024 - ((x / 1024 : ℤ) : ℝ) ∧ (x : ℝ) / 1024 - ((x / 1024 : ℤ) : ℝ) ≤ 1023 / 1024 := by
  have := astra_floor_div_error x 1024 (by norm_num)
  norm_num at this ⊢
  exact this

/-- [GPT Astra] the variables of clause `j`. -/
def Formula3.varsOf {n m : ℕ} (F : Formula3 n m) (j : Fin m) : Finset (Fin n) := Finset.univ.image (F j).1

/-- [GPT Astra] the clauses containing variable `i`. -/
def Formula3.occurrences {n m : ℕ} (F : Formula3 n m) (i : Fin n) : Finset (Fin m) :=
  Finset.univ.filter fun j => i ∈ F.varsOf j

/-- [GPT Astra] B-002 (Tovey/Hall, all `n`, `m`): a 3-CNF whose clauses have three distinct variables and in which
    every variable occurs in at most three clauses is satisfiable. -/
theorem astra_tovey_hall {n m : ℕ} (F : Formula3 n m) (hF : F.Distinct)
    (hocc : ∀ i, (F.occurrences i).card ≤ 3) : F.satisfiable := by
  classical
  have hcard : ∀ j, (F.varsOf j).card = 3 := fun j => by
    unfold Formula3.varsOf
    rw [Finset.card_image_of_injective _ (hF j)]; simp
  have hall : ∀ J : Finset (Fin m), J.card ≤ (J.biUnion F.varsOf).card := by
    intro J
    have h := Finset.card_mul_le_card_mul (s := J) (t := J.biUnion F.varsOf)
      (r := fun j i => i ∈ F.varsOf j) (m := 3) (n := 3)
      (fun j hj => by
        have hsub : F.varsOf j ⊆ J.biUnion F.varsOf := Finset.subset_biUnion_of_mem F.varsOf hj
        have : (J.biUnion F.varsOf).bipartiteAbove (fun j i => i ∈ F.varsOf j) j = F.varsOf j := by
          ext i; simp only [Finset.mem_bipartiteAbove]
          exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
        rw [this, hcard j])
      (fun i hi => by
        refine le_trans (Finset.card_le_card ?_) (hocc i)
        intro j hj
        simp only [Finset.mem_bipartiteBelow] at hj
        simp [Formula3.occurrences, hj.2])
    omega
  obtain ⟨f, hfinj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective F.varsOf).1 hall
  have hk : ∀ j, ∃ k, (F j).1 k = f j := fun j => by
    have := hf j
    simp only [Formula3.varsOf, Finset.mem_image, Finset.mem_univ, true_and] at this
    exact this
  choose kk hkk using hk
  refine ⟨fun i => if h : ∃ j, f j = i then !((F h.choose).2 (kk h.choose)) else true, fun j => ?_⟩
  refine ⟨kk j, ?_⟩
  have hex : ∃ j', f j' = f j := ⟨j, rfl⟩
  have hch : hex.choose = j := hfinj hex.choose_spec
  rw [hkk j]
  simp only [dif_pos hex]
  rw [hch]

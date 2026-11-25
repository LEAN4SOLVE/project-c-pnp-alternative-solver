/-! # §84 [GPT Astra] Extraction certificates, radix four, and force and memory identities -/

noncomputable section

/-- Inputs are the evaluations of the signed literals at one assignment. -/
inductive Astra43XorCert where
  | explicitRow (lhs rhs : Bool)
  | equivalence (p q : Bool)
  | evenBlock (p q r : Bool)
  | oddBlock (p q r : Bool)

def astra43CertPremise : Astra43XorCert → Prop
  | .explicitRow x b => x = b
  | .equivalence p q => (!p || q) = true ∧ (p || !q) = true
  | .evenBlock p q r => (!p || q || r) = true ∧ (p || !q || r) = true ∧
      (p || q || !r) = true ∧ (!p || !q || !r) = true
  | .oddBlock p q r => (p || q || r) = true ∧ (p || !q || !r) = true ∧
      (!p || q || !r) = true ∧ (!p || !q || r) = true

def astra43CertEquation : Astra43XorCert → Prop
  | .explicitRow x b => x = b
  | .equivalence p q => (p ^^ q) = false
  | .evenBlock p q r => (p ^^ q ^^ r) = false
  | .oddBlock p q r => (p ^^ q ^^ r) = true

theorem astra43_xor_certificate_sound (c : Astra43XorCert) :
    astra43CertPremise c → astra43CertEquation c := by
  cases c with
  | explicitRow _ _ => exact id
  | equivalence p q =>
    rintro ⟨h₁, h₂⟩
    exact bset_equivalence_pair_sound p q h₁ h₂
  | evenBlock p q r =>
    rintro ⟨h₁, h₂, h₃, h₄⟩
    exact bset_xor_block_sound_even p q r h₁ h₂ h₃ h₄
  | oddBlock p q r =>
    rintro ⟨h₁, h₂, h₃, h₄⟩
    exact bset_xor_block_sound_odd p q r h₁ h₂ h₃ h₄

theorem astra43_all_extracted_rows_preserve_solutions {A : Type*} (models : A → Prop)
    (certs : List (A → Astra43XorCert))
    (sources : ∀ a, models a → ∀ c ∈ certs, astra43CertPremise (c a)) (a : A) :
    models a ↔ models a ∧ ∀ c ∈ certs, astra43CertEquation (c a) := by
  exact ⟨fun ha => ⟨ha, fun c hc => astra43_xor_certificate_sound _ (sources a ha c hc)⟩, And.left⟩

def astra43Radix4 : List ℕ → ℕ
  | [] => 0
  | a :: as => a + 4 * astra43Radix4 as

/-- Equal-sized incidence columns with entries at most three have a unique base-four encoding. -/
theorem astra43_radix4_injective (xs ys : List ℕ) (len : xs.length = ys.length)
    (hx : ∀ d ∈ xs, d < 4) (hy : ∀ d ∈ ys, d < 4)
    (eqn : astra43Radix4 xs = astra43Radix4 ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      have bx : x < 4 := hx x (by simp)
      have by' : y < 4 := hy y (by simp)
      change x + 4 * astra43Radix4 xs = y + 4 * astra43Radix4 ys at eqn
      have hxy : x = y := by omega
      have htail : astra43Radix4 xs = astra43Radix4 ys := by omega
      have hxs : xs = ys := by
        exact ih ys (by simpa using len)
          (fun d hd => hx d (List.mem_cons_of_mem _ hd))
          (fun d hd => hy d (List.mem_cons_of_mem _ hd)) htail
      simp [hxy, hxs]

theorem astra43_anf_or (p q r : Bool) :
    (!( (!p) && (!q) && (!r))) = (p || q || r) := by
  cases p <;> cases q <;> cases r <;> decide

theorem astra43_total_memory_balance {M : ℕ} (γ δ : ℝ) (energy memory : Fin M → ℝ) :
    (∑ m, memBounded γ δ (energy m) (memory m)) =
      γ * ((∑ m, energy m) - δ * ∑ m, (memory m - 1)) := by
  simp only [memBounded, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]

theorem astra43_memory_sum_derivative {M : ℕ} (γ δ t : ℝ) (E : Fin M → ℝ) (a : Fin M → ℝ → ℝ)
    (law : ∀ m, HasDerivAt (a m) (memBounded γ δ (E m) (a m t)) t) :
    HasDerivAt (fun s => ∑ m, a m s) (γ * ((∑ m, E m) - δ * ∑ m, (a m t - 1))) t := by
  rw [← astra43_total_memory_balance γ δ E (fun m => a m t)]
  exact HasDerivAt.fun_sum (u := Finset.univ) (fun m _ => law m)

theorem astra43_undamped_clock {M : ℕ} (γ : ℝ) (energy memory : Fin M → ℝ)
    (hg : 0 < γ) (he : 1 ≤ ∑ m, energy m) :
    γ ≤ ∑ m, memBounded γ 0 (energy m) (memory m) := by
  rw [astra43_total_memory_balance]
  simp only [zero_mul, sub_zero]
  nlinarith [mul_nonneg hg.le (sub_nonneg.mpr he)]

/-- One forced positive literal with two false companions is counterbalanced
by four negative occurrences whose two other literal defects are 1/2 each. -/
theorem astra43_unit_force_cancellation :
    forceOnFirst 1 1 1 (-1) 1 (-1) + 4 * forceOnFirst 1 (-1) 1 0 1 0 = 0 := by
  norm_num [forceOnFirst, literalDefect]

/-- The unit weight exceeds the total opposing force by an arbitrarily small margin. -/
theorem astra43_dominant_unit_force (ε : ℝ) (hε : 0 < ε) :
    0 < forceOnFirst (1+ε) 1 1 (-1) 1 (-1) + 4 * forceOnFirst 1 (-1) 1 0 1 0 ∧
    forceOnFirst (1+ε) 1 1 (-1) 1 (-1) + 4 * forceOnFirst 1 (-1) 1 0 1 0 = ε / 2 := by
  have he : forceOnFirst (1+ε) 1 1 (-1) 1 (-1) + 4 * forceOnFirst 1 (-1) 1 0 1 0 = ε / 2 := by
    unfold forceOnFirst literalDefect
    ring
  exact ⟨by rw [he]; positivity, he⟩

theorem astra43_two_disjoint_clause_PL_ratio (t : ℝ) :
    6 * (t^2/16)^2 = (3*t/16) * (t^3/8) := by ring

/-- Product-distribution expectation for an arbitrary Boolean violation counter.
The list determines the coordinate order. -/
noncomputable def astra43Expectation : List ℝ → (List Bool → ℕ) → ℝ
  | [], f => f []
  | p :: ps, f =>
    (1-p) * astra43Expectation ps (fun s => f (false :: s)) +
    p * astra43Expectation ps (fun s => f (true :: s))

noncomputable def astra43Decode : List ℝ → (List Bool → ℕ) → List Bool
  | [], _ => []
  | _ :: ps, f =>
    if astra43Expectation ps (fun s => f (false :: s)) ≤ astra43Expectation ps (fun s => f (true :: s))
    then false :: astra43Decode ps (fun s => f (false :: s))
    else true :: astra43Decode ps (fun s => f (true :: s))

theorem astra43_decode_arbitrary_counter (ps : List ℝ) (f : List Bool → ℕ)
    (box : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1) :
    (astra43Decode ps f).length = ps.length ∧
    (f (astra43Decode ps f) : ℝ) ≤ astra43Expectation ps f := by
  induction ps generalizing f with
  | nil => simp [astra43Decode, astra43Expectation]
  | cons p ps ih =>
    obtain ⟨hp, hu⟩ := box p (by simp)
    have tailBox : ∀ q ∈ ps, 0 ≤ q ∧ q ≤ 1 := fun q hq => box q (by simp [hq])
    let lo := astra43Expectation ps (fun s => f (false :: s))
    let hi := astra43Expectation ps (fun s => f (true :: s))
    by_cases h : lo ≤ hi
    · obtain ⟨len, val⟩ := ih (fun s => f (false :: s)) tailBox
      have bound : lo ≤ (1-p)*lo + p*hi := by nlinarith [mul_nonneg hp (sub_nonneg.mpr h)]
      have choice : astra43Decode (p :: ps) f =
          false :: astra43Decode ps (fun s => f (false :: s)) := by
        rw [astra43Decode]
        split
        · rfl
        · rename_i hn
          exact False.elim (hn h)
      rw [choice]
      exact ⟨congrArg Nat.succ len, le_trans val bound⟩
    · obtain ⟨len, val⟩ := ih (fun s => f (true :: s)) tailBox
      have bound : hi ≤ (1-p)*lo + p*hi := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr (le_of_lt (lt_of_not_ge h)))]
      have choice : astra43Decode (p :: ps) f =
          true :: astra43Decode ps (fun s => f (true :: s)) := by
        rw [astra43Decode]
        split
        · rename_i hy
          exact False.elim (h hy)
        · rfl
      rw [choice]
      exact ⟨congrArg Nat.succ len, le_trans val bound⟩

theorem astra43_decode_below_one (ps : List ℝ) (f : List Bool → ℕ)
    (box : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1) (hit : astra43Expectation ps f < 1) :
    (astra43Decode ps f).length = ps.length ∧ f (astra43Decode ps f) = 0 := by
  obtain ⟨hlen, hle⟩ := astra43_decode_arbitrary_counter ps f box
  exact ⟨hlen, layer43_thm2_energy_below_one_deterministic_conditional_expectation_zero_violations
    _ _ hit hle⟩

theorem astra43_binary_padding (C p : ℝ) : C*p + C*(1-p) = C := by ring

theorem astra43_unary_padding (C p q : ℝ) :
    C*p*q + C*p*(1-q) + C*(1-p)*q + C*(1-p)*(1-q) = C := by ring

/-- A pointwise sufficient soft threshold for the ordinary total-energy decoder. -/
theorem astra43_soft_total_threshold {M : ℕ} (hM : 0 < M) {b c : ℝ}
    (hb : 1 < b) (hc : 1 < c) (E : Fin M → ℝ)
    (hit : astraB_soft b c E < Real.logb b (M:ℝ) + 1 / (M:ℝ)) :
    ∑ i, E i < 1 := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have hj := astraB_soft_mean_lower hM hb hc E (u := (∑ i, E i) / (M:ℝ))
    (by field_simp [ne_of_gt hm] <;> ring)
  have h : (∑ i, E i) / (M:ℝ) < 1 / (M:ℝ) := by linarith
  exact (div_lt_div_iff_of_pos_right hm).mp h

/-- Equal clause energies 1/64 meet the repaired sign-decoding threshold at total energy one. -/
theorem astra43_repaired_soft_gap {c : ℝ} (hc : 1 < c) :
    (∑ _ : Fin 64, (1:ℝ)/64) = 1 ∧
    astraB_soft ((64:ℝ)^8) c (fun _ : Fin 64 => (1:ℝ)/64) <
      Real.logb ((64:ℝ)^8) 127 := by
  constructor
  · norm_num
  let z := ((64:ℝ)^8) ^ ((1:ℝ)/64)
  have hz : z ^ 64 = (64:ℝ)^8 := calc
    z ^ 64 = z ^ ((64:ℕ):ℝ) := (Real.rpow_natCast _ _).symm
    _ = ((64:ℝ)^8) ^ (((1:ℝ)/64) * (64:ℝ)) := (Real.rpow_mul (by norm_num) _ _).symm
    _ = _ := by norm_num
  have hlt : z < 127 / 64 := by
    by_contra! hn
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 127/64) hn 64
    rw [hz] at h
    norm_num at h
  have hb : 1 < (64:ℝ)^8 := by norm_num
  rw [astraB_soft_eq hb hc]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  apply Real.logb_lt_logb hb
  · positivity
  · change 64 * z < 127
    linarith

/-- A cyclic coordinate sweep stays exactly at a point with zero slope on every axis. -/
theorem astra43_ordered_sweep_stationary {N M : ℕ} (S : ClauseSystem N M) (b : ℝ)
    (x : Fin N → ℝ) (stationary : ∀ i, bsetSoftSlope S b x i = 0) :
    ∀ k, softSweep S b x k = x := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hk : k < N <;> simp [softSweep, hk, ih, stationary, Function.update_eq_self]

end

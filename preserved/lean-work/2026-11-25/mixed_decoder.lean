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
      simp only [astra43Decode, if_pos (show astra43Expectation ps (fun s => f (false :: s)) ≤ _ from h),
        List.length_cons, astra43Expectation]
      exact ⟨by rw [len], le_trans val bound⟩
    · obtain ⟨len, val⟩ := ih (fun s => f (true :: s)) tailBox
      have bound : hi ≤ (1-p)*lo + p*hi := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr (le_of_lt (lt_of_not_ge h)))]
      simp only [astra43Decode, if_neg (show ¬ astra43Expectation ps (fun s => f (false :: s)) ≤ _ from h),
        List.length_cons, astra43Expectation]
      exact ⟨by rw [len], le_trans val bound⟩

theorem astra43_decode_below_one (ps : List ℝ) (f : List Bool → ℕ)
    (box : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1) (hit : astra43Expectation ps f < 1) :
    (astra43Decode ps f).length = ps.length ∧ f (astra43Decode ps f) = 0 := by
  obtain ⟨hlen, hle⟩ := astra43_decode_arbitrary_counter ps f box
  exact ⟨hlen, layer43_thm2_energy_below_one_deterministic_conditional_expectation_zero_violations
    _ _ hit hle⟩

theorem astra43_binary_padding (C p : ℝ) : C*p + C*(1-p) = C := by ring

theorem astra43_unary_padding (C p q : ℝ) :
    C*p*q + C*p*(1-q) + C*(1-p)*q + C*(1-p)*(1-q) = C := by ring

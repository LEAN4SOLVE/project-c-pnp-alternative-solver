noncomputable section

theorem astra43_clause_mixed_absent_second {N M : ℕ} (S : ClauseSystem N M)
    (x : Fin N → ℝ) (m : Fin M) (i j : Fin N) (missing : ∀ k, S.v m k ≠ j) :
    clauseMixed S x m i j = 0 := by
  have drop (t u : ℝ) : S.clauseEnergy (Function.update (Function.update x i t) j u) m =
      S.clauseEnergy (Function.update x i t) m := by
    unfold ClauseSystem.clauseEnergy
    apply Finset.prod_congr rfl
    intro k _
    rw [Function.update_of_ne (missing k)]
  unfold clauseMixed
  rw [drop 1 1, drop 1 0, drop 0 1, drop 0 0]
  ring

/-- [GPT Astra] The actual weighted pair difference reduces to its unique joint clause. -/
theorem astra43_mixed_unique_clause {N M : ℕ} (S : ClauseSystem N M) (a : Fin M → ℝ)
    (x : Fin N → ℝ) (i j : Fin N) (m : Fin M) (hi : m ∈ S.occ i)
    (unique : ∀ n, n ∈ S.occ i → n ∈ S.occ j → n = m) :
    wMixed S a x i j = a m * clauseMixed S x m i j := by
  rw [wMixed_eq_sum_over_occ]
  apply Finset.sum_eq_single m
  · intro n hn hne
    have missing : ∀ k, S.v n k ≠ j := fun k hk => hne (unique n hn (S.mem_occ.mpr ⟨k, hk⟩))
    rw [astra43_clause_mixed_absent_second S x n i j missing, mul_zero]
  · intro hm
    exact False.elim (hm hi)

/-- [GPT Astra] In slot order 0,1 a unique pair has nonzero total mixed coefficient. -/
theorem astra43_unique_pair_01 {N M : ℕ} (S : ClauseSystem N M) (hD : S.Distinct)
    (a : Fin M → ℝ) (x : Fin N → ℝ) (m : Fin M)
    (unique : ∀ n, n ∈ S.occ (S.v m 0) → n ∈ S.occ (S.v m 1) → n = m)
    (ha : 0 < a m) (h0 : S.q m 0 ≠ 0) (h1 : S.q m 1 ≠ 0)
    (hd : 0 < literalDefect (S.q m 2) (x (S.v m 2))) :
    wMixed S a x (S.v m 0) (S.v m 1) ≠ 0 := by
  rw [astra43_mixed_unique_clause S a x _ _ m (S.mem_occ.mpr ⟨0, rfl⟩) unique,
    clauseMixed_closed_form_01 S hD x m]
  exact mul_ne_zero ha.ne' (mul_ne_zero (div_ne_zero (mul_ne_zero h0 h1) (by norm_num)) hd.ne')

end

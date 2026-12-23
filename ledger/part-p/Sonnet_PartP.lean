import Mathlib

namespace SonnetPartP

/-- Independent re-proof of the R74 telescoping theorem (`Branches.telescope`). -/
theorem telescope (T : ℕ → ℕ) (b C k e : ℕ) (hb : b < 2 ^ e) (hk : k ≤ e)
    (h2 : ∀ N, 1 ≤ N → T (2 * N) ≤ b * T N + C * N ^ k)
    (h2' : ∀ N, 1 ≤ N → T (2 * N + 1) ≤ b * T N + C * N ^ k) :
    ∀ N, 1 ≤ N → T N ≤ (T 1 + C) * N ^ e := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    by_cases h1 : N = 1
    · subst h1; simp
    · obtain ⟨M, hM⟩ : ∃ M, N = 2 * M ∨ N = 2 * M + 1 := ⟨N / 2, by omega⟩
      have hM1 : 1 ≤ M := by omega
      have hMlt : M < N := by omega
      have ihM : T M ≤ (T 1 + C) * M ^ e := ih M hMlt hM1
      have hpow : M ^ k ≤ M ^ e := Nat.pow_le_pow_right hM1 hk
      have hK : (T 1 + C) * (b + 1) ≤ (T 1 + C) * 2 ^ e :=
        Nat.mul_le_mul_left _ hb
      have hbound : b * T M + C * M ^ k ≤ (T 1 + C) * 2 ^ e * M ^ e := by
        calc b * T M + C * M ^ k
            ≤ b * ((T 1 + C) * M ^ e) + C * M ^ e :=
              add_le_add (Nat.mul_le_mul_left b ihM) (Nat.mul_le_mul_left C hpow)
          _ = (b * (T 1 + C) + C) * M ^ e := by ring
          _ ≤ ((T 1 + C) * 2 ^ e) * M ^ e := by
              apply Nat.mul_le_mul_right
              nlinarith [hK, Nat.zero_le (T 1)]
      rcases hM with hM | hM
      · subst hM
        calc T (2 * M) ≤ b * T M + C * M ^ k := h2 M hM1
          _ ≤ (T 1 + C) * 2 ^ e * M ^ e := hbound
          _ = (T 1 + C) * (2 * M) ^ e := by rw [mul_pow]; ring
      · subst hM
        calc T (2 * M + 1) ≤ b * T M + C * M ^ k := h2' M hM1
          _ ≤ (T 1 + C) * 2 ^ e * M ^ e := hbound
          _ = (T 1 + C) * (2 * M) ^ e := by rw [mul_pow]; ring
          _ ≤ (T 1 + C) * (2 * M + 1) ^ e :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) e)

/-- Converse: every polynomial bound satisfies the recurrence hypothesis (with b = 0). -/
theorem recurrence_of_poly (T : ℕ → ℕ) (K e : ℕ)
    (h : ∀ N, 1 ≤ N → T N ≤ K * N ^ e) :
    (∀ N, 1 ≤ N → T (2 * N) ≤ 0 * T N + (K * 3 ^ e) * N ^ e) ∧
    (∀ N, 1 ≤ N → T (2 * N + 1) ≤ 0 * T N + (K * 3 ^ e) * N ^ e) := by
  constructor
  · intro N hN
    calc T (2 * N) ≤ K * (2 * N) ^ e := h (2 * N) (by omega)
      _ ≤ K * (3 * N) ^ e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) e)
      _ = 0 * T N + (K * 3 ^ e) * N ^ e := by rw [mul_pow]; ring
  · intro N hN
    calc T (2 * N + 1) ≤ K * (2 * N + 1) ^ e := h (2 * N + 1) (by omega)
      _ ≤ K * (3 * N) ^ e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) e)
      _ = 0 * T N + (K * 3 ^ e) * N ^ e := by rw [mul_pow]; ring

/-- The recurrence hypothesis (some constants b, C, k, e with 2^e > b, k ≤ e) holds
    exactly when T is polynomially bounded: the R74 theorem is a restatement of
    polynomial growth, not a derivation of it. -/
theorem recurrence_iff_poly (T : ℕ → ℕ) :
    (∃ b C k e : ℕ, b < 2 ^ e ∧ k ≤ e ∧
      (∀ N, 1 ≤ N → T (2 * N) ≤ b * T N + C * N ^ k) ∧
      (∀ N, 1 ≤ N → T (2 * N + 1) ≤ b * T N + C * N ^ k)) ↔
    (∃ K e : ℕ, ∀ N, 1 ≤ N → T N ≤ K * N ^ e) := by
  constructor
  · rintro ⟨b, C, k, e, hb, hk, h2, h2'⟩
    exact ⟨T 1 + C, e, telescope T b C k e hb hk h2 h2'⟩
  · rintro ⟨K, e, h⟩
    obtain ⟨h2, h2'⟩ := recurrence_of_poly T K e h
    exact ⟨0, K * 3 ^ e, e, e, (by positivity), le_refl e, h2, h2'⟩

/-- Work bound: poly hardware and poly time give poly total work. -/
theorem work_poly (W P T N a b : ℕ) (hW : W ≤ P * T) (hP : P ≤ N ^ a) (hT : T ≤ N ^ b) :
    W ≤ N ^ (a + b) := by
  rw [pow_add]; exact hW.trans (Nat.mul_le_mul hP hT)

end SonnetPartP

#print axioms SonnetPartP.telescope
#print axioms SonnetPartP.recurrence_of_poly
#print axioms SonnetPartP.recurrence_iff_poly
#print axioms SonnetPartP.work_poly

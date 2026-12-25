import ProjectC

/-! Generic, kernel-checked bridges for the proposed M_IQ state machine.
These theorems separate a behavioral quotient from a particular encoding and
prove exact replay once a one-step representation law is supplied. -/

def BehavioralEquivalent {H E : Type*} (sat : H → E → Prop) (h₁ h₂ : H) : Prop :=
  ∀ ext : E, sat h₁ ext ↔ sat h₂ ext

theorem behavioral_equivalent_refl {H E : Type*} (sat : H → E → Prop) (h : H) :
    BehavioralEquivalent sat h h := by
  intro ext
  rfl

theorem behavioral_equivalent_symm {H E : Type*} (sat : H → E → Prop)
    {h₁ h₂ : H} (h : BehavioralEquivalent sat h₁ h₂) :
    BehavioralEquivalent sat h₂ h₁ := by
  intro ext
  exact (h ext).symm

theorem behavioral_equivalent_trans {H E : Type*} (sat : H → E → Prop)
    {h₁ h₂ h₃ : H} (h₁₂ : BehavioralEquivalent sat h₁ h₂)
    (h₂₃ : BehavioralEquivalent sat h₂ h₃) :
    BehavioralEquivalent sat h₁ h₃ := by
  intro ext
  exact (h₁₂ ext).trans (h₂₃ ext)

theorem iterate_commutes {S R : Type*} (absStep : S → S) (bitStep : R → R)
    (rep : S → R) (h_step : ∀ s, bitStep (rep s) = rep (absStep s)) :
    ∀ k s, (bitStep^[k]) (rep s) = rep ((absStep^[k]) s) := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih =>
      intro s
      rw [Function.iterate_succ_apply' bitStep k (rep s),
        Function.iterate_succ_apply' absStep k s, ih s, h_step]

theorem exact_replay_from_one_step {S R : Type*} (absStep : S → S) (bitStep : R → R)
    (rep : S → R) (h_step : ∀ s, bitStep (rep s) = rep (absStep s))
    (decode : R → S) (h_decode : ∀ s, decode (rep s) = s) :
    ∀ k s, decode ((bitStep^[k]) (rep s)) =
      (absStep^[k]) s := by
  intro k s
  rw [iterate_commutes absStep bitStep rep h_step k s]
  exact h_decode _

theorem bounded_varying_exponent_to_fixed_exponent
    (q : ℕ → ℕ) (C : ℕ) (h : ∀ n, q n ≤ C) :
    ∀ n, n ^ q n ≤ (n + 1) ^ C := by
  intro n
  calc
    n ^ q n ≤ (n + 1) ^ q n := Nat.pow_le_pow_left (by omega) _
    _ ≤ (n + 1) ^ C := Nat.pow_le_pow_right (by omega) (h n)

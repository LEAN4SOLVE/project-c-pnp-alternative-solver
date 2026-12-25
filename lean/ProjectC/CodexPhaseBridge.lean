import ProjectC

/-! Generic phase semantics for DECIDER_V1-style pipelines.  These are
machine-independent carriers: a concrete phase supplies its state, transition,
and invariant as hypotheses rather than being silently assumed. -/

def phaseRun {S : Type*} (step : S → Option S) : ℕ → S → S
  | 0, s => s
  | fuel + 1, s =>
      match step s with
      | none => s
      | some s' => phaseRun step fuel s'

theorem phaseRun_zero {S : Type*} (step : S → Option S) (s : S) :
    phaseRun step 0 s = s := by
  rfl

theorem phaseRun_stops_without_transition {S : Type*}
    (step : S → Option S) (fuel : ℕ) (s : S)
    (h_stop : step s = none) :
    phaseRun step (fuel + 1) s = s := by
  simp [phaseRun, h_stop]

theorem phaseRun_preserves_invariant {S : Type*}
    (step : S → Option S) (P : S → Prop)
    (h_step : ∀ s s', step s = some s' → P s → P s')
    (fuel : ℕ) (s : S) (h₀ : P s) :
    P (phaseRun step fuel s) := by
  induction fuel generalizing s with
  | zero => exact h₀
  | succ fuel ih =>
      simp only [phaseRun]
      split
      · exact h₀
      · rename_i s' hs'
        exact ih s' (h_step s s' hs' h₀)

theorem phase_composition_preserves_invariant
    {A B C : Type*} (P : A → Prop) (Q : B → Prop) (R : C → Prop)
    (f : A → B) (g : B → C)
    (hf : ∀ a, P a → Q (f a))
    (hg : ∀ b, Q b → R (g b)) :
    ∀ a, P a → R (g (f a)) := by
  intro a h
  exact hg (f a) (hf a h)

theorem bounded_phase_cost_composition
    (cost₁ cost₂ : ℕ → ℕ) (bound₁ bound₂ : ℕ)
    (h₁ : ∀ n, cost₁ n ≤ bound₁)
    (h₂ : ∀ n, cost₂ n ≤ bound₂) :
    ∀ n, cost₁ n + cost₂ n ≤ bound₁ + bound₂ := by
  intro n
  exact Nat.add_le_add (h₁ n) (h₂ n)

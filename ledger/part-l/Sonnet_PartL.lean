import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Sonnet Part L: all-t facts about GPT's K4 switch gadget, and the star identity.

`SonnetPartL.dist_ge` : every model of the gadget with t guards has at least t+1 true bits.
`SonnetPartL.model_exact` : a model with exactly t+1 true bits exists.
`SonnetPartL.one_violated` : the all-false assignment violates exactly ONE clause (and no guard clause).
Hence "number of violated clauses" does not control "distance to a model".
`SonnetPartL.star_ge`, `star_eq` : the weighted-star identity behind the refutation of B-192.
-/
namespace SonnetPartL

/-- The 17 core clauses of the gadget, in the order a b c d e f h z (a..f edge bits of K4). -/
def coreClauses (a b c d e f h z : Bool) : List Bool :=
  [ (a || !b || !c), (!a || b || !c), (!a || !b || c),
    (!a || d || e), (a || !d || e), (a || d || !e), (!a || !d || !e),
    (!b || d || f), (b || !d || f), (b || d || !f), (!b || !d || !f),
    (!c || e || f), (c || !e || f), (c || e || !f), (!c || !e || !f),
    (z || a || h), (!h || b || c) ]

/-- The switch is forced: every assignment satisfying the 17 core clauses has z = true. -/
theorem core_forces_z (a b c d e f h z : Bool)
    (hc : ∀ x ∈ coreClauses a b c d e f h z, x = true) : z = true := by
  revert hc
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases h <;> cases z <;>
    simp [coreClauses]

/-- Guard clauses (¬z ∨ w ∨ d) and (¬z ∨ w ∨ ¬d) for each guard. -/
def GuardsOk {t : ℕ} (z d : Bool) (w : Fin t → Bool) : Prop :=
  ∀ i, (!z || w i || d) = true ∧ (!z || w i || !d) = true

theorem guards_forced {t : ℕ} (d : Bool) (w : Fin t → Bool) (h : GuardsOk true d w) :
    ∀ i, w i = true := by
  intro i
  have := h i
  cases d <;> simp_all

/-- A model of the gadget with t guards. -/
structure Model (t : ℕ) where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  e : Bool
  f : Bool
  h : Bool
  z : Bool
  w : Fin t → Bool
  core : ∀ x ∈ coreClauses a b c d e f h z, x = true
  guards : GuardsOk z d w

/-- Number of true bits (Hamming distance from the all-false centre). -/
def Model.weight {t : ℕ} (m : Model t) : ℕ :=
  [m.a, m.b, m.c, m.d, m.e, m.f, m.h, m.z].count true +
    (Finset.univ.filter (fun i : Fin t => m.w i = true)).card

theorem Model.z_true {t : ℕ} (m : Model t) : m.z = true :=
  core_forces_z _ _ _ _ _ _ _ _ m.core

theorem Model.w_true {t : ℕ} (m : Model t) (i : Fin t) : m.w i = true := by
  have := m.z_true
  have g := m.guards
  rw [this] at g
  exact guards_forced m.d m.w g i

/-- Every model is at distance at least t+1 from the all-false centre, for every t. -/
theorem dist_ge {t : ℕ} (m : Model t) : t + 1 ≤ m.weight := by
  unfold Model.weight
  have hz := m.z_true
  have hcount : 1 ≤ [m.a, m.b, m.c, m.d, m.e, m.f, m.h, m.z].count true := by
    rw [List.one_le_count_iff]
    simp [hz]
  have hfilter : (Finset.univ.filter (fun i : Fin t => m.w i = true)) = Finset.univ := by
    ext i; simp [m.w_true i]
  rw [hfilter, Finset.card_univ, Fintype.card_fin]
  omega

/-- A model with exactly t+1 true bits exists, for every t. -/
theorem model_exact (t : ℕ) : ∃ m : Model t, m.weight = t + 1 := by
  refine ⟨⟨false, false, false, false, false, false, false, true, fun _ => true,
    by decide, ?_⟩, ?_⟩
  · intro i; simp
  · simp [Model.weight]
    omega

/-- The all-false assignment violates exactly one core clause. -/
theorem one_violated_core :
    (coreClauses false false false false false false false false).count false = 1 := by decide

/-- ... and no guard clause (the guards are all inactive because z = false). -/
theorem guards_inactive {t : ℕ} (d : Bool) (w : Fin t → Bool) : GuardsOk false d w := by
  intro i; simp

/-- Summary: one violated clause at the all-false centre, yet every model is ≥ t+1 away. -/
theorem one_violated (t : ℕ) :
    (coreClauses false false false false false false false false).count false = 1 ∧
    GuardsOk (t := t) false false (fun _ => false) ∧
    (∀ m : Model t, t + 1 ≤ m.weight) ∧ (∃ m : Model t, m.weight = t + 1) :=
  ⟨one_violated_core, guards_inactive _ _, fun m => dist_ge m, model_exact t⟩

#print axioms one_violated

/-! ## The weighted star identity (B-192 refutation of "one weighted sign jump").
k arms with costs `c i`, guard cost `d`, arm marginals `a i`, guard marginal `w`.
Cost = Σ c_i a_i + d w, subject to a_i ≤ w, Σ a_i ≥ 1. With u = (d + Σ c_i)/k. -/

theorem star_identity {ι : Type*} (s : Finset ι) (c a : ι → ℝ) (d w u : ℝ)
    (hu : (s.card : ℝ) * u = d + ∑ i ∈ s, c i) :
    ∑ i ∈ s, c i * a i + d * w =
      u * ∑ i ∈ s, a i + ∑ i ∈ s, (u - c i) * (w - a i) := by
  have h1 : ∑ i ∈ s, (u - c i) * (w - a i) =
      (s.card : ℝ) * u * w - u * ∑ i ∈ s, a i - w * ∑ i ∈ s, c i + ∑ i ∈ s, c i * a i := by
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring_nf
  rw [h1]
  have : d = (s.card : ℝ) * u - ∑ i ∈ s, c i := by linarith
  rw [this]; ring

theorem star_ge {ι : Type*} (s : Finset ι) (c a : ι → ℝ) (d w u : ℝ)
    (hu : (s.card : ℝ) * u = d + ∑ i ∈ s, c i)
    (hpos : 0 ≤ u) (hlt : ∀ i ∈ s, c i < u)
    (ha : ∀ i ∈ s, a i ≤ w) (hsum : 1 ≤ ∑ i ∈ s, a i) :
    u ≤ ∑ i ∈ s, c i * a i + d * w := by
  rw [star_identity s c a d w u hu]
  have h2 : 0 ≤ ∑ i ∈ s, (u - c i) * (w - a i) :=
    Finset.sum_nonneg fun i hi => mul_nonneg (by linarith [hlt i hi]) (by linarith [ha i hi])
  nlinarith

/-- Equality forces every arm marginal to equal the guard marginal: majority rounding stays put. -/
theorem star_eq {ι : Type*} (s : Finset ι) (c a : ι → ℝ) (d w u : ℝ)
    (hu : (s.card : ℝ) * u = d + ∑ i ∈ s, c i)
    (hpos : 0 ≤ u) (hlt : ∀ i ∈ s, c i < u)
    (ha : ∀ i ∈ s, a i ≤ w) (hsum : 1 ≤ ∑ i ∈ s, a i)
    (heq : ∑ i ∈ s, c i * a i + d * w = u) : ∀ i ∈ s, a i = w := by
  have hid := star_identity s c a d w u hu
  have h2 : ∀ i ∈ s, 0 ≤ (u - c i) * (w - a i) := fun i hi =>
    mul_nonneg (by linarith [hlt i hi]) (by linarith [ha i hi])
  have hz : ∑ i ∈ s, (u - c i) * (w - a i) = 0 := by
    have hnn : 0 ≤ ∑ i ∈ s, (u - c i) * (w - a i) := Finset.sum_nonneg h2
    nlinarith
  have := (Finset.sum_eq_zero_iff_of_nonneg h2).1 hz
  intro i hi
  have hz' := this i hi
  rcases mul_eq_zero.1 hz' with h | h
  · linarith [hlt i hi]
  · linarith

#print axioms star_eq

end SonnetPartL

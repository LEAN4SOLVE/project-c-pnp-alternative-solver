import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Sonnet Part K: Lean proofs of the real content of ASI Group F / Layer 52 claims (all n, all M)
K-1/K-2 corner mass with the CORRECT constant; refutation of groupF_thm1 as stated
K-3 optimal-face stripping for ANY linear program; K-4 zero M-accumulation
K-5 chain conflict bound with extension coordinates on all prefix sets (B-191)
K-6 triple parity vs OR dichotomy; K-7 elimination support bound; K-8 repairs (lambda keyword, thm6)
-/
set_option linter.unusedVariables false
open Finset

namespace SonnetPartK

theorem corner_mass_lower_bound (a b c e ε : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (he : -(4 * ε) ≤ e) :
    (1 - 4 * ε) / 8 ≤ ((1 + a) * (1 + b) * (1 + c) + e) / 8 := by
  have h12 : 1 ≤ (1 + a) * (1 + b) := by nlinarith
  have h123 : 1 ≤ (1 + a) * (1 + b) * (1 + c) := by nlinarith
  linarith

theorem corner_mass_seven_sixtyfourths (a b c e : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (he : -(1 / 8 : ℝ) ≤ e) : (7 / 64 : ℝ) ≤ ((1 + a) * (1 + b) * (1 + c) + e) / 8 := by
  have := corner_mass_lower_bound a b c e (1 / 32) ha hb hc (by linarith)
  linarith

theorem asi_thm1_is_false :
    ¬ (∀ a b c e : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → -(9 / 64 : ℝ) ≤ e →
        (7 / 64 : ℝ) ≤ ((1 + a) * (1 + b) * (1 + c) + e) / 8) := by
  intro h
  have := h 0 0 0 (-(9 / 64)) le_rfl le_rfl le_rfl le_rfl
  norm_num at this

theorem asi_arith_is_false : ¬ ((7 : ℝ) / 8 < 1 - 7 * (1 / 32)) := by norm_num

section Strip
variable {ι κ : Type*}

theorem strip_feasible (L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) (b : κ → ℝ)
    (Y z : ι → ℝ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (hY0 : ∀ i, 0 ≤ Y i) (hY : L Y = b) (hz : L z = b)
    (hdom : ∀ i, α * z i ≤ Y i) :
    (∀ i, 0 ≤ ((1 - α)⁻¹ • (Y - α • z)) i) ∧ L ((1 - α)⁻¹ • (Y - α • z)) = b ∧
      Y = α • z + (1 - α) • ((1 - α)⁻¹ • (Y - α • z)) := by
  have h1 : (1 - α) ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 (by linarith)) (by linarith [hdom i])
  · rw [map_smul, map_sub, map_smul, hY, hz]
    ext j
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp
  · ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp
    ring

theorem strip_cooptimal (L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) (b : κ → ℝ) (c : (ι → ℝ) →ₗ[ℝ] ℝ)
    (Y z : ι → ℝ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (hY0 : ∀ i, 0 ≤ Y i) (hz0 : ∀ i, 0 ≤ z i) (hY : L Y = b) (hz : L z = b)
    (hdom : ∀ i, α * z i ≤ Y i)
    (hopt : ∀ W : ι → ℝ, (∀ i, 0 ≤ W i) → L W = b → c Y ≤ c W) :
    c z = c Y := by
  obtain ⟨h0, hL, hdec⟩ := strip_feasible L b Y z α hα0 hα1 hY0 hY hz hdom
  set Y' := (1 - α)⁻¹ • (Y - α • z) with hY'
  have hzY := hopt z hz0 hz
  have hrY := hopt Y' h0 hL
  have e1 : c Y = α * c z + (1 - α) * c Y' := by
    have := congrArg c hdec
    simpa [map_add, map_smul] using this
  have n1 : 0 ≤ α * (c z - c Y) := mul_nonneg hα0.le (by linarith)
  have n2 : 0 ≤ (1 - α) * (c Y' - c Y) := mul_nonneg (by linarith) (by linarith)
  have z0 : α * (c z - c Y) = 0 := by nlinarith
  have : c z - c Y = 0 := (mul_eq_zero.mp z0).resolve_left (ne_of_gt hα0)
  linarith

end Strip

theorem no_accumulation {M : ℕ} (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (Es Er : Fin M → ℝ) (hs : ∀ m, 0 ≤ Es m) (hr : ∀ m, 0 ≤ Er m)
    (h0 : ∑ m, (α * Es m + (1 - α) * Er m) = 0) : ∀ m, Es m = 0 := by
  have hnn : ∀ m ∈ (Finset.univ : Finset (Fin M)), 0 ≤ α * Es m + (1 - α) * Er m := fun m _ =>
    add_nonneg (mul_nonneg hα0.le (hs m)) (mul_nonneg (by linarith) (hr m))
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0
  intro m
  have h := hz m (Finset.mem_univ m)
  have a1 : 0 ≤ α * Es m := mul_nonneg hα0.le (hs m)
  have a2 : 0 ≤ (1 - α) * Er m := mul_nonneg (by linarith) (hr m)
  exact (mul_eq_zero.mp (by linarith : α * Es m = 0)).resolve_left (ne_of_gt hα0)

section Chain
variable {α : Type*} [DecidableEq α]

theorem chain_defect (g : Finset α → ℝ) (Yv : Finset α → ℝ)
    (hY0 : Yv ∅ = 1)
    (hcut : ∀ P Q : Finset α, ∀ e1 e2 : ℝ, (e1 = 1 ∨ e1 = -1) → (e2 = 1 ∨ e2 = -1) →
      e1 * Yv P + e2 * Yv Q - e1 * e2 * Yv (symmDiff P Q) ≤ 1)
    (hg : ∀ B, g B = 1 ∨ g B = -1) :
    ∀ L : List (Finset α),
      1 - (L.map g).prod * Yv (L.foldr symmDiff ∅) ≤ (L.map fun B => 1 - g B * Yv B).sum := by
  intro L
  induction L with
  | nil => simp [hY0]
  | cons B L ih =>
    have hsign : ((L.map g).prod = 1 ∨ (L.map g).prod = -1) := by
      clear ih
      induction L with
      | nil => left; simp
      | cons C M ihM =>
        simp only [List.map_cons, List.prod_cons]
        rcases hg C with h | h <;> rcases ihM with h' | h' <;> rw [h, h'] <;> simp
    have cut := hcut B (L.foldr symmDiff ∅) (g B) (L.map g).prod (hg B) hsign
    simp only [List.map_cons, List.prod_cons, List.foldr_cons, List.sum_cons]
    nlinarith [cut, ih]

theorem chain_conflict (g : Finset α → ℝ) (Yv : Finset α → ℝ)
    (hY0 : Yv ∅ = 1)
    (hcut : ∀ P Q : Finset α, ∀ e1 e2 : ℝ, (e1 = 1 ∨ e1 = -1) → (e2 = 1 ∨ e2 = -1) →
      e1 * Yv P + e2 * Yv Q - e1 * e2 * Yv (symmDiff P Q) ≤ 1)
    (hg : ∀ B, g B = 1 ∨ g B = -1) (L : List (Finset α))
    (hempty : L.foldr symmDiff ∅ = ∅) (hneg : (L.map g).prod = -1) :
    2 ≤ (L.map fun B => 1 - g B * Yv B).sum := by
  have := chain_defect g Yv hY0 hcut hg L
  rw [hempty, hneg, hY0] at this
  linarith

end Chain

theorem triple_parity_or_dichotomy (u₁ u₂ u₃ : ℝ)
    (h1 : u₁ = 1 ∨ u₁ = -1) (h2 : u₂ = 1 ∨ u₂ = -1) (h3 : u₃ = 1 ∨ u₃ = -1)
    (hor : ¬(u₁ = -1 ∧ u₂ = -1 ∧ u₃ = -1)) :
    (u₁ * u₂ * u₃ = -1 → (1 - u₁) * (1 - u₂) = 0 ∧ (1 - u₂) * (1 - u₃) = 0 ∧
        (1 - u₁) * (1 - u₃) = 0 ∧ u₁ + u₂ + u₃ = 1) ∧
    (u₁ * u₂ * u₃ = 1 → (1 - u₁) * (1 - u₂) * (1 - u₃) = 0) := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
    refine ⟨fun h => ?_, fun h => ?_⟩ <;>
    first
    | (exfalso; exact hor ⟨rfl, rfl, rfl⟩)
    | (exfalso; norm_num at h; done)
    | norm_num

theorem elimination_support_in_bag {α : Type*} [DecidableEq α] (A B T : Finset α) (v : α)
    (hA : A ⊆ T) (hB : B ⊆ T) (hvA : v ∈ A) (hvB : v ∈ B) :
    symmDiff A B ⊆ T.erase v := by
  intro x hx
  rw [Finset.mem_symmDiff] at hx
  have hxT : x ∈ T := by
    rcases hx with ⟨h, _⟩ | ⟨h, _⟩
    · exact hA h
    · exact hB h
  have hxv : x ≠ v := by
    rintro rfl
    rcases hx with ⟨_, h⟩ | ⟨_, h⟩
    · exact h hvB
    · exact h hvA
  exact Finset.mem_erase.2 ⟨hxv, hxT⟩

theorem dual_slack_bound (lam slack total : ℝ) (hlam : 1 ≤ lam) (hs : 0 ≤ slack)
    (hp : lam * slack ≤ total) (hsmall : total < 1) : slack < 1 := by
  have h1 : 1 * slack ≤ lam * slack := mul_le_mul_of_nonneg_right hlam hs
  linarith

theorem violated_le (k v : ℕ) (E r : ℝ) (hr : 0 ≤ r)
    (h : (v : ℝ) * (1 / 8) + r ≤ E) (hE : E < ((k : ℝ) + 1) / 8) : v ≤ k := by
  have : (v : ℝ) < (k : ℝ) + 1 := by linarith
  have h2 : v < k + 1 := by exact_mod_cast this
  omega

end SonnetPartK

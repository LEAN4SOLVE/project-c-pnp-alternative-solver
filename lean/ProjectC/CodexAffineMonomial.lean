import ProjectC
import Mathlib.Algebra.MvPolynomial.Degrees
noncomputable section
open MvPolynomial
open scoped BigOperators

lemma affine_td_finset_prod_le {α γ : Type*} [DecidableEq α]
    (s : Finset α) (f : α → MvPolynomial γ ℚ) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx]
      exact le_trans (totalDegree_mul _ _) (Nat.add_le_add_left ih _)

lemma affine_td_power_le {γ : Type*} (p : MvPolynomial γ ℚ) (e : ℕ) :
    (p ^ e).totalDegree ≤ e * p.totalDegree := by
  induction e with
  | zero => simp
  | succ e ih =>
      rw [pow_succ]
      calc
        (p ^ e * p).totalDegree ≤ (p ^ e).totalDegree + p.totalDegree := totalDegree_mul _ _
        _ ≤ e * p.totalDegree + p.totalDegree := Nat.add_le_add_right ih _
        _ = (e + 1) * p.totalDegree := by ring

lemma affine_td_finsupp_prod_le {β γ : Type*} [DecidableEq β]
    (s : β →₀ ℕ) (g : β → MvPolynomial γ ℚ)
    (hg : ∀ v, (g v).totalDegree ≤ 1) :
    (s.prod fun v e => g v ^ e).totalDegree ≤ s.sum fun _ e => e := by
  rw [Finsupp.prod_of_support_subset s (Finset.Subset.rfl) (fun v e => g v ^ e)
    (fun _ _ => by simp)]
  calc
    (∏ x ∈ s.support, g x ^ s x).totalDegree ≤
        ∑ x ∈ s.support, (g x ^ s x).totalDegree := by
          apply affine_td_finset_prod_le
    _ ≤ ∑ x ∈ s.support, s x := by
      apply Finset.sum_le_sum
      intro x hx
      exact le_trans (affine_td_power_le _ _) (by
        calc
          s x * (g x).totalDegree ≤ s x * 1 := Nat.mul_le_mul_left _ (hg x)
          _ = s x := by simp)

theorem affine_eval_monomial_degree_nonincreasing
    {α β : Type*} (g : β → MvPolynomial α ℚ)
    (hg : ∀ v, (g v).totalDegree ≤ 1)
    (s : β →₀ ℕ) (a : ℚ) :
    (MvPolynomial.eval₂ (algebraMap ℚ (MvPolynomial α ℚ)) g (MvPolynomial.monomial s a)).totalDegree ≤
      s.sum fun _ e => e := by
  classical
  rw [MvPolynomial.eval₂_monomial]
  calc
    ((algebraMap ℚ (MvPolynomial α ℚ)) a * s.prod (fun n e => g n ^ e)).totalDegree ≤
        (s.prod (fun n e => g n ^ e)).totalDegree := by
          simpa using (totalDegree_mul ((algebraMap ℚ (MvPolynomial α ℚ)) a)
            (s.prod (fun n e => g n ^ e)))
    _ ≤ s.sum fun _ e => e := affine_td_finsupp_prod_le s g hg




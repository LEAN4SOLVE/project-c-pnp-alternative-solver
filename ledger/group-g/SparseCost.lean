import Mathlib.Tactic
namespace GroupG.SparseCost

/-- Scalar part of the random-support union bound. Q counts unsigned
supports. U,V bound hitting a pair in a fixed triple or four-set.
The report gives the event decomposition supplying the first premise. -/
theorem fail_bound (n m ρ Q U V p : ℝ) (hn : 0<n) (hm : 0≤m) (hρ : 0≤ρ)
    (hd : m≤ρ*n) (hQ : n^3/24≤Q) (hu : 0≤U) (hv : 0≤V)
    (hU : U ≤ 72/n^2) (hV : V ≤ 144/n^2)
    (hp : p≤m^2/Q + m^3*U*V + m^4*U^2*(16/n)) :
    p≤(24*ρ^2 + 10368*ρ^3 + 82944*ρ^4)/n := by
  have q : 0<n^3/24 := by positivity
  calc
    p ≤ _ := hp
    _ ≤ (ρ*n)^2/(n^3/24)+(ρ*n)^3*(72/n^2)*(144/n^2)+(ρ*n)^4*(72/n^2)^2*(16/n) := by gcongr
    _ = _ := by field_simp; ring

theorem support_counts (n : ℝ) (h : 4≤n) :
    n^3/24 ≤ n*(n-1)*(n-2)/6 := by
  have h1 : n/2 ≤ n-1 := by linarith
  have h2 : n/2 ≤ n-2 := by linarith
  have hh : n*(n/2)*(n/2) ≤ n*(n-1)*(n-2) := by
    have hn : 0 ≤ n := by linarith
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hn) h2 (by linarith) (mul_nonneg hn (by linarith))
  linarith

end GroupG.SparseCost

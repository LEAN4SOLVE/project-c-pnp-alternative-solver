import Mathlib.Tactic
namespace D13
def sign (b : Bool) : ℝ := if b then 1 else -1
theorem sign_abs (b : Bool) : |sign b|=1 := by cases b <;> norm_num [sign]
theorem align (x : ℝ) : 0≤sign (decide (0≤x))*x := by by_cases h : 0≤x <;> simp [sign,h]; linarith

theorem local_budget (a b c A B C D p : ℝ)
    (decomp : 8*p=(1+a)*(1+b)*(1+c)+A+B+C+D) :
    (1+a)*(1+b)*(1+c) ≤ 8*p + |A|+|B|+|C|+|D| := by
  linarith [neg_abs_le A,neg_abs_le B,neg_abs_le C,neg_abs_le D]
theorem critical_zero_means (x y z A B C D : ℝ)
    (hx : 0≤x) (hy : 0≤y) (hz : 0≤z)
    (zMass : (1+x)*(1+y)*(1+z)+A+B+C+D=0)
    (hA : |A|≤1/4) (hB : |B|≤1/4) (hC : |C|≤1/4) (hD : |D|≤1/4) :
    x=0 ∧ y=0 ∧ z=0 ∧ A= -(1/4) ∧ B= -(1/4) ∧ C= -(1/4) ∧ D= -(1/4) := by
  have budget := local_budget x y z A B C D 0 (by linarith)
  have hprod : (1+x)*(1+y)*(1+z)≤1 := by linarith
  have nonneg2 : 0≤x*y := mul_nonneg hx hy
  have nonneg3 : 0≤x*y*z := mul_nonneg nonneg2 hz
  have sum : x+y+z≤0 := by nlinarith [mul_nonneg hx hz,mul_nonneg hy hz]
  have ex : x=0 := by linarith
  have ey : y=0 := by linarith
  have ez : z=0 := by linarith
  subst x; subst y; subst z
  obtain ⟨la,_⟩ := abs_le.mp hA
  obtain ⟨lb,_⟩ := abs_le.mp hB
  obtain ⟨lc,_⟩ := abs_le.mp hC
  obtain ⟨ld,_⟩ := abs_le.mp hD
  norm_num at zMass
  exact ⟨rfl,rfl,rfl,by linarith,by linarith,by linarith,by linarith⟩

theorem rounded_clause_floor (a b c : Bool) (x y z p q r u e : ℝ)
    (hx : a=decide (0≤x)) (hy : b=decide (0≤y)) (hz : c=decide (0≤z))
    (hp : |p-x*y|≤e) (hq : |q-x*z|≤e) (hr : |r-y*z|≤e) (hu : |u-x*y*z|≤e)
    (zero : 1+sign a*x+sign b*y+sign c*z+sign a*sign b*p+
      sign a*sign c*q+sign b*sign c*r+sign a*sign b*sign c*u=0) : 1/4≤e := by
  have err (w d : ℝ) (hw : |w|=1) (hd : |d|≤e) : -e≤w*d := by
    have : |w*d|≤e := by simpa [abs_mul,hw] using hd
    exact (abs_le.mp this).1
  have W (a b : Bool) : |sign a*sign b|=1 := by simp [abs_mul,sign_abs]
  have W3 : |sign a*sign b*sign c|=1 := by simp [abs_mul,sign_abs]
  have fx : 1≤1+sign a*x := by rw [hx]; linarith [align x]
  have fy : 1≤1+sign b*y := by rw [hy]; linarith [align y]
  have fz : 1≤1+sign c*z := by rw [hz]; linarith [align z]
  have hprod := mul_le_mul (mul_le_mul fx fy (by norm_num) (by linarith)) fz (by norm_num)
    (by positivity : 0≤(1+sign a*x)*(1+sign b*y))
  linarith only [zero,hprod,err _ _ (W a b) hp,err _ _ (W a c) hq,err _ _ (W b c) hr,err _ _ W3 hu]

/-- Sum and marginal of the signed Walsh atom, in eighths. -/
noncomputable def num (x y z p q r t a b c : ℝ) :=
  1+a*x+b*y+c*z+a*b*p+a*c*q+b*c*r+a*b*c*t
theorem marginal (x y z p q r t a b : ℝ) :
    num x y z p q r t a b 1+num x y z p q r t a b (-1)=2*(1+a*x+b*y+a*b*p) := by unfold num; ring
theorem mass (x y z p q r t : ℝ) :
    ([(-1:ℝ),1].flatMap fun a => [(-1:ℝ),1].flatMap fun b =>
      [(-1:ℝ),1].map fun c => num x y z p q r t a b c).sum=8 := by simp [num]; ring
end D13

import D13Bounds
import D13Incidence
namespace D13
noncomputable section
open Classical
/-- Feasibility of every triple, including scopes absent from the objective. -/
def tablesOK {N : Type*} (u : N → ℝ) (Y : Finset N → ℝ) : Prop :=
  ∀ i j k, i≠j → i≠k → j≠k → ∀ a b c : Bool,
    0≤num (u i) (u j) (u k) (Y {i,j}) (Y {i,k}) (Y {j,k}) (Y {i,j,k}) (sign a) (sign b) (sign c)

def fits {V I} (v : I → Fin 3 → V) (b : I → Fin 3 → Bool) (e : ℝ) :=
  ∃ (u : Node V I → ℝ) (Y : Finset (Node V I) → ℝ), tablesOK u Y ∧
    ∀ i : Good I, let x := u (varOut v i 0); let y := u (varOut v i 1); let z := u (varOut v i 2);
      let a := sign (badOut b i 0); let d := sign (badOut b i 1); let c := sign (badOut b i 2);
      let p := Y (coordinate v (i,0)); let q := Y (coordinate v (i,1)); let r := Y (coordinate v (i,2)); let t := Y (coordinate v (i,3));
      num x y z p q r t a d c=0 ∧ |p-x*y|≤e ∧ |q-x*z|≤e ∧ |r-y*z|≤e ∧ |t-x*y*z|≤e

theorem small_decodes_input {V I} (v : I → Fin 3 → V) (b : I → Fin 3 → Bool) (e : ℝ)
    (h : fits v b e) (he : e<1/4) : sat v b := by
  obtain ⟨u,Y,_,rows⟩ := h
  apply (raw_expansion v b).mp
  by_contra hn
  unfold sat at hn
  push Not at hn
  obtain ⟨i,hi⟩ := hn (fun j => decide (0≤u j))
  obtain ⟨z,hp,hq,hr,ht⟩ := rows i
  exact (not_le_of_gt he) (rounded_clause_floor _ _ _ _ _ _ _ _ _ _ e (hi 0).symm (hi 1).symm (hi 2).symm hp hq hr ht z)

def block (a b c : Bool) : Fin 4 → ℝ :=
  ![-(sign a*sign b)/4,-(sign a*sign c)/4,-(sign b*sign c)/4,-(sign a*sign b*sign c)/4]
theorem block_bounds (a b c : Bool) (k : Fin 4) : |block a b c k|≤1/4 := by
  fin_cases k <;> simp [block,abs_div,abs_mul,sign_abs]
theorem block_zero (a b c : Bool) :
    let W := block a b c
    num 0 0 0 (W 0) (W 1) (W 2) (W 3) (sign a) (sign b) (sign c)=0 := by
  cases a <;> cases b <;> cases c <;> norm_num [block,sign,num]
theorem every_input_at_quarter {V I} (v : I → Fin 3 → V) (b : I → Fin 3 → Bool) :
    fits v b (1/4) := by
  let K := coordinate v
  let w : Good I × Fin 4 → ℝ := fun p => block (badOut b p.1 0) (badOut b p.1 1) (badOut b p.1 2) p.2
  let Y : Finset (Node V I) → ℝ := fun S => if h : ∃ j, K j=S then w (Classical.choose h) else 0
  have bound (S) : |Y S|≤1/4 := by
    unfold Y; split
    · apply block_bounds
    · norm_num
  have key (i) : Y (K i)=w i := by
    unfold Y; split
    next h => exact congrArg w ((coordinate_unique v) (Classical.choose_spec h))
    next h => exact False.elim (h ⟨i,rfl⟩)
  refine ⟨fun _ => 0,Y,?_,fun i => ?_⟩
  · intro i j k _ _ _ a b c
    have signed (w p : ℝ) (hw : |w|=1) (hp : |p|≤1/4) : -(1/4)≤w*p := by
      have : |w*p|≤1/4 := by simpa [abs_mul,hw] using hp
      exact (abs_le.mp this).1
    unfold num
    linarith only [signed _ _ (by simp [abs_mul,sign_abs] : |sign a*sign b|=1) (bound {i,j}),
      signed _ _ (by simp [abs_mul,sign_abs] : |sign a*sign c|=1) (bound {i,k}),
      signed _ _ (by simp [abs_mul,sign_abs] : |sign b*sign c|=1) (bound {j,k}),
      signed _ _ (by simp [abs_mul,sign_abs] : |sign a*sign b*sign c|=1) (bound {i,j,k})]
  · dsimp only
    change num 0 0 0 (Y (K (i,0))) (Y (K (i,1))) (Y (K (i,2))) (Y (K (i,3))) _ _ _=0 ∧ _
    refine ⟨?_,?_⟩
    · simp only [key]; exact block_zero _ _ _
    · simp only [mul_zero,sub_zero]; exact ⟨bound _,bound _,bound _,bound _⟩

theorem integral_on_sat {V I} (v : I → Fin 3 → V) (b : I → Fin 3 → Bool) (hs : sat v b) :
    fits v b 0 := by
  obtain ⟨x,hx⟩ := (raw_expansion v b).mpr hs
  let muls (S : Finset (Node V I)) : ℝ := ∏ j∈S, sign (x j)
  refine ⟨fun j => sign (x j),muls,?_,fun r => ?_⟩
  · intro i j k hij hik hjk a b c
    have h (p q : Bool) : 0≤1+sign p*sign q := by cases p <;> cases q <;> norm_num [sign]
    have hn := mul_nonneg (mul_nonneg (h a (x i)) (h b (x j))) (h c (x k))
    simp [num,muls,hij,hik,hjk]
    linarith only [hn]
  · let a := varOut v r
    have inj : Function.Injective a := by
      intro i j eq; by_contra ne; exact (recover v r.val r.prop i j ne).2 eq
    have prodEq (k : Fin 4) : muls (coordinate v (r,k))=∏ j∈slots k, sign (x (a j)) := by
      unfold muls coordinate; apply Finset.prod_image; intro i _ j _ eq; exact inj eq
    have ne := hx r
    have nr : ¬(x (a 0)=badOut b r 0 ∧ x (a 1)=badOut b r 1 ∧ x (a 2)=badOut b r 2) := by
      rintro ⟨h0,h1,h2⟩; exact (three _ _).mp ne h0 h1 h2
    have h (A B C U V W : Bool) :
        (1+sign A*sign U)*(1+sign B*sign V)*(1+sign C*sign W)=
          (if U=A ∧ V=B ∧ W=C then (8:ℝ) else 0) := by
      cases A <;> cases B <;> cases C <;> cases U <;> cases V <;> cases W <;> norm_num [sign]
    have hr := h (badOut b r 0) (badOut b r 1) (badOut b r 2) (x (a 0)) (x (a 1)) (x (a 2))
    simp only [nr,ite_false] at hr
    dsimp only
    simp only [prodEq]
    dsimp only [a] at hr
    norm_num [slots,num,a,mul_assoc]
    linarith only [hr]

theorem residual_gap {V I} (v : I → Fin 3 → V) (b : I → Fin 3 → Bool) :
    IsLeast {e : ℝ | 0≤e ∧ fits v b e} (if sat v b then 0 else 1/4) := by
  split
  next yes => exact ⟨⟨le_rfl,integral_on_sat v b yes⟩,fun _ he => he.1⟩
  next no =>
    refine ⟨⟨by norm_num,every_input_at_quarter v b⟩,?_⟩
    intro e he; by_contra! small; exact no (small_decodes_input v b e he.2 small)

theorem accuracy_decides {V I} (v : I → Fin 3 → V) (b : I → Fin 3 → Bool) (estimate : ℝ)
    (accuracy : |estimate-(if sat v b then 0 else 1/4)| < 1/8) : estimate < 1/8 ↔ sat v b := by
  by_cases h : sat v b <;> simp [h] at accuracy ⊢
  · exact (abs_lt.mp accuracy).2
  · linarith [(abs_lt.mp accuracy).1]
end
end D13

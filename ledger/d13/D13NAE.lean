import D13Bounds
namespace D13.NAE
abbrev Scope (V : Type*) := V × V × V
def mono {V} (b : V → Bool) (t : Scope V) := (b t.1 == b t.2.1) && (b t.1 == b t.2.2)
noncomputable def cost {V} (p : V → V → ℝ) (t : Scope V) := (1+p t.1 t.2.1+p t.1 t.2.2+p t.2.1 t.2.2)/4
noncomputable def energy {V} (rows : List (Scope V)) (p : V → V → ℝ) := (rows.map (cost p)).sum
theorem nae_identity (x y z p q r t : ℝ) :
    num x y z p q r t 1 1 1 + num x y z p q r t (-1) (-1) (-1) = 2*(1+p+q+r) := by unfold num; ring
private theorem lower {V} (u : V → ℝ) (p : V → V → ℝ) (e : ℝ) (t : Scope V)
    (hm : mono (fun i => decide (0 ≤ u i)) t=true)
    (err : ∀ i j, i≠j → |p i j-u i*u j|≤e)
    (hd : t.1≠t.2.1 ∧ t.1≠t.2.2 ∧ t.2.1≠t.2.2) : 1-3*e ≤ 4*cost p t := by
  simp [mono] at hm
  have h (i j : V) (hi : i≠j) (sg : (0≤u i) ↔ (0≤u j)) : -e≤p i j := by
    have prod : 0≤u i*u j := by
      by_cases ha : 0≤u i
      · exact mul_nonneg ha (sg.mp ha)
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (le_of_lt (lt_of_not_ge (fun hb => ha (sg.mpr hb))))
    linarith [(abs_le.mp (err i j hi)).1]
  unfold cost; linarith [h _ _ hd.1 hm.1,h _ _ hd.2.1 hm.2,h _ _ hd.2.2 (hm.1.symm.trans hm.2)]

theorem rounded_count_bound {V} (rows : List (Scope V)) (u : V → ℝ) (p : V → V → ℝ) (e : ℝ)
    (err : ∀ i j, i≠j → |p i j-u i*u j|≤e)
    (strict : ∀ t∈rows, t.1≠t.2.1 ∧ t.1≠t.2.2 ∧ t.2.1≠t.2.2)
    (nn : ∀ t∈rows, 0≤cost p t) :
    ((rows.filter (mono (fun i => decide (0≤u i)))).length : ℝ)*(1-3*e)≤4*energy rows p := by
  induction rows with
  | nil => simp [energy]
  | cons t rows ih =>
    have hh := ih (fun x hx => strict x (by simp [hx])) (fun x hx => nn x (by simp [hx]))
    cases hm : mono (fun i => decide (0≤u i)) t with
    | false =>
      simp only [List.filter_cons,hm,Bool.false_eq_true,ite_false]
      simp only [energy,List.map_cons,List.sum_cons] at hh ⊢
      linarith [nn t (by simp)]
    | true =>
      have hp := lower u p e t hm err (strict t (by simp))
      simp only [List.filter_cons,hm,ite_true,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      simp only [energy,List.map_cons,List.sum_cons] at hh ⊢
      linarith

def five : List (Scope (Fin 5)) :=
  [(0,1,2),(0,1,3),(0,1,4),(0,2,3),(0,2,4),(0,3,4),(1,2,3),(1,2,4),(1,3,4),(2,3,4)]
theorem five_unsat : ∀ b : Fin 5 → Bool, 0<(five.filter (mono b)).length := by decide +kernel
theorem five_strict : ∀ t∈five, t.1≠t.2.1 ∧ t.1≠t.2.2 ∧ t.2.1≠t.2.2 := by decide +kernel
theorem every_zero_point (u : Fin 5 → ℝ) (p : Fin 5 → Fin 5 → ℝ) (e : ℝ)
    (err : ∀ i j, i≠j → |p i j-u i*u j|≤e) (hn : ∀ t∈five, 0≤cost p t)
    (hz : energy five p=0) : 1/3≤e := by
  have h := rounded_count_bound five u p e err five_strict hn
  rw [hz,mul_zero] at h
  have pos : (0:ℝ)<(five.filter (mono (fun i => decide (0≤u i)))).length := by exact_mod_cast five_unsat _
  by_contra! hh; exact (not_lt_of_ge h) (mul_pos pos (by linarith))
def balancedMasks : List Nat := [3,5,6,9,10,12]
def spin (s i : Nat) : Int := if s.testBit i then 1 else -1
def moment (indices : List Nat) := (balancedMasks.map fun m => (indices.map (spin m)).prod).sum
theorem four_law :
    (∀ i∈List.range 4, moment [i]=0) ∧
    (∀ i∈List.range 4, ∀ j∈List.range 4, i≠j → moment [i,j]= -2) ∧
    (∀ i∈List.range 4, ∀ j∈List.range 4, ∀ k∈List.range 4,
       i≠j → i≠k → j≠k → moment [i,j,k]=0) ∧ moment []=6 := by decide +kernel
theorem sharp_upper : energy five (fun _ _ => -(1/3 : ℝ))=0 ∧ |-(1/3 : ℝ)-0*0|=1/3 := by norm_num [energy,five,cost]
noncomputable def pairSum (p : Fin 5 → Fin 5 → ℝ) :=
  p 0 1+p 0 2+p 0 3+p 0 4+p 1 2+p 1 3+p 1 4+p 2 3+p 2 4+p 3 4
theorem five_identity (p : Fin 5 → Fin 5 → ℝ) : 4*energy five p=10+3*pairSum p := by simp [energy,five,cost,pairSum]; ring
theorem five_cut_repairs (p : Fin 5 → Fin 5 → ℝ) (h : -2≤pairSum p) : 1≤energy five p := by linarith [five_identity p]
def corner (b : Fin 5 → Bool) (i j : Fin 5) : ℤ := if b i=b j then 1 else -1
def iSum (p : Fin 5 → Fin 5 → ℤ) := p 0 1+p 0 2+p 0 3+p 0 4+p 1 2+p 1 3+p 1 4+p 2 3+p 2 4+p 3 4
theorem cut_valid_sharp : (∀ b, -2 ≤ iSum (corner b)) ∧ (∃ b, iSum (corner b)= -2) := by decide +kernel
end D13.NAE

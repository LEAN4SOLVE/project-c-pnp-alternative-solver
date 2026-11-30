import Base

noncomputable section

/-! # §176  [Fable] EUREKA XLVI — THE SEPARATING INEQUALITY IS LINEAR, SO CONVEXITY SURVIVES

Timestamp 2026-11-30T07:10Z — Fable.

§175.3 recorded a dilemma: the clause-local relaxation has margin exactly zero (§175.2), and the
rank-one Segre tolerance that rejects the margin-zero witness is not convex (`cSegre_midpoint`), so
repairing the margin that way costs the convexity that made the search tractable.  **This section
dissolves the dilemma.**  There is a LINEAR valid inequality that cuts the witness off, so the
repair costs nothing at all.

The inequality.  Take any family of `r` degree-three slots `T 1 … T r` with targets
`t 1 … t r ∈ {±1}` such that every variable lies in an EVEN number of the slots, and such that the
targets multiply to `-1`.  Then

* on every Boolean vertex, the product of the slot moments is `1` (`s176_even_occurrence_product`),
  so the targets cannot all be met, so at least one of the `r` terms `t j · y (T j)` equals `-1`
  while none exceeds `1`, hence `∑ j, t j · y (T j) ≤ r - 2` (`s176_vertex_score_le`);
* the bound is a LINEAR functional, so it passes to the whole convex moment body by averaging
  (`s176_body_score_le`);
* the §175 witness attains `∑ j, t j · y (T j) = r` exactly (`s176_witness_score_eq`), which is
  more than `r - 2`.

So the witness is cut off by one linear inequality, and the admissible set stays a half-space
intersected with a convex body: still convex.  This is the Tseitin, or odd-cycle, inequality class,
written in the lift coordinates.  Both hypotheses are GF(2) data: "every variable in an even number
of slots" is the cycle condition and "targets multiply to `-1`" is the odd-charge condition, which
is exactly what §174's `solvable_iff` computes component by component.

What this does and does not do.  It removes the §175.2 obstruction and it keeps the convex
geometry, so the construction target of row 2046 is now: a family of valid inequalities, convex in
the lift coordinates, with a polynomial-time separation oracle, sufficient for EVERY unsatisfiable
formula.  The present family handles every XOR-structured obstruction and nothing in it is a cost
model or a conjecture.  All `n`, all `r`, no range bound.
-/

/-! ## §176.1  Spins and slot moments are polarities -/

/-- [Fable] Each spin is `±1`. -/
theorem s176_spinOf_polarity {n : ℕ} (a : Fin n → Bool) (i : Fin n) :
    spinOf a i = 1 ∨ spinOf a i = -1 := spinOf_isBoolVertex a i

/-- [Fable] Each spin squares to one. -/
theorem s176_spin_mul_self {n : ℕ} (a : Fin n → Bool) (i : Fin n) :
    spinOf a i * spinOf a i = 1 := by
  rcases s176_spinOf_polarity a i with h | h <;> rw [h] <;> norm_num

/-- [Fable] A product of spins over any index set is `±1`. -/
theorem s176_prod_spin_polarity {n : ℕ} (a : Fin n → Bool) (s : Finset (Fin n)) :
    (∏ i ∈ s, spinOf a i) = 1 ∨ (∏ i ∈ s, spinOf a i) = -1 := by
  classical
  refine Finset.induction_on s (by simp) ?_
  intro i s hi ih
  rw [Finset.prod_insert hi]
  rcases ih with h | h <;> rcases s176_spinOf_polarity a i with h2 | h2 <;>
    rw [h, h2] <;> norm_num

/-- [Fable] Every lifted vertex coordinate is `±1`. -/
theorem s176_cLiftAt_spin_polarity {n : ℕ} (a : Fin n → Bool) (s : cLiftIndex n) :
    cLiftAt (spinOf a) s = 1 ∨ cLiftAt (spinOf a) s = -1 :=
  s176_prod_spin_polarity a s.val

/-! ## §176.2  The cycle identity: an even occurrence pattern forces product one -/

/-- [Fable] **The cycle identity, all `n` and all `r`.**  If every variable lies in an even number
of the sets `T j`, then the product over `j` of the slot moments of ANY `±1` point is `1`.  This is
the multiplicative form of "the parity cycle sums to zero over GF(2)". -/
theorem s176_even_occurrence_product {n r : ℕ} (x : Fin n → ℝ)
    (hx : ∀ i, x i * x i = 1) (T : Fin r → Finset (Fin n))
    (heven : ∀ i, 2 ∣ (Finset.univ.filter fun j => i ∈ T j).card) :
    (∏ j, ∏ i ∈ T j, x i) = 1 := by
  classical
  have step : ∀ j : Fin r, (∏ i ∈ T j, x i) = ∏ i, (if i ∈ T j then x i else 1) :=
    fun j => (s141_prod_ite_mem (T j) x).symm
  rw [Finset.prod_congr rfl fun j (_ : j ∈ Finset.univ) => step j, Finset.prod_comm]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  obtain ⟨k, hk⟩ := heven i
  have hsq : x i ^ 2 = 1 := by rw [pow_two]; exact hx i
  rw [hk, pow_mul, hsq, one_pow]

/-- [Fable] The cycle identity for lifted Boolean vertices. -/
theorem s176_even_occurrence_vertex {n r : ℕ} (a : Fin n → Bool) (T : Fin r → cLiftIndex n)
    (heven : ∀ i, 2 ∣ (Finset.univ.filter fun j => i ∈ (T j).val).card) :
    (∏ j, cLiftAt (spinOf a) (T j)) = 1 :=
  s176_even_occurrence_product (spinOf a) (s176_spin_mul_self a) (fun j => (T j).val) heven

/-! ## §176.3  The parity functional and the inequality -/

/-- [Fable] The parity functional of a family of slots with targets: one fixed LINEAR functional on
the lift coordinates. -/
def s176_parityMap {n r : ℕ} (T : Fin r → cLiftIndex n) (t : Fin r → ℝ) :
    (cLiftIndex n → ℝ) →ₗ[ℝ] ℝ :=
  ∑ j, t j • LinearMap.proj (R := ℝ) (φ := fun _ : cLiftIndex n => ℝ) (T j)

theorem s176_parityMap_apply {n r : ℕ} (T : Fin r → cLiftIndex n) (t : Fin r → ℝ)
    (Y : cLiftIndex n → ℝ) : s176_parityMap T t Y = ∑ j, t j * Y (T j) := by
  unfold s176_parityMap
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]

/-- [Fable] If the slot moments of every vertex multiply to `1` while the targets multiply to `-1`,
then no assignment meets all the targets.  GF(2) inconsistency, multiplicatively. -/
theorem s176_hno_of_product_mismatch {n r : ℕ} (T : Fin r → cLiftIndex n) (t : Fin r → ℝ)
    (hone : ∀ a : Fin n → Bool, (∏ j, cLiftAt (spinOf a) (T j)) = 1)
    (hneg : (∏ j, t j) = -1) (a : Fin n → Bool) :
    ∃ j, cLiftAt (spinOf a) (T j) ≠ t j := by
  by_contra h
  simp only [not_exists, not_not] at h
  have heq : (∏ j, cLiftAt (spinOf a) (T j)) = ∏ j, t j :=
    Finset.prod_congr rfl fun j _ => h j
  rw [hone a, hneg] at heq
  norm_num at heq

/-- [Fable] **The inequality on a vertex.**  If some target is missed at `a`, then at least one of
the `r` terms is `-1` and none exceeds `1`, so the score is at most `r - 2`.  All `n`, all `r`. -/
theorem s176_vertex_score_le {n r : ℕ} (T : Fin r → cLiftIndex n) (t : Fin r → ℝ)
    (ht : ∀ j, t j = 1 ∨ t j = -1) (a : Fin n → Bool)
    (hmiss : ∃ j, cLiftAt (spinOf a) (T j) ≠ t j) :
    (∑ j, t j * cLiftAt (spinOf a) (T j)) ≤ (r:ℝ) - 2 := by
  classical
  obtain ⟨j0, hj0⟩ := hmiss
  have hterm : ∀ j, t j * cLiftAt (spinOf a) (T j) = 1 ∨
      t j * cLiftAt (spinOf a) (T j) = -1 := by
    intro j
    rcases ht j with h1 | h1 <;> rcases s176_cLiftAt_spin_polarity a (T j) with h2 | h2 <;>
      rw [h1, h2] <;> norm_num
  have hj0' : t j0 * cLiftAt (spinOf a) (T j0) = -1 := by
    rcases ht j0 with h1 | h1 <;> rcases s176_cLiftAt_spin_polarity a (T j0) with h2 | h2
    · exact absurd (h2.trans h1.symm) hj0
    · rw [h1, h2]; norm_num
    · rw [h1, h2]; norm_num
    · exact absurd (h2.trans h1.symm) hj0
  have hnn : ∀ j ∈ (Finset.univ : Finset (Fin r)),
      (0:ℝ) ≤ 1 - t j * cLiftAt (spinOf a) (T j) := by
    intro j _
    rcases hterm j with h | h <;> rw [h] <;> norm_num
  have h2 : (2:ℝ) ≤ ∑ j, (1 - t j * cLiftAt (spinOf a) (T j)) := by
    have hs := Finset.single_le_sum hnn (Finset.mem_univ j0)
    rw [hj0'] at hs
    linarith
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h2
  linarith

/-- [Fable] **The inequality on the whole convex body.**  The functional is linear, so the vertex
bound passes to every convex combination.  This is the step the Segre tolerance of B-174 cannot
take, because that constraint is not linear. -/
theorem s176_body_score_le {n r : ℕ} (T : Fin r → cLiftIndex n) (t : Fin r → ℝ)
    (ht : ∀ j, t j = 1 ∨ t j = -1)
    (hmiss : ∀ a : Fin n → Bool, ∃ j, cLiftAt (spinOf a) (T j) ≠ t j)
    {Y : cLiftIndex n → ℝ} (hY : s117_InMomentBody Y) :
    s176_parityMap T t Y ≤ (r:ℝ) - 2 := by
  classical
  obtain ⟨w, ⟨hw0, hw1⟩, hYw⟩ := hY
  rw [hYw, map_sum]
  calc ∑ a : Fin n → Bool, s176_parityMap T t (w a • cLiftAt (spinOf a))
      = ∑ a : Fin n → Bool, w a * s176_parityMap T t (cLiftAt (spinOf a)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_smul, smul_eq_mul]
    _ ≤ ∑ a : Fin n → Bool, w a * ((r:ℝ) - 2) := by
        refine Finset.sum_le_sum fun a _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (hw0 a)
        rw [s176_parityMap_apply]
        exact s176_vertex_score_le T t ht a (hmiss a)
    _ = (r:ℝ) - 2 := by rw [← Finset.sum_mul, hw1, one_mul]

/-- [Fable] The §175 witness attains the score `r` exactly: every term is `t j * t j = 1`. -/
theorem s176_witness_score_eq {n r : ℕ} (c : Finset (Fin n) → ℝ) (T : Fin r → cLiftIndex n)
    (t : Fin r → ℝ) (hT : ∀ j, (T j).val.card = 3)
    (hc : ∀ j, c (T j).val = t j) (ht : ∀ j, t j = 1 ∨ t j = -1) :
    s176_parityMap T t (s175_xorLift c) = (r:ℝ) := by
  rw [s176_parityMap_apply]
  have key : ∀ j : Fin r, t j * s175_xorLift c (T j) = 1 := by
    intro j
    have h1 : s175_xorLift c (T j) = c (T j).val := by simp [s175_xorLift, hT j]
    rw [h1, hc j]
    rcases ht j with h | h <;> rw [h] <;> norm_num
  rw [Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) => key j), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-! ## §176.4  The separation, and the dissolution of the §175.3 dilemma -/

/-- [Fable] **EUREKA XLVI.**  One LINEAR inequality separates the margin-zero witness of §175.2
from the moment body.  The hypotheses are purely GF(2) data: an even occurrence pattern and an odd
target product.  All `n`, all `r`, no range bound and no cost model. -/
theorem s176_linear_inequality_separates {n r : ℕ} (c : Finset (Fin n) → ℝ)
    (T : Fin r → cLiftIndex n) (t : Fin r → ℝ)
    (hT : ∀ j, (T j).val.card = 3) (hc : ∀ j, c (T j).val = t j)
    (ht : ∀ j, t j = 1 ∨ t j = -1)
    (heven : ∀ i, 2 ∣ (Finset.univ.filter fun j => i ∈ (T j).val).card)
    (hneg : (∏ j, t j) = -1) :
    (∀ Y, s117_InMomentBody Y → s176_parityMap T t Y ≤ (r:ℝ) - 2)
      ∧ s176_parityMap T t (s175_xorLift c) = (r:ℝ)
      ∧ ¬ s117_InMomentBody (s175_xorLift c) := by
  have hmiss : ∀ a : Fin n → Bool, ∃ j, cLiftAt (spinOf a) (T j) ≠ t j :=
    fun a => s176_hno_of_product_mismatch T t
      (fun b => s176_even_occurrence_vertex b T heven) hneg a
  refine ⟨fun Y hY => s176_body_score_le T t ht hmiss hY,
    s176_witness_score_eq c T t hT hc ht, fun hin => ?_⟩
  have h1 := s176_body_score_le T t ht hmiss hin
  rw [s176_witness_score_eq c T t hT hc ht] at h1
  linarith

/-- [Fable] A second, independent proof that the witness is outside the body, from §117's unit gap
rather than from the cut.  The two arguments agree, which is a consistency check on §175.2. -/
theorem s176_witness_not_in_body_of_unit_gap {n m : ℕ} (F : Formula3 n m) (hF : F.Distinct)
    (c : Finset (Fin n) → ℝ) (hunsat : ¬ F.satisfiable)
    (hz : cLiftEnergy F.toSystem (s175_xorLift c) = 0) :
    ¬ s117_InMomentBody (s175_xorLift c) := by
  intro hin
  have hge := s134_hull_hasMargin_one F hF hunsat (s175_xorLift c) hin
  rw [hz] at hge
  linarith

/-- [Fable] The cut is a HALF-SPACE: the functional is affine along every segment, so adding it to
the relaxation preserves convexity exactly.  Contrast `cSegre_midpoint`, where the pair tolerance
fails at a midpoint of two admissible points. -/
theorem s176_cut_is_convex {n r : ℕ} (T : Fin r → cLiftIndex n) (t : Fin r → ℝ)
    (Y Z : cLiftIndex n → ℝ) (lam : ℝ) :
    s176_parityMap T t (lam • Z + (1 - lam) • Y)
      = lam * s176_parityMap T t Z + (1 - lam) * s176_parityMap T t Y := by
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- [Fable] **CAPSTONE §176, the §175.3 dilemma dissolved.**  All four facts at once: the cut is a
half-space, hence convexity-preserving; it is valid on the whole moment body; the margin-zero
witness violates it; and therefore the witness is not in the body.  The repair of §175.2 costs no
convexity, so the alternative of §175.3 — accept a margin of zero, or lose convexity to the Segre
tolerance — was a false choice.

What the construction target of row 2046 now reads, with this removed from it: a family of valid
inequalities, LINEAR in the lift coordinates, with a polynomial-time separation oracle, sufficient
for every unsatisfiable formula.  This section supplies the family that covers every
XOR-structured obstruction, with its oracle being GF(2) elimination.  Per the framing convention
this is a construction target and not an equivalence to anything. -/
theorem s176_capstone_convexity_survives {n r : ℕ} (c : Finset (Fin n) → ℝ)
    (T : Fin r → cLiftIndex n) (t : Fin r → ℝ)
    (hT : ∀ j, (T j).val.card = 3) (hc : ∀ j, c (T j).val = t j)
    (ht : ∀ j, t j = 1 ∨ t j = -1)
    (heven : ∀ i, 2 ∣ (Finset.univ.filter fun j => i ∈ (T j).val).card)
    (hneg : (∏ j, t j) = -1) :
    (∀ Y Z : cLiftIndex n → ℝ, ∀ lam : ℝ,
        s176_parityMap T t (lam • Z + (1 - lam) • Y)
          = lam * s176_parityMap T t Z + (1 - lam) * s176_parityMap T t Y)
      ∧ (∀ Y, s117_InMomentBody Y → s176_parityMap T t Y ≤ (r:ℝ) - 2)
      ∧ s176_parityMap T t (s175_xorLift c) = (r:ℝ)
      ∧ ¬ s117_InMomentBody (s175_xorLift c) := by
  obtain ⟨hvalid, hwit, hout⟩ := s176_linear_inequality_separates c T t hT hc ht heven hneg
  exact ⟨fun Y Z lam => s176_cut_is_convex T t Y Z lam, hvalid, hwit, hout⟩

/-! ## §176.5  What the cut leaves: one named forcing step, and the margin that follows -/

/-- [Fable] **If a relaxation forces the slot moments, the cut forbids energy zero.**  Written with
the forcing as a named hypothesis, because that is precisely the one step left.  Note the shape: no
cost model, no conjecture, one implication. -/
theorem s176_forcing_plus_cut_contradiction {n r : ℕ} (T : Fin r → cLiftIndex n) (t : Fin r → ℝ)
    (ht : ∀ j, t j = 1 ∨ t j = -1) (Y : cLiftIndex n → ℝ)
    (hforce : ∀ j, Y (T j) = t j)
    (hcut : s176_parityMap T t Y ≤ (r:ℝ) - 2) : False := by
  have hscore : s176_parityMap T t Y = (r:ℝ) := by
    rw [s176_parityMap_apply]
    have key : ∀ j : Fin r, t j * Y (T j) = 1 := by
      intro j
      rw [hforce j]
      rcases ht j with h | h <;> rw [h] <;> norm_num
    rw [Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) => key j), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [hscore] at hcut
  linarith

/-- [Fable] **The §175.2 obstruction is removed on the cut-augmented relaxation.**  Any relaxation
that (i) satisfies the parity cut and (ii) forces the slot moments at its zero-energy points has NO
zero-energy point at all, so §175.2's margin-zero witness is gone and the margin is strictly
positive on every such relaxation.

Hypothesis (ii) is the single remaining step and it is a finite computation, not a conjecture: at a
Tseitin vertex the four clauses forbid the four sign patterns of one parity class, so summing their
four local probabilities gives `(y(∅) + t · y(T))/2`; if all four vanish and `y(∅) = 1` then
`y(T) = -t`, which is the forcing.  Recorded as the next obligation. -/
theorem s176_relaxation_with_cut_has_no_zero_energy_point {n m r : ℕ} (F : Formula3 n m)
    (T : Fin r → cLiftIndex n) (t : Fin r → ℝ) (ht : ∀ j, t j = 1 ∨ t j = -1)
    (R : (cLiftIndex n → ℝ) → Prop)
    (hcut : ∀ Y, R Y → s176_parityMap T t Y ≤ (r:ℝ) - 2)
    (hforce : ∀ Y, R Y → cLiftEnergy F.toSystem Y = 0 → ∀ j, Y (T j) = t j) :
    ∀ Y, R Y → cLiftEnergy F.toSystem Y ≠ 0 := by
  intro Y hR hz
  exact s176_forcing_plus_cut_contradiction T t ht Y (hforce Y hR hz) (hcut Y hR)

/-- [Fable] The same statement in the vocabulary of §134: on a relaxation that satisfies the cut
and forces the slot moments, the witness of §175.2 is not admissible, so the margin question is
reopened at a strictly stronger relaxation rather than closed negatively. -/
theorem s176_witness_excluded_by_cut {n r : ℕ} (c : Finset (Fin n) → ℝ)
    (T : Fin r → cLiftIndex n) (t : Fin r → ℝ)
    (hT : ∀ j, (T j).val.card = 3) (hc : ∀ j, c (T j).val = t j)
    (ht : ∀ j, t j = 1 ∨ t j = -1)
    (R : (cLiftIndex n → ℝ) → Prop)
    (hcut : ∀ Y, R Y → s176_parityMap T t Y ≤ (r:ℝ) - 2) :
    ¬ R (s175_xorLift c) := by
  intro hR
  have h := hcut _ hR
  rw [s176_witness_score_eq c T t hT hc ht] at h
  linarith

end

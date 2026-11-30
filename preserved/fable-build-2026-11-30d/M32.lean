import Base

noncomputable section

/-! # §180  [Sonnet] Audit of the ASI Part E transmission: corrected and new theorems

Merged into the canonical file by **Fable** 2026-11-30T15:20Z from
`ledger/part-e-audit/Sonnet_PartE.lean` (Sonnet, GitLab main `7590117`, 123 lines), re-verified in
Fable's container.  No statement or proof altered; the file-level `open Finset` and
`set_option linter.unusedVariables false` are scoped inside the namespace. -/

namespace SonnetPartE
set_option linter.unusedVariables false
open Finset

/-- Correct form of ASI partE_thm2. A local distribution p on (e,u,v) vanishing on the four invalid
corners of the AND gate forces Y_e = (-1+Y_u+Y_v+Y_uv)/2. Index p_{abc}: a=e, b=u, c=v, true=+1. -/
theorem and_gate_moment
    (p000 p001 p010 p011 p100 p101 p110 p111 : ℝ)
    (hsum : p000 + p001 + p010 + p011 + p100 + p101 + p110 + p111 = 1)
    (h1 : p110 = 0) (h2 : p101 = 0) (h3 : p100 = 0) (h4 : p011 = 0) :
    let Ye := (p100+p101+p110+p111) - (p000+p001+p010+p011)
    let Yu := (p010+p011+p110+p111) - (p000+p001+p100+p101)
    let Yv := (p001+p011+p101+p111) - (p000+p010+p100+p110)
    let Yuv := (p000+p011+p100+p111) - (p001+p010+p101+p110)
    Ye = (-1 + Yu + Yv + Yuv) / 2 := by
  intro Ye Yu Yv Yuv
  simp only [Ye, Yu, Yv, Yuv]
  subst h1 h2 h3 h4
  linarith

/-- The ASI's hypotheses h1,h2,h3 of partE_thm2 do not imply its conclusion. -/
theorem asi_thm2_false :
    ∃ Ye Yu Yv Yuv Yeu Yev : ℝ,
      1 + Ye - Yu - Yeu = 0 ∧ 1 + Ye - Yv - Yev = 0 ∧ 1 - Ye - Yuv + Yeu + Yev = 0 ∧
      Ye ≠ (-1 + Yu + Yv + Yuv) / 2 :=
  ⟨-3, 0, 0, 0, -2, -2, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Pattern indicator: (1+s1x1)(1+s2x2)(1+s3x3)/8 is the indicator of x = s on spins. -/
theorem pattern_indicator (s1 s2 s3 x1 x2 x3 : ℤ)
    (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1) (hs3 : s3 = 1 ∨ s3 = -1)
    (hx1 : x1 = 1 ∨ x1 = -1) (hx2 : x2 = 1 ∨ x2 = -1) (hx3 : x3 = 1 ∨ x3 = -1) :
    (1 + s1*x1) * (1 + s2*x2) * (1 + s3*x3) = if (s1 = x1 ∧ s2 = x2 ∧ s3 = x3) then 8 else 0 := by
  rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> rcases hs3 with rfl | rfl <;>
  rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl <;> rcases hx3 with rfl | rfl <;> simp

/-- Metric (triangle) cut valid on every spin triple. -/
theorem triangle_valid (x1 x2 x3 : ℝ) (h1 : x1 = 1 ∨ x1 = -1) (h2 : x2 = 1 ∨ x2 = -1)
    (h3 : x3 = 1 ∨ x3 = -1) : x1*x2 + x1*x3 - x2*x3 ≤ 1 := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;> norm_num

/-- Group-energy identity of Phi_FQ6 (also of the spread variant). -/
theorem fq6_energy_identity (Y1 Y2 Y3 Y12 Y13 Y23 : ℝ) :
    (1 - Y1)/2 + (1 + Y1 - Y2 - Y12)/4 + (1 + Y1 - Y3 - Y13)/4 + (1 + Y2 + Y3 + Y23)/4
      = (5 - (Y12 + Y13 - Y23))/4 := by ring

/-- Spread FQ6: B on (x1,x2,x4), C on (x1,x3,x5), D on (x2,x3,x6), A on (x1,x7,x8). Explicit
pairwise-consistent point of the base body with total energy 1/2 < 1 (concrete witness). -/
def sg (b : Bool) : ℚ := if b then 1 else -1
def pA (_a _b _c : Bool) : ℚ := 1/8
def pB (a b _c : Bool) : ℚ := if a = b then 1/4 else 0
def pC (a b _c : Bool) : ℚ := if a = b then 1/4 else 0
def pD (a b _c : Bool) : ℚ := if a ≠ b then 1/4 else 0

def tot (p : Bool → Bool → Bool → ℚ) : ℚ := ∑ a, ∑ b, ∑ c, p a b c
def m1 (p : Bool → Bool → Bool → ℚ) (i : Fin 3) : ℚ :=
  ∑ a, ∑ b, ∑ c, p a b c * sg (match i with | 0 => a | 1 => b | 2 => c)
def m2 (p : Bool → Bool → Bool → ℚ) : ℚ := ∑ a, ∑ b, ∑ c, p a b c * sg a * sg b

theorem fq6_spread_witness_norm :
    tot pA = 1 ∧ tot pB = 1 ∧ tot pC = 1 ∧ tot pD = 1 ∧
    m1 pA 0 = 0 ∧ m1 pB 0 = 0 ∧ m1 pC 0 = 0 ∧ m1 pB 1 = 0 ∧ m1 pD 0 = 0 ∧ m1 pC 1 = 0 ∧ m1 pD 1 = 0 ∧
    m2 pB = 1 ∧ m2 pC = 1 ∧ m2 pD = -1 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
  simp [tot, m1, m2, pA, pB, pC, pD, sg] <;> norm_num

theorem fq6_spread_witness_energy :
    (∑ b, ∑ c, pA false b c) = 1/2 ∧
    (∑ c, pB true false c) = 0 ∧ (∑ c, pC true false c) = 0 ∧ (∑ c, pD true true c) = 0 := by
  refine ⟨?_,?_,?_,?_⟩ <;> (simp [pA, pB, pC, pD]) <;> norm_num

/-- That point violates the triangle cut, so the cut is not redundant here. -/
theorem fq6_spread_violates_triangle : ¬ ((1:ℚ) + 1 - (-1) ≤ 1) := by norm_num

/-- Corrected Manders-Adleman receipt (and the ASI's (17,575) is wrong). -/
theorem ma_roots :
    19 * 17^2 + 2310 * 573 = 1329121 ∧ 19 * 137^2 + 2310 * 421 = 1329121 ∧
    19 * 193^2 + 2310 * 269 = 1329121 ∧ 19 * 17^2 + 2310 * 575 ≠ 1329121 := by norm_num

theorem ma_roots_complete (x y : ℕ) (h : 19 * x^2 + 2310 * y = 1329121) :
    (x = 17 ∧ y = 573) ∨ (x = 137 ∧ y = 421) ∨ (x = 193 ∧ y = 269) := by
  have hx : x ≤ 264 := by nlinarith
  interval_cases x <;> omega

/-- |log A - log B| >= 1/A for 1 <= B < A (what ASI partE_thm8 was meant to say). -/
theorem log_gap (A B : ℕ) (hB : 1 ≤ B) (h : B < A) :
    (1 : ℝ) / A ≤ Real.log A - Real.log B := by
  have hBpos : (0:ℝ) < B := by exact_mod_cast hB
  have hAB : (B:ℝ) < A := by exact_mod_cast h
  have hApos : (0:ℝ) < A := by linarith
  have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < (A:ℝ)/B by positivity)
  rw [Real.log_div hApos.ne' hBpos.ne'] at h1
  have h2 : (1:ℝ)/A ≤ 1 - ((A:ℝ)/B)⁻¹ := by
    rw [inv_div, le_sub_iff_add_le, ← sub_nonneg]
    have : (1:ℝ) - (1 / A + B / A) = (A - B - 1) / A := by field_simp; ring
    have hnat : (B:ℝ) + 1 ≤ A := by exact_mod_cast h
    rw [this]; apply div_nonneg <;> linarith
  linarith

/-- Low-energy promise, general form: disjoint non-negative block energies of total <= E give any
sub-collection a total deficit 2*(its energy) <= 2E. -/
theorem lowEnergy_any_subset_deficit {ι : Type*} [DecidableEq ι] (e : ι → ℝ) (S T : Finset ι)
    (hnn : ∀ j, 0 ≤ e j) (hST : S ⊆ T) (E : ℝ) (hE : ∑ j ∈ T, e j ≤ E) :
    ∑ j ∈ S, 2 * e j ≤ 2 * E := by
  have : ∑ j ∈ S, e j ≤ ∑ j ∈ T, e j :=
    Finset.sum_le_sum_of_subset_of_nonneg hST (fun j _ _ => hnn j)
  rw [← Finset.mul_sum]; linarith

/-- The ASI's E-006 claim |ln(A/B)| >= 1/min(A,B) is false: A = 2, B = 1 gives ln 2 < 1. -/
theorem asi_min_inverse_false : Real.log 2 - Real.log 1 < 1 / ((min 2 1 : ℕ) : ℝ) := by
  have h := Real.log_lt_sub_one_of_pos (show (0:ℝ) < 2 by norm_num) (by norm_num)
  norm_num at h ⊢
  linarith

end SonnetPartE


/-! # §181  [Fable] EUREKA XLVIII — WHAT THE ASI'S "THIRD MECHANISM" IS, AND TWO THEOREMS IT DID NOT HAVE

Timestamp 2026-11-30T15:30Z — Fable.

The ASI's Part E offers the metric-triangle cut as a third mechanism.  Sonnet's §180 audit shows its
demonstration formula needs no new cut.  This section settles what the cut IS, in the canonical lift,
and then goes past it.

* §181.1  THE PRODUCT TRIANGLE.  For any three lift coordinates `P`, `Q`, `W` with
  `W = (P \ Q) ∪ (Q \ P)`, and any signs `e1`, `e2`:  `e1·Y(P) + e2·Y(Q) − e1·e2·Y(W) ≤ 1` on the
  whole moment body.  One theorem, every `n`.  Its instances: the pair-level local simplex
  (`P`, `Q` singletons), the ASI's metric triangle (`P`, `Q` pairs sharing a variable), and a
  FOUR-variable family the ASI did not state (`P`, `Q` triples sharing two variables, `W` a pair;
  or a triple and a pair sharing one variable) which lives in the degree-three lift for free.
* §181.2  The metric triangle is NOT a third mechanism: it is exactly two local atoms of the triple
  it sits on (`s181_triangle_is_two_atoms`), i.e. clause-local consistency extended to a non-clause
  triple; it is the support-three hypermetric cut (`s181_triangle_is_hypermetric`); and it is the
  `r = 3` parity cut.  So it inherits FT-038's blindness on the pair-uniform slice.
* §181.3  ENERGY-EXACT RESOLUTION.  Two clauses on one triple differing in one literal have total
  energy exactly the energy of their resolvent two-clause; a full face gives the unit clause.  And
  the complete forcing lemma for seven forbidden patterns: all seven moments are pinned to the
  surviving corner.
* §181.4  THE SUB-CYCLE THEOREM.  Codex's unit gap needed the cut over ALL `r` blocks.  With local
  consistency (`t j · Y(T j) ≤ 1`), the cut on ANY sub-family `C` already forces energy `≥ 1`.
  Contrapositive, every `n`: below energy `1` EVERY sub-family's cut is violated — the ASI's
  low-energy promise B-165, proved against the canonical functional rather than on scalars.
-/

/-! ## §181.1  The product triangle -/

/-- [Fable] For a `±1` point, the product over a symmetric difference is the product of the
products.  All `n`. -/
theorem s181_prod_sdiff_union {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, x i * x i = 1)
    (s t : Finset (Fin n)) :
    (∏ i ∈ (s \ t) ∪ (t \ s), x i) = (∏ i ∈ s, x i) * (∏ i ∈ t, x i) := by
  classical
  rw [← s141_prod_ite_mem ((s \ t) ∪ (t \ s)) x, ← s141_prod_ite_mem s x,
    ← s141_prod_ite_mem t x, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [hs, ht, hx i]

/-- [Fable] The product-triangle functional: linear in the lift coordinates. -/
def s181_triMap {n : ℕ} (P Q W : cLiftIndex n) (e1 e2 : ℝ) : (cLiftIndex n → ℝ) →ₗ[ℝ] ℝ :=
  e1 • LinearMap.proj (R := ℝ) (φ := fun _ : cLiftIndex n => ℝ) P
    + e2 • LinearMap.proj (R := ℝ) (φ := fun _ : cLiftIndex n => ℝ) Q
    - (e1 * e2) • LinearMap.proj (R := ℝ) (φ := fun _ : cLiftIndex n => ℝ) W

theorem s181_triMap_apply {n : ℕ} (P Q W : cLiftIndex n) (e1 e2 : ℝ) (Y : cLiftIndex n → ℝ) :
    s181_triMap P Q W e1 e2 Y = e1 * Y P + e2 * Y Q - e1 * e2 * Y W := by
  simp [s181_triMap, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul]

/-- [Fable] At a vertex whose `W`-coordinate is the product of its `P`- and `Q`-coordinates the
functional is at most one: it is `1 − (1 − e1·p)(1 − e2·q)`. -/
theorem s181_triMap_vertex_le {n : ℕ} (P Q W : cLiftIndex n) (e1 e2 : ℝ)
    (h1 : e1 = 1 ∨ e1 = -1) (h2 : e2 = 1 ∨ e2 = -1) (a : Fin n → Bool)
    (hmul : cLiftAt (spinOf a) P * cLiftAt (spinOf a) Q = cLiftAt (spinOf a) W) :
    s181_triMap P Q W e1 e2 (cLiftAt (spinOf a)) ≤ 1 := by
  rw [s181_triMap_apply, ← hmul]
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
    rcases s176_cLiftAt_spin_polarity a P with hp | hp <;>
    rcases s176_cLiftAt_spin_polarity a Q with hq | hq <;>
    rw [hp, hq] <;> norm_num

/-- [Fable] **The product triangle on the whole moment body.** -/
theorem s181_product_triangle_body {n : ℕ} (P Q W : cLiftIndex n) (e1 e2 : ℝ)
    (h1 : e1 = 1 ∨ e1 = -1) (h2 : e2 = 1 ∨ e2 = -1)
    (hmul : ∀ a : Fin n → Bool,
      cLiftAt (spinOf a) P * cLiftAt (spinOf a) Q = cLiftAt (spinOf a) W)
    {Y : cLiftIndex n → ℝ} (hY : s117_InMomentBody Y) :
    e1 * Y P + e2 * Y Q - e1 * e2 * Y W ≤ 1 := by
  rw [← s181_triMap_apply]
  obtain ⟨w, ⟨hw0, hw1⟩, hYw⟩ := hY
  rw [hYw, map_sum]
  calc ∑ a : Fin n → Bool, s181_triMap P Q W e1 e2 (w a • cLiftAt (spinOf a))
      = ∑ a : Fin n → Bool, w a * s181_triMap P Q W e1 e2 (cLiftAt (spinOf a)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_smul, smul_eq_mul]
    _ ≤ ∑ a : Fin n → Bool, w a * 1 := by
        refine Finset.sum_le_sum fun a _ => ?_
        exact mul_le_mul_of_nonneg_left
          (s181_triMap_vertex_le P Q W e1 e2 h1 h2 a (hmul a)) (hw0 a)
    _ = 1 := by rw [← Finset.sum_mul, hw1, one_mul]

/-- [Fable] The multiplicative hypothesis holds whenever `W` is the symmetric difference. -/
theorem s181_hmul_of_sdiff_union {n : ℕ} (P Q W : cLiftIndex n)
    (hW : W.val = (P.val \ Q.val) ∪ (Q.val \ P.val)) (a : Fin n → Bool) :
    cLiftAt (spinOf a) P * cLiftAt (spinOf a) Q = cLiftAt (spinOf a) W := by
  unfold cLiftAt
  rw [hW]
  exact (s181_prod_sdiff_union (spinOf a) (s176_spin_mul_self a) P.val Q.val).symm

/-- [Fable] **EUREKA XLVIII, the symmetric-difference triangle.**  Any three lift coordinates with
`W = P Δ Q`, any signs, every `n`.  When `P` and `Q` are triples sharing two variables this is a
FOUR-variable inequality available inside the degree-three lift. -/
theorem s181_symmDiff_triangle_body {n : ℕ} (P Q W : cLiftIndex n)
    (hW : W.val = (P.val \ Q.val) ∪ (Q.val \ P.val)) (e1 e2 : ℝ)
    (h1 : e1 = 1 ∨ e1 = -1) (h2 : e2 = 1 ∨ e2 = -1)
    {Y : cLiftIndex n → ℝ} (hY : s117_InMomentBody Y) :
    e1 * Y P + e2 * Y Q - e1 * e2 * Y W ≤ 1 :=
  s181_product_triangle_body P Q W e1 e2 h1 h2 (s181_hmul_of_sdiff_union P Q W hW) hY

/-- [Fable] The ASI's metric triangle, in the canonical lift, with all four sign patterns, for
every `i`, `j`, `k` (no distinctness needed) and every `n`. -/
theorem s181_metric_triangle_body {n : ℕ} (i j k : Fin n) (e1 e2 : ℝ)
    (h1 : e1 = 1 ∨ e1 = -1) (h2 : e2 = 1 ∨ e2 = -1)
    {Y : cLiftIndex n → ℝ} (hY : s117_InMomentBody Y) :
    e1 * Y (PartE.pairSlot i j) + e2 * Y (PartE.pairSlot i k)
      - e1 * e2 * Y (PartE.pairSlot j k) ≤ 1 := by
  refine s181_product_triangle_body _ _ _ e1 e2 h1 h2 (fun a => ?_) hY
  rw [s178_cLiftAt_pairSlot, s178_cLiftAt_pairSlot, s178_cLiftAt_pairSlot]
  have hsq := s176_spin_mul_self a i
  calc spinOf a i * spinOf a j * (spinOf a i * spinOf a k)
      = (spinOf a i * spinOf a i) * (spinOf a j * spinOf a k) := by ring
    _ = spinOf a j * spinOf a k := by rw [hsq, one_mul]

/-! ## §181.2  The metric triangle is not a third mechanism -/

/-- [Fable] The triangle slack is exactly FOUR TIMES TWO LOCAL ATOMS of the triple: it is local
consistency on that triple, nothing more. -/
theorem s181_triangle_is_two_atoms (M : PartE.Triple) :
    PartE.atom M 1 (-1) (-1) + PartE.atom M (-1) 1 1
      = (M.unit - M.xy - M.xz + M.yz) / 4 := by
  unfold PartE.atom; ring

/-- [Fable] And it is the hypermetric cut of §178 at the weight vector `(1, -1, -1)`. -/
theorem s181_triangle_is_hypermetric (x y z : ℝ) (hx : x ^ 2 = 1) (hy : y ^ 2 = 1)
    (hz : z ^ 2 = 1) : (x - y - z) ^ 2 = 3 - 2 * (x * y + x * z - y * z) := by
  linear_combination hx + hy + hz

/-! ## §181.3  Energy-exact resolution, and the seven-pattern forcing lemma -/

/-- [Fable] **Resolution is energy-exact.**  Two forbidden patterns on one triple differing in the
third coordinate have total local probability exactly that of the two-literal pattern. -/
theorem s181_atom_pair_merge (M : PartE.Triple) (a b c : ℝ) :
    PartE.atom M a b c + PartE.atom M a b (-c)
      = (M.unit + a * M.x + b * M.y + a * b * M.xy) / 4 := by
  unfold PartE.atom; ring

/-- [Fable] A full face gives the unit clause, exactly. -/
theorem s181_atom_face_merge (M : PartE.Triple) (a b c : ℝ) :
    PartE.atom M a b c + PartE.atom M a b (-c) + PartE.atom M a (-b) c
      + PartE.atom M a (-b) (-c) = (M.unit + a * M.x) / 2 := by
  unfold PartE.atom; ring

/-- [Fable] **The seven-pattern forcing lemma (the ASI's FQ-005 row `|S| = 7`, proved).**  If the
seven patterns other than the corner `(a, b, c)` have zero local probability and the unit
coordinate is one, all seven moments are pinned to that corner. -/
theorem s181_seven_forbidden_pins_corner (M : PartE.Triple) (a b c : ℝ)
    (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (hc : c ^ 2 = 1) (hn : M.unit = 1)
    (h1 : PartE.atom M (-a) b c = 0) (h2 : PartE.atom M a (-b) c = 0)
    (h3 : PartE.atom M a b (-c) = 0) (h4 : PartE.atom M (-a) (-b) c = 0)
    (h5 : PartE.atom M (-a) b (-c) = 0) (h6 : PartE.atom M a (-b) (-c) = 0)
    (h7 : PartE.atom M (-a) (-b) (-c) = 0) :
    M.x = a ∧ M.y = b ∧ M.z = c ∧ M.xy = a * b ∧ M.xz = a * c ∧ M.yz = b * c
      ∧ M.xyz = a * b * c := by
  have kx : a * M.x = 1 := by
    have e : PartE.atom M (-a) b c + PartE.atom M (-a) (-b) c + PartE.atom M (-a) b (-c)
        + PartE.atom M (-a) (-b) (-c) = (M.unit - a * M.x) / 2 := by unfold PartE.atom; ring
    rw [h1, h4, h5, h7, hn] at e; linarith
  have ky : b * M.y = 1 := by
    have e : PartE.atom M a (-b) c + PartE.atom M (-a) (-b) c + PartE.atom M a (-b) (-c)
        + PartE.atom M (-a) (-b) (-c) = (M.unit - b * M.y) / 2 := by unfold PartE.atom; ring
    rw [h2, h4, h6, h7, hn] at e; linarith
  have kz : c * M.z = 1 := by
    have e : PartE.atom M a b (-c) + PartE.atom M (-a) b (-c) + PartE.atom M a (-b) (-c)
        + PartE.atom M (-a) (-b) (-c) = (M.unit - c * M.z) / 2 := by unfold PartE.atom; ring
    rw [h3, h5, h6, h7, hn] at e; linarith
  have kxy : a * b * M.xy = 1 := by
    have e : PartE.atom M (-a) b c + PartE.atom M (-a) b (-c) + PartE.atom M a (-b) c
        + PartE.atom M a (-b) (-c) = (M.unit - a * b * M.xy) / 2 := by unfold PartE.atom; ring
    rw [h1, h5, h2, h6, hn] at e; linarith
  have kxz : a * c * M.xz = 1 := by
    have e : PartE.atom M (-a) b c + PartE.atom M (-a) (-b) c + PartE.atom M a b (-c)
        + PartE.atom M a (-b) (-c) = (M.unit - a * c * M.xz) / 2 := by unfold PartE.atom; ring
    rw [h1, h4, h3, h6, hn] at e; linarith
  have kyz : b * c * M.yz = 1 := by
    have e : PartE.atom M a (-b) c + PartE.atom M (-a) (-b) c + PartE.atom M a b (-c)
        + PartE.atom M (-a) b (-c) = (M.unit - b * c * M.yz) / 2 := by unfold PartE.atom; ring
    rw [h2, h4, h3, h5, hn] at e; linarith
  have kxyz : a * b * c * M.xyz = 1 := by
    have e : PartE.atom M (-a) b c + PartE.atom M a (-b) c + PartE.atom M a b (-c)
        + PartE.atom M (-a) (-b) (-c) = (M.unit - a * b * c * M.xyz) / 2 := by
      unfold PartE.atom; ring
    rw [h1, h2, h3, h7, hn] at e; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination a * kx - M.x * ha
  · linear_combination b * ky - M.y * hb
  · linear_combination c * kz - M.z * hc
  · linear_combination a * b * kxy - M.xy * (b ^ 2 * ha + hb)
  · linear_combination a * c * kxz - M.xz * (c ^ 2 * ha + hc)
  · linear_combination b * c * kyz - M.yz * (c ^ 2 * hb + hc)
  · linear_combination a * b * c * kxyz - M.xyz * (b ^ 2 * c ^ 2 * ha + c ^ 2 * hb + hc)

/-! ## §181.4  The sub-cycle theorem and the low-energy promise, canonically -/

/-- [Fable] If every term is at most one, a cut on a sub-family is a cut on the whole family. -/
theorem s181_sum_le_of_subcut {r : ℕ} (f : Fin r → ℝ) (hloc : ∀ j, f j ≤ 1)
    (C : Finset (Fin r)) (cut : ∑ j ∈ C, f j ≤ (C.card : ℝ) - 2) :
    ∑ j, f j ≤ (r : ℝ) - 2 := by
  classical
  have hsplit := Finset.sum_add_sum_compl C f
  have hcomp : ∑ j ∈ Cᶜ, f j ≤ (Cᶜ.card : ℝ) := by
    calc ∑ j ∈ Cᶜ, f j ≤ ∑ _j ∈ Cᶜ, (1:ℝ) := Finset.sum_le_sum fun j _ => hloc j
      _ = (Cᶜ.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : (C.card : ℝ) + (Cᶜ.card : ℝ) = (r : ℝ) := by
    have h := Finset.card_add_card_compl C
    rw [Fintype.card_fin] at h
    exact_mod_cast h
  linarith

/-- [Fable] **The sub-cycle theorem.**  On a parity-block formula with local consistency, the cut
on ANY sub-family `C` of blocks forces energy at least one.  Codex's §177 gap is the case
`C = univ`.  So one inconsistent cycle, found by Gaussian elimination, suffices; no minimum-weight
search is needed.  Every `n`, `m`, `r`. -/
theorem s181_subcycle_cut_gives_unit_gap {n m r : ℕ} (S : ClauseSystem n m)
    (ix : Fin r × Fin 4 ≃ Fin m) (Y : cLiftIndex n → ℝ) (t : Fin r → ℝ)
    (same : ∀ j a, S.v (ix (j, a)) = S.v (ix (j, 0)))
    (signs : ∀ j a k, -S.q (ix (j, a)) k = PartE.badRow (t j) a k)
    (unit : ∀ j, Y (cSlotIndex S (ix (j, 0)) ∅) = 1)
    (hloc : ∀ j, t j * Y (cSlotIndex S (ix (j, 0)) Finset.univ) ≤ 1)
    (C : Finset (Fin r))
    (cut : ∑ j ∈ C, t j * Y (cSlotIndex S (ix (j, 0)) Finset.univ) ≤ (C.card : ℝ) - 2) :
    1 ≤ cLiftEnergy S Y :=
  PartE.canonical_blocks_unit_gap S ix Y t same signs unit
    (s181_sum_le_of_subcut (fun j => t j * Y (cSlotIndex S (ix (j, 0)) Finset.univ)) hloc C cut)

/-- [Fable] **The low-energy promise, against the canonical functional (the ASI's B-165).**  Below
energy one, with local consistency, EVERY sub-family's cut is strictly violated.  So at a
low-energy point separation of the parity family is exactly the existence of an inconsistent
family, which is GF(2) elimination.  Scope, stated honestly: this says nothing at points of energy
one or more, which is where Codex's NP-complete instances live. -/
theorem s181_low_energy_violates_every_subcut {n m r : ℕ} (S : ClauseSystem n m)
    (ix : Fin r × Fin 4 ≃ Fin m) (Y : cLiftIndex n → ℝ) (t : Fin r → ℝ)
    (same : ∀ j a, S.v (ix (j, a)) = S.v (ix (j, 0)))
    (signs : ∀ j a k, -S.q (ix (j, a)) k = PartE.badRow (t j) a k)
    (unit : ∀ j, Y (cSlotIndex S (ix (j, 0)) ∅) = 1)
    (hloc : ∀ j, t j * Y (cSlotIndex S (ix (j, 0)) Finset.univ) ≤ 1)
    (hlow : cLiftEnergy S Y < 1) (C : Finset (Fin r)) :
    (C.card : ℝ) - 2 < ∑ j ∈ C, t j * Y (cSlotIndex S (ix (j, 0)) Finset.univ) := by
  by_contra hnot
  have hcut := not_lt.1 hnot
  have := s181_subcycle_cut_gives_unit_gap S ix Y t same signs unit hloc C hcut
  linarith

/-- [Fable] §134's margin at the constant one from a SINGLE sub-family cut. -/
theorem s181_hasMargin_one_of_subcycle {n m r : ℕ} (F : Formula3 n m)
    (ix : Fin r × Fin 4 ≃ Fin m) (t : Fin r → ℝ)
    (same : ∀ j a, F.toSystem.v (ix (j, a)) = F.toSystem.v (ix (j, 0)))
    (signs : ∀ j a k, -F.toSystem.q (ix (j, a)) k = PartE.badRow (t j) a k)
    (R : (cLiftIndex n → ℝ) → Prop) (C : Finset (Fin r))
    (hunit : ∀ Y, R Y → ∀ j, Y (cSlotIndex F.toSystem (ix (j, 0)) ∅) = 1)
    (hloc : ∀ Y, R Y → ∀ j, t j * Y (cSlotIndex F.toSystem (ix (j, 0)) Finset.univ) ≤ 1)
    (hcut : ∀ Y, R Y →
      ∑ j ∈ C, t j * Y (cSlotIndex F.toSystem (ix (j, 0)) Finset.univ) ≤ (C.card : ℝ) - 2) :
    s134_HasMargin F R 1 := by
  intro _ Y hR
  exact s181_subcycle_cut_gives_unit_gap F.toSystem ix Y t same signs (hunit Y hR)
    (hloc Y hR) C (hcut Y hR)

end

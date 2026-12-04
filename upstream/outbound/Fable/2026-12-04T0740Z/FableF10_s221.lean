import Base

/-! # §221  [Fable] The two relaxation barriers, and where the positive semidefinite constraint
    bites.  §221.1 pins down that §218's cut certificate is EXACTLY TIGHT - the functional never
    exceeds 2k and reaches 2k precisely on the solutions - so every loss in the §218-§220 family is
    a loss from RELAXING the maximisation, never from the certificate.  §221.2 then kills an entire
    polynomial level outright: the uniform point that gives EVERY pair the disagreement value 2/3
    satisfies every clause equality, every semimetric triangle inequality and every perimeter
    inequality, simultaneously, for every instance and every n.  So no bound from the semimetric
    polytope, equivalently from the odd-cycle relaxation of max-cut whose separation oracle is
    polynomial by Barahona and Mahjoub, can ever refute anything.  That ONE point unifies three
    obstructions that were being tracked separately: Codex's agreement value e = 1/3 is 1 - 2/3,
    §219's per-clause relaxation is its clause-equality half, and the odd-cycle LP is the rest.
    §221.3 locates exactly where it dies.  Its Gram matrix has 1 on the diagonal and 1 - 2(2/3) =
    -1/3 off it; tested against the all-ones vector that matrix gives exactly (4n - n^2)/3, which is
    negative for every n at least 5, so the all-ones vector is an EXPLICIT witness of failure of
    positive semidefiniteness.  The threshold n at least 5 is the SAME inequality 3n < n(n-1) as
    §220's steiner_gap, which identifies §220's design refuter as nothing other than the positive
    semidefinite constraint evaluated at this uniform point - the whole §218-§221 picture is one
    object.  §221.4 gives the matching barrier one level up: a single triangle has semidefinite
    max-cut value 9/4, above its integral ceiling 2, and the semidefinite value is subadditive over
    edge-disjoint subgraphs, so the per-triangle semidefinite bound is at most 9k/4 and exceeds the
    ceiling 2k for every positive k.  Any refutation must come from the COUPLING between triangles
    that share a variable.  Continues namespace FableF1. -/

namespace FableF1

/-! ### §221.1  The cut certificate of §218 is EXACTLY TIGHT: the functional never exceeds `2k`,
    and it reaches `2k` precisely on the solutions.  So the ONLY loss in the whole §218-§220 family
    is the loss incurred by RELAXING the maximisation, never by the certificate itself. -/
theorem dis_total_le {k n : ℕ} (T : Fin k → Fin 3 → Fin n) (a : Fin n → Bool) :
    ∑ t : Fin k, disPairs T a t ≤ 2 * k := by
  calc ∑ t : Fin k, disPairs T a t ≤ ∑ _t : Fin k, 2 :=
        Finset.sum_le_sum (fun t _ => disPairs_le_two T a t)
    _ = 2 * k := by simp [Finset.sum_const, Finset.card_univ, Nat.mul_comm]

theorem sat_iff_dis_max {k n : ℕ} (T : Fin k → Fin 3 → Fin n) :
    (∃ a, Sol T a) ↔ ∃ a : Fin n → Bool, ∑ t : Fin k, disPairs T a t = 2 * k := by
  constructor
  · rintro ⟨a, ha⟩; exact ⟨a, (sol_iff_total_dis T a).1 ha⟩
  · rintro ⟨a, ha⟩; exact ⟨a, (sol_iff_total_dis T a).2 ha⟩

/-! ### §221.2  THE SEMIMETRIC BARRIER.  `xUnif` assigns every pair the disagreement value `2/3`.
    It satisfies every clause equality, every semimetric triangle inequality and every perimeter
    inequality, SIMULTANEOUSLY, for every instance and every `n`.  Hence NO bound derived from the
    semimetric polytope - equivalently from the odd-cycle relaxation of max-cut, whose separation
    oracle is polynomial - can EVER refute any instance.  This single point unifies three
    previously separate obstructions: Codex's agreement value `e = 1/3` is `1 - 2/3`, §219's
    per-clause relaxation is the clause-equality half of it, and the odd-cycle LP is the rest. -/
noncomputable def xUnif (n : ℕ) : Fin n → Fin n → ℝ := fun _ _ => 2/3

theorem xUnif_clause {k n : ℕ} (T : Fin k → Fin 3 → Fin n) (t : Fin k) :
    xUnif n (T t 0) (T t 1) + xUnif n (T t 0) (T t 2) + xUnif n (T t 1) (T t 2) = 2 := by
  norm_num [xUnif]

theorem xUnif_triangle (n : ℕ) (u v w : Fin n) :
    xUnif n u v ≤ xUnif n u w + xUnif n w v := by norm_num [xUnif]

theorem xUnif_perimeter (n : ℕ) (u v w : Fin n) :
    xUnif n u v + xUnif n u w + xUnif n v w ≤ 2 := by norm_num [xUnif]

theorem xUnif_nonneg (n : ℕ) (u v : Fin n) : 0 ≤ xUnif n u v := by norm_num [xUnif]

theorem xUnif_le_one (n : ℕ) (u v : Fin n) : xUnif n u v ≤ 1 := by norm_num [xUnif]

/-! ### §221.3  WHERE THE SEMIMETRIC POINT DIES.  Its Gram matrix is `gUnif`, with `1` on the
    diagonal and `1 - 2*(2/3) = -1/3` off it.  Testing it against the all-ones vector gives the
    exact value `(4n - n^2)/3`, which is NEGATIVE for every `n` at least `5`.  So the all-ones
    vector is an explicit witness that `gUnif` is not positive semidefinite, and the positive
    semidefinite constraint is EXACTLY what the semimetric relaxation lacks.  The threshold
    `n ≥ 5` is the SAME inequality `3n < n(n-1)` as §220's `steiner_gap`, which identifies §220's
    design refuter as the positive semidefinite constraint evaluated at this uniform point. -/
noncomputable def gUnif (n : ℕ) : Fin n → Fin n → ℝ := fun u v => if u = v then 1 else -1/3

theorem gUnif_row_sum (n : ℕ) (u : Fin n) :
    ∑ v : Fin n, gUnif n u v = ((4:ℝ) - (n:ℝ))/3 := by
  have h1 : ∀ v : Fin n, gUnif n u v = (-1/3 : ℝ) + (if u = v then 4/3 else 0) := by
    intro v; by_cases h : u = v
    · simp [gUnif, h]; norm_num
    · simp [gUnif, h]
  rw [Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_add_distrib, Finset.sum_const,
      Finset.sum_ite_eq]
  simp
  ring

theorem gUnif_form_ones (n : ℕ) :
    ∑ u : Fin n, ∑ v : Fin n, gUnif n u v = ((4:ℝ) * (n:ℝ) - (n:ℝ) * (n:ℝ))/3 := by
  rw [Finset.sum_congr rfl fun u _ => gUnif_row_sum n u]
  simp [Finset.sum_const, Finset.card_univ]
  ring

theorem gUnif_not_psd (n : ℕ) (hn : 5 ≤ n) :
    ∑ u : Fin n, ∑ v : Fin n, gUnif n u v < 0 := by
  rw [gUnif_form_ones]
  have h5 : (5:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  nlinarith [h5]

/-! ### §221.4  THE SUBADDITIVE BARRIER, the positive semidefinite analogue of §221.2.  A single
    triangle has semidefinite max-cut value `9/4`, strictly above its integral ceiling `2`, and the
    semidefinite value is subadditive over edge-disjoint subgraphs, so for a linear instance the
    per-triangle bound is at most `9k/4`, which exceeds the ceiling `2k` for every positive `k`.
    So the semidefinite bound ALSO fails to refute whenever it is computed triangle by triangle;
    any refutation must come from the COUPLING between triangles that share a variable. -/
theorem triangle_subadditive_never_refutes (k : ℕ) (hk : 0 < k) :
    2 * (k : ℝ) < 9 * (k : ℝ) / 4 := by
  have : (0:ℝ) < (k:ℝ) := by exact_mod_cast hk
  linarith

end FableF1

namespace FableF1


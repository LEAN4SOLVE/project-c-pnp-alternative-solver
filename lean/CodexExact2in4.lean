import ProjectC

/-!
Arithmetic closure for the two-odd-vertex exact-2-in-4 variant.  The finite
incidence model supplies the displayed row-sum identity by double counting;
this theorem isolates the contradiction once that identity is available.
-/

theorem exact_two_odd_vertices_row_sum_contradiction
    (r : ℕ) (degL degR : Fin r → ℕ)
    (hL : ∀ u : Fin r, degL u = 2)
    (hR_sum : (∑ v : Fin r, degR v) + 2 = 2 * r)
    (hDouble : ∑ u : Fin r, degL u = ∑ v : Fin r, degR v) :
    False := by
  have hL_sum : (∑ u : Fin r, degL u) = 2 * r := by
    calc
      ∑ u : Fin r, degL u = ∑ _u : Fin r, 2 :=
        Finset.sum_congr rfl (fun u _ => hL u)
      _ = 2 * r := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        simp [mul_comm]
  omega

/-- The concrete K₄,₄ instance is the smallest member of the measured family;
this is kept as a named bridge to the abstract row-sum contradiction. -/
theorem exact_two_odd_vertices_k44_row_sums :
    (2 + 2 + 2 + 2 : ℕ) = 2 * 4 ∧
    (1 + 1 + 2 + 2 : ℕ) + 2 = 2 * 4 := by
  decide

import ProjectC

noncomputable section

def rowSumL {r : ℕ} (e : Fin r × Fin r → Bool) (u : Fin r) : ℕ :=
  ∑ v : Fin r, if e (u, v) then 1 else 0

def rowSumR {r : ℕ} (e : Fin r × Fin r → Bool) (v : Fin r) : ℕ :=
  ∑ u : Fin r, if e (u, v) then 1 else 0

theorem exact2in4_variant2_arbitrary_r
    (r : ℕ) (v₀ v₁ : Fin r) (hne : v₀ ≠ v₁)
    (e : Fin r × Fin r → Bool)
    (hL : ∀ u : Fin r, rowSumL e u = 2)
    (hR0 : rowSumR e v₀ = 1)
    (hR1 : rowSumR e v₁ = 1)
    (hRother : ∀ v : Fin r, v ≠ v₀ → v ≠ v₁ → rowSumR e v = 2) :
    False := by
  have hswap : (∑ u : Fin r, rowSumL e u) = ∑ v : Fin r, rowSumR e v := by
    dsimp [rowSumL, rowSumR]
    exact Finset.sum_comm
  have hLval : (∑ u : Fin r, rowSumL e u) = 2 * r := by
    calc
      ∑ u : Fin r, rowSumL e u = ∑ _u : Fin r, 2 :=
        Finset.sum_congr rfl (fun u _ => hL u)
      _ = 2 * r := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        simp [mul_comm]
  have hv0 : v₀ ∈ (Finset.univ : Finset (Fin r)) := Finset.mem_univ _
  have hv1erase : v₁ ∈ (Finset.univ : Finset (Fin r)).erase v₀ := by
    exact Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  have hc0 : ((Finset.univ : Finset (Fin r)).erase v₀).card = r - 1 := by
    rw [Finset.card_erase_of_mem hv0]
    simp [Fintype.card_fin]
  have hcard : (((Finset.univ : Finset (Fin r)).erase v₀).erase v₁).card = r - 2 := by
    rw [Finset.card_erase_of_mem hv1erase, hc0]
    omega
  have hrest : (∑ v ∈ ((Finset.univ : Finset (Fin r)).erase v₀).erase v₁, rowSumR e v) = 2 * (r - 2) := by
    calc
      ∑ v ∈ ((Finset.univ : Finset (Fin r)).erase v₀).erase v₁, rowSumR e v =
          ∑ _v ∈ ((Finset.univ : Finset (Fin r)).erase v₀).erase v₁, 2 :=
        Finset.sum_congr rfl (fun v hv => hRother v (by
          intro heq
          have hmem0 := (Finset.mem_erase.mp hv).2
          exact (Finset.mem_erase.mp hmem0).1 heq) (by
          intro heq; exact (Finset.mem_erase.mp hv).1 heq))
      _ = 2 * (r - 2) := by
        rw [Finset.sum_const, hcard]
        simp [mul_comm]
  have hRval : (∑ v : Fin r, rowSumR e v) = 2 * r - 2 := by
    rw [← Finset.add_sum_erase _ _ hv0, hR0]
    rw [← Finset.add_sum_erase _ _ hv1erase, hR1]
    rw [hrest]
    omega
  omega

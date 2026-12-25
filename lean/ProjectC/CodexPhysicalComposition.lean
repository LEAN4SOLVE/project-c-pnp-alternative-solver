import ProjectC.CodexPhysicalPoly

/-! Closure properties for the alternative physical resource bound. -/

def addPhysicalCost (cost₁ cost₂ : ℕ → ℕ → ℕ) (n m : ℕ) : ℕ :=
  cost₁ n m + cost₂ n m

theorem poly_resource_add
    (cost₁ cost₂ : ℕ → ℕ → ℕ)
    (h₁ : PolyResourceBound cost₁)
    (h₂ : PolyResourceBound cost₂) :
    PolyResourceBound (addPhysicalCost cost₁ cost₂) := by
  rcases h₁ with ⟨C₁, c₁, h₁⟩
  rcases h₂ with ⟨C₂, c₂, h₂⟩
  let c := max c₁ c₂
  refine ⟨C₁ + C₂, c, ?_⟩
  intro n m
  have hbase : 0 < n + m + 2 := by omega
  have hp₁ : (n + m + 2) ^ c₁ ≤ (n + m + 2) ^ c :=
    Nat.pow_le_pow_right hbase (le_max_left _ _)
  have hp₂ : (n + m + 2) ^ c₂ ≤ (n + m + 2) ^ c :=
    Nat.pow_le_pow_right hbase (le_max_right _ _)
  have h₁' : cost₁ n m ≤ C₁ * (n + m + 2) ^ c :=
    le_trans (h₁ n m) (Nat.mul_le_mul_left C₁ hp₁)
  have h₂' : cost₂ n m ≤ C₂ * (n + m + 2) ^ c :=
    le_trans (h₂ n m) (Nat.mul_le_mul_left C₂ hp₂)
  dsimp [addPhysicalCost]
  exact le_trans (Nat.add_le_add h₁' h₂') (by
    rw [Nat.add_mul])

theorem poly_resource_scale
    (cost : ℕ → ℕ → ℕ) (K : ℕ) (h : PolyResourceBound cost) :
    PolyResourceBound (fun n m => K * cost n m) := by
  rcases h with ⟨C, c, hc⟩
  refine ⟨K * C, c, ?_⟩
  intro n m
  exact le_trans (Nat.mul_le_mul_left K (hc n m)) (by rw [Nat.mul_assoc])

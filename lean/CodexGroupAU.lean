import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

noncomputable section

def cNAEAU (b₀ b₁ b₂ : Bool) : Bool := (b₀ != b₁) || (b₁ != b₂)

theorem groupAU_thm1_d1_semantic_impossibility
    {n k : ℕ} (T : Fin k → Fin 3 → Fin n) (p₀ p₁ p₂ : Fin n) :
    ¬ (∀ x₀ x₁ x₂ : Bool,
        (∃ a : Fin n → Bool,
          a p₀ = x₀ ∧ a p₁ = x₁ ∧ a p₂ = x₂ ∧
          ∀ t : Fin k, cNAEAU (a (T t 0)) (a (T t 1)) (a (T t 2)) = true) ↔
        ((if x₀ then (1 : ℕ) else 0) + (if x₁ then 1 else 0) +
          (if x₂ then 1 else 0) = 1)) := by
  intro h_enc
  have h_sat : ∃ a : Fin n → Bool,
      a p₀ = true ∧ a p₁ = false ∧ a p₂ = false ∧
      ∀ t : Fin k, cNAEAU (a (T t 0)) (a (T t 1)) (a (T t 2)) = true :=
    (h_enc true false false).mpr (by decide)
  rcases h_sat with ⟨a, hp₀, hp₁, hp₂, ha⟩
  let a' : Fin n → Bool := fun v => !(a v)
  have ha' : ∀ t : Fin k,
      cNAEAU (a' (T t 0)) (a' (T t 1)) (a' (T t 2)) = true := by
    intro t
    have h_flip : ∀ u v w : Bool,
        cNAEAU (!u) (!v) (!w) = cNAEAU u v w := by
      intro u v w
      cases u <;> cases v <;> cases w <;> rfl
    dsimp [a']
    rw [h_flip]
    exact ha t
  have h_bad := (h_enc false true true).mp
    ⟨a', by dsimp [a']; rw [hp₀]; rfl,
          by dsimp [a']; rw [hp₁]; rfl,
          by dsimp [a']; rw [hp₂]; rfl,
          ha'⟩
  norm_num at h_bad

theorem groupAU_thm2_clause_divisible_ideal_identity
    {R : Type*} [CommRing R]
    (h_char2 : ∀ z : R, z + z = 0)
    (a b c m : R) (ha : a * a = a) :
    let P := 1 + a + b + c + a * b + b * c + a * c
    a * P = a * b * c ∧ (m * a) * P = m * a * b * c := by
  intro P
  have h1 : a * P = a * b * c := by
    have h_exp : a * P =
        (a + a * a) + (a * b + (a * a) * b) +
          (a * c + (a * a) * c) + a * b * c := by
      dsimp [P]
      ring
    rw [ha, h_char2 a, h_char2 (a * b), h_char2 (a * c)] at h_exp
    simpa only [zero_add] using h_exp
  refine ⟨h1, ?_⟩
  rw [mul_assoc, h1]
  ring

theorem groupAU_thm3_punctured_fano_ring_substitution
    {R : Type*} [CommRing R]
    (h_char2 : ∀ z : R, z + z = 0)
    (x : R) (hx : x * x = x) :
    let P := fun (u v w : R) => 1 + u + v + w + u * v + v * w + u * w
    P x (1 + x) x = 0 ∧ P x (1 + x) (1 + x) = 0 ∧
    P x x (1 + x) = 0 := by
  intro P
  have h1 : P x (1 + x) x = 0 := by
    dsimp [P]
    ring_nf
    rw [show x ^ 2 = x by simpa [pow_two] using hx]
    have h_one := h_char2 (1 : R)
    have h_x := h_char2 x
    have h_two : (2 : R) = 0 := by
      simpa [one_add_one_eq_two] using h_one
    have h_two_x : x * (2 : R) = 0 := by
      calc
        x * (2 : R) = x + x := by ring
        _ = 0 := h_x
    have h_eight_x : x * (8 : R) = 0 := by
      calc
        x * (8 : R) = 4 * (x + x) := by ring
        _ = 0 := by rw [h_x]; simp
    ring_nf
    rw [h_two, h_eight_x]
    simp
  have h2 : P x (1 + x) (1 + x) = 0 := by
    dsimp [P]
    ring_nf
    rw [show x ^ 2 = x by simpa [pow_two] using hx]
    have h_one := h_char2 (1 : R)
    have h_x := h_char2 x
    have h_two : (2 : R) = 0 := by
      simpa [one_add_one_eq_two] using h_one
    have h_two_x : x * (2 : R) = 0 := by
      calc
        x * (2 : R) = x + x := by ring
        _ = 0 := h_x
    have h_four : (4 : R) = 0 := by
      calc
        (4 : R) = 2 + 2 := by norm_num
        _ = 0 := by rw [h_two]; simp
    have h_ten_x : x * (10 : R) = 0 := by
      calc
        x * (10 : R) = 5 * (x + x) := by ring
        _ = 0 := by rw [h_x]; simp
    ring_nf
    rw [h_four, h_ten_x]
    simp
  have h3 : P x x (1 + x) = 0 := by
    have hs : P x x (1 + x) = P x (1 + x) x := by
      dsimp [P]
      ring
    rw [hs]
    exact h1
  exact ⟨h1, h2, h3⟩

theorem groupAU_thm4_k44_variant2
    :
    let sumL := fun (e : Fin 4 × Fin 4 → Bool) (u : Fin 4) =>
      ∑ v : Fin 4, if e (u, v) then (1 : ℕ) else 0
    let sumR := fun (e : Fin 4 × Fin 4 → Bool) (v : Fin 4) =>
      ∑ u : Fin 4, if e (u, v) then (1 : ℕ) else 0
    (¬ ∃ e : Fin 4 × Fin 4 → Bool,
      (∀ u : Fin 4, sumL e u = 2) ∧
      sumR e 0 = 1 ∧ sumR e 1 = 1 ∧ sumR e 2 = 2 ∧ sumR e 3 = 2) ∧
    ((2 + 2 + 2 + 2 : ℕ) % 2 = (1 + 1 + 2 + 2 : ℕ) % 2) ∧
    ((2 + 2 + 2 + 2 : ℕ) % 3 ≠ (1 + 1 + 2 + 2 : ℕ) % 3) := by
  intro sumL sumR
  refine ⟨?_, by decide, by decide⟩
  rintro ⟨e, hL, hR0, hR1, hR2, hR3⟩
  have h_swap : (∑ u : Fin 4, sumL e u) = ∑ v : Fin 4, sumR e v := by
    dsimp [sumL, sumR]
    exact Finset.sum_comm
  have hL_val : (∑ u : Fin 4, sumL e u) = 8 := by
    rw [Fin.sum_univ_four, hL 0, hL 1, hL 2, hL 3]
  have hR_val : (∑ v : Fin 4, sumR e v) = 6 := by
    rw [Fin.sum_univ_four, hR0, hR1, hR2, hR3]
  omega

theorem groupAU_thm5_physical_quantifier_separation
    {Machine Lang : Type*}
    (Admissible : Machine → Prop)
    (SolvesInPolyPhys : Machine → Lang → Prop)
    (InClassP : Lang → Prop)
    (L₀ : Lang)
    (h_exist_witness : ∃ M : Machine,
      Admissible M ∧ SolvesInPolyPhys M L₀)
    (h_univ_sim : ∀ M : Machine, Admissible M →
      ∀ L : Lang, SolvesInPolyPhys M L → InClassP L) :
    InClassP L₀ := by
  rcases h_exist_witness with ⟨M, h_adm, h_solves⟩
  exact h_univ_sim M h_adm L₀ h_solves

#print axioms groupAU_thm1_d1_semantic_impossibility
#print axioms groupAU_thm2_clause_divisible_ideal_identity
#print axioms groupAU_thm3_punctured_fano_ring_substitution
#print axioms groupAU_thm4_k44_variant2
#print axioms groupAU_thm5_physical_quantifier_separation

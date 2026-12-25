import ProjectC
import ProjectC.CodexPuncturedFano
import ProjectC.CodexFormulaMap

noncomputable section

/-!
Audited subset of the AV handoff.  The global finite splitter theorem is
stated with explicit source clauses and one punctured-Fano gadget per source
variable.  The theorem is intentionally semantic: it does not silently claim
that an arbitrary occurrence compiler has already been supplied.
-/

def cNAEAV (b₀ b₁ b₂ : Bool) : Bool := (b₀ != b₁) || (b₁ != b₂)

def pfanoAV {n : ℕ} (b : Fin n × Fin 7 → Bool) (v : Fin n) : Prop :=
  cNAEAV (b (v, 0)) (b (v, 3)) (b (v, 4)) = true ∧
  cNAEAV (b (v, 0)) (b (v, 5)) (b (v, 6)) = true ∧
  cNAEAV (b (v, 1)) (b (v, 3)) (b (v, 5)) = true ∧
  cNAEAV (b (v, 1)) (b (v, 4)) (b (v, 6)) = true ∧
  cNAEAV (b (v, 2)) (b (v, 3)) (b (v, 6)) = true ∧
  cNAEAV (b (v, 2)) (b (v, 4)) (b (v, 5)) = true

def collapseAV {n : ℕ} (b : Fin n × Fin 7 → Bool) : Fin n → Bool :=
  fun v => b (v, 0)

def liftAV {n : ℕ} (a : Fin n → Bool) : Fin n × Fin 7 → Bool
  | (v, ⟨0, _⟩) => a v
  | (v, ⟨1, _⟩) => a v
  | (v, ⟨2, _⟩) => a v
  | (v, ⟨3, _⟩) => !(a v)
  | (v, ⟨4, _⟩) => a v
  | (v, ⟨5, _⟩) => !(a v)
  | (v, ⟨6, _⟩) => !(a v)

lemma collapse_lift_AV {n : ℕ} (a : Fin n → Bool) : collapseAV (liftAV a) = a := by
  funext v
  rfl

lemma pfano_lift_AV {n : ℕ} (a : Fin n → Bool) (v : Fin n) : pfanoAV (liftAV a) v := by
  have h := punctured_fano_gadget_has_extension_for_each_orientation (a v)
  simpa [pfanoAV, pfGadget, cNAEAV, cNAEAU, liftAV] using h

lemma pfano_forces_AV {n : ℕ} (b : Fin n × Fin 7 → Bool) (v : Fin n)
    (h : pfanoAV b v) : b (v, 1) = b (v, 0) ∧ b (v, 2) = b (v, 0) := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5⟩
  revert h0 h1 h2 h3 h4 h5
  cases b (v, 0) <;> cases b (v, 1) <;> cases b (v, 2) <;>
    cases b (v, 3) <;> cases b (v, 4) <;> cases b (v, 5) <;>
    cases b (v, 6) <;> decide

theorem groupAV_global_splitter_semantic
    {n k : ℕ} (T : Fin k → Fin 3 → Fin n)
    (hsource : ∃ a : Fin n → Bool, ∀ t : Fin k,
      cNAEAV (a (T t 0)) (a (T t 1)) (a (T t 2)) = true) :
    ∃ b : Fin n × Fin 7 → Bool,
      (∀ v : Fin n, pfanoAV b v) ∧
      (∀ t : Fin k,
        cNAEAV (b (T t 0, 0)) (b (T t 1, 0)) (b (T t 2, 0)) = true) := by
  rcases hsource with ⟨a, ha⟩
  refine ⟨liftAV a, ?_, ?_⟩
  · intro v
    exact pfano_lift_AV a v
  · intro t
    simpa [liftAV] using ha t

theorem groupAV_global_splitter_projection
    {n k : ℕ} (T : Fin k → Fin 3 → Fin n)
    (b : Fin n × Fin 7 → Bool)
    (hg : ∀ v : Fin n, pfanoAV b v)
    (hs : ∀ t : Fin k,
      cNAEAV (b (T t 0, 0)) (b (T t 1, 0)) (b (T t 2, 0)) = true) :
    ∀ t : Fin k,
      cNAEAV ((collapseAV b) (T t 0)) ((collapseAV b) (T t 1))
        ((collapseAV b) (T t 2)) = true := by
  intro t
  exact hs t

theorem groupAV_occurrence_splitter_semantic
    {n k : ℕ} (T : Fin k → Fin 3 → Fin n)
    (occTerm : Fin k → Fin 3 → Fin 3)
    (b : Fin n × Fin 7 → Bool)
    (hg : ∀ v : Fin n, pfanoAV b v)
    (hs : ∀ t : Fin k,
      cNAEAV (b (T t 0, ⟨(occTerm t 0).val, by omega⟩))
        (b (T t 1, ⟨(occTerm t 1).val, by omega⟩))
        (b (T t 2, ⟨(occTerm t 2).val, by omega⟩)) = true) :
    ∀ t : Fin k,
      cNAEAV ((collapseAV b) (T t 0)) ((collapseAV b) (T t 1))
        ((collapseAV b) (T t 2)) = true := by
  intro t
  have hterm : ∀ (v : Fin n) (j : Fin 3),
      b (v, ⟨j.val, by omega⟩) = collapseAV b v := by
    intro v j
    have h := pfano_forces_AV b v (hg v)
    fin_cases j
    · rfl
    · simpa [collapseAV] using h.1
    · simpa [collapseAV] using h.2
  have heq : ∀ (i : Fin 3),
      b (T t i, ⟨(occTerm t i).val, by omega⟩) = collapseAV b (T t i) := by
    intro i
    exact hterm (T t i) (occTerm t i)
  rw [← heq 0, ← heq 1, ← heq 2]
  exact hs t

theorem groupAV_occurrence_splitter_sat_iff
    {n k : ℕ} (T : Fin k → Fin 3 → Fin n)
    (occTerm : Fin k → Fin 3 → Fin 3) :
    (∃ a : Fin n → Bool, ∀ t : Fin k,
      cNAEAV (a (T t 0)) (a (T t 1)) (a (T t 2)) = true) ↔
    (∃ b : Fin n × Fin 7 → Bool,
      (∀ v : Fin n, pfanoAV b v) ∧
      (∀ t : Fin k,
        cNAEAV (b (T t 0, ⟨(occTerm t 0).val, by omega⟩))
          (b (T t 1, ⟨(occTerm t 1).val, by omega⟩))
          (b (T t 2, ⟨(occTerm t 2).val, by omega⟩)) = true)) := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨liftAV a, ?_, ?_⟩
    · intro v
      exact pfano_lift_AV a v
    · intro t
      have hterm : ∀ (v : Fin n) (j : Fin 3),
          liftAV a (v, ⟨j.val, by omega⟩) = a v := by
        intro v j
        fin_cases j <;> rfl
      have h0 := hterm (T t 0) (occTerm t 0)
      have h1 := hterm (T t 1) (occTerm t 1)
      have h2 := hterm (T t 2) (occTerm t 2)
      rw [h0, h1, h2]
      exact ha t
  · rintro ⟨b, hg, hs⟩
    refine ⟨collapseAV b, ?_⟩
    exact groupAV_occurrence_splitter_semantic T occTerm b hg hs

theorem groupAV_source_clause_polynomial_preserved
    {R : Type*} [CommRing R] (x₀ x₁ x₂ y₀ y₁ y₂ : R)
    (h0 : y₀ = x₀) (h1 : y₁ = x₁) (h2 : y₂ = x₂) :
    (1 + y₀ + y₁ + y₂ + y₀ * y₁ + y₁ * y₂ + y₀ * y₂) =
      (1 + x₀ + x₁ + x₂ + x₀ * x₁ + x₁ * x₂ + x₀ * x₂) := by
  rw [h0, h1, h2]

structure AdmissiblePhysicalSpecAV (Machine Lang : Type*) where
  PaidMaster : Machine → Prop
  FiniteAction : Machine → Prop
  FinitePrecision : Machine → Prop
  Causal3D : Machine → Prop
  SolvesPolyPhys : Machine → Lang → Prop
  InClassP : Lang → Prop
  h_replay : ∀ M L, PaidMaster M → FiniteAction M → FinitePrecision M →
    Causal3D M → SolvesPolyPhys M L → InClassP L

theorem groupAV_physical_replay
    {Machine Lang : Type*} (S : AdmissiblePhysicalSpecAV Machine Lang)
    (L : Lang) (h : ∃ M, S.PaidMaster M ∧ S.FiniteAction M ∧
      S.FinitePrecision M ∧ S.Causal3D M ∧ S.SolvesPolyPhys M L) :
    S.InClassP L := by
  rcases h with ⟨M, h1, h2, h3, h4, h5⟩
  exact S.h_replay M L h1 h2 h3 h4 h5

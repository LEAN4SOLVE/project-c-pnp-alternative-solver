import ProjectC

/-!
Formula-level carrier for a semantics-preserving variable map.  This is the
missing bridge between a local splitter gadget and a global clause list: once
the transformed clauses map exactly onto the source clauses and assignments
are related by `collapse`, NAE satisfaction transfers in both directions.
The theorem is independent of the particular punctured-Fano gadget.
-/

def formulaNAE (b₀ b₁ b₂ : Bool) : Bool := (b₀ != b₁) || (b₁ != b₂)

def clauseEval {α : Type*} (a : α → Bool) (c : Fin 3 → α) : Bool :=
  formulaNAE (a (c 0)) (a (c 1)) (a (c 2))

def formulaSat {α : Type*} (clauses : List (Fin 3 → α)) (a : α → Bool) : Prop :=
  ∀ c, c ∈ clauses → clauseEval a c = true

def collapsedClause {α β : Type*} (collapse : β → α) (c : Fin 3 → β) : Fin 3 → α :=
  fun i => collapse (c i)

def liftClause {α β : Type*} (lift : α → β) (c : Fin 3 → α) : Fin 3 → β :=
  fun i => lift (c i)

def liftedFormula {α β : Type*} (lift : α → β) (source : List (Fin 3 → α)) :
    List (Fin 3 → β) :=
  source.map (liftClause lift)

theorem mapped_clause_eval
    {α β : Type*} (collapse : β → α)
    (a : α → Bool) (b : β → Bool)
    (hrel : ∀ v : β, b v = a (collapse v))
    (c : Fin 3 → β) :
    clauseEval b c = clauseEval a (collapsedClause collapse c) := by
  simp only [clauseEval, collapsedClause]
  rw [hrel (c 0), hrel (c 1), hrel (c 2)]

theorem mapped_formula_sat_iff
    {α β : Type*}
    (collapse : β → α)
    (source : List (Fin 3 → α))
    (transformed : List (Fin 3 → β))
    (a : α → Bool) (b : β → Bool)
    (hrel : ∀ v : β, b v = a (collapse v))
    (hforward : ∀ c, c ∈ transformed → collapsedClause collapse c ∈ source)
    (hback : ∀ c, c ∈ source → ∃ d, d ∈ transformed ∧ collapsedClause collapse d = c) :
    formulaSat transformed b ↔ formulaSat source a := by
  constructor
  · intro htrans c hc
    rcases hback c hc with ⟨d, hd, hdc⟩
    have hval := htrans d hd
    rw [mapped_clause_eval collapse a b hrel d, hdc] at hval
    exact hval
  · intro hsource d hd
    have hc := hforward d hd
    have hval := hsource (collapsedClause collapse d) hc
    calc
      clauseEval b d = clauseEval a (collapsedClause collapse d) :=
        mapped_clause_eval collapse a b hrel d
      _ = true := hval

theorem lifted_formula_sat_iff
    {α β : Type*}
    (collapse : β → α) (lift : α → β)
    (source : List (Fin 3 → α))
    (a : α → Bool) (b : β → Bool)
    (hsection : ∀ x : α, collapse (lift x) = x)
    (hrel : ∀ v : β, b v = a (collapse v)) :
    formulaSat (liftedFormula lift source) b ↔ formulaSat source a := by
  apply mapped_formula_sat_iff collapse source (liftedFormula lift source) a b hrel
  · intro c hc
    rcases List.mem_map.mp hc with ⟨d, hd, hdc⟩
    have hcollapse : collapsedClause collapse c = d := by
      rw [← hdc]
      funext i
      exact hsection (d i)
    rw [hcollapse]
    exact hd
  · intro c hc
    refine ⟨liftClause (α := α) (β := β) lift c, ?_, ?_⟩
    · exact List.mem_map.mpr ⟨c, hc, rfl⟩
    · funext i
      exact hsection (c i)

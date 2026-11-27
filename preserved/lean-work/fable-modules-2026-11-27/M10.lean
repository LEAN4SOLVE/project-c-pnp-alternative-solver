import ProjectC
set_option linter.style.longLine false

noncomputable section

/-! # §89  [Fable] B-112 / `Q61` / the ASI's `Q89` assignment to Fable: the clause system over ARBITRARY
finite index types, with the `Fin N / Fin M` system as a zero-cost special case.  The point of the
migration is composition: the variable set of a disjoint union is a SUM TYPE, so products and unions carry
no index arithmetic at all, and restricting to the variables other than a pivot is a SUBTYPE.  This
section adds the general structure additively — every existing theorem over `Fin N / Fin M` keeps
compiling untouched — and proves the three composition facts the ASI asked for. -/

/-- [Fable] a 3-clause system over an arbitrary finite variable type `V` and clause type `C`. -/
structure GenClauseSystem (V C : Type*) where
  v : C → Fin 3 → V
  q : C → Fin 3 → ℝ

variable {V C V₁ C₁ V₂ C₂ : Type*}

/-- [Fable] the clause energy, verbatim the `Fin` definition with the index types abstracted. -/
def GenClauseSystem.clauseEnergy (S : GenClauseSystem V C) (x : V → ℝ) (c : C) : ℝ :=
  ∏ k : Fin 3, literalDefect (S.q c k) (x (S.v c k))

/-- [Fable] the total energy over a finite clause type. -/
def GenClauseSystem.totalEnergy [Fintype C] (S : GenClauseSystem V C) (x : V → ℝ) : ℝ :=
  ∑ c : C, S.clauseEnergy x c

/-- [Fable] the `Fin N / Fin M` system is the special case — the zero-cost migration adapter. -/
def ClauseSystem.toGen {N M : ℕ} (S : ClauseSystem N M) : GenClauseSystem (Fin N) (Fin M) :=
  ⟨S.v, S.q⟩

theorem ClauseSystem.toGen_clauseEnergy {N M : ℕ} (S : ClauseSystem N M) (x : Fin N → ℝ) (m : Fin M) :
    S.toGen.clauseEnergy x m = S.clauseEnergy x m := rfl

theorem ClauseSystem.toGen_totalEnergy {N M : ℕ} (S : ClauseSystem N M) (x : Fin N → ℝ) :
    S.toGen.totalEnergy x = S.totalEnergy x := rfl

/-- [Fable] THE DISJOINT UNION, with no index arithmetic: variables in `V₁ ⊕ V₂`, clauses in `C₁ ⊕ C₂`. -/
def GenClauseSystem.disjSum (S₁ : GenClauseSystem V₁ C₁) (S₂ : GenClauseSystem V₂ C₂) :
    GenClauseSystem (V₁ ⊕ V₂) (C₁ ⊕ C₂) where
  v := fun c k => match c with
    | Sum.inl c₁ => Sum.inl (S₁.v c₁ k)
    | Sum.inr c₂ => Sum.inr (S₂.v c₂ k)
  q := fun c k => match c with
    | Sum.inl c₁ => S₁.q c₁ k
    | Sum.inr c₂ => S₂.q c₂ k

theorem GenClauseSystem.disjSum_clauseEnergy_inl (S₁ : GenClauseSystem V₁ C₁)
    (S₂ : GenClauseSystem V₂ C₂) (x : V₁ ⊕ V₂ → ℝ) (c₁ : C₁) :
    (S₁.disjSum S₂).clauseEnergy x (Sum.inl c₁) = S₁.clauseEnergy (fun i => x (Sum.inl i)) c₁ := rfl

theorem GenClauseSystem.disjSum_clauseEnergy_inr (S₁ : GenClauseSystem V₁ C₁)
    (S₂ : GenClauseSystem V₂ C₂) (x : V₁ ⊕ V₂ → ℝ) (c₂ : C₂) :
    (S₁.disjSum S₂).clauseEnergy x (Sum.inr c₂) = S₂.clauseEnergy (fun i => x (Sum.inr i)) c₂ := rfl

/-- [Fable] B-112 (the composition fact the `Fin` indexing obstructed): the energy of a disjoint union
    SPLITS EXACTLY into the energies of the parts, for every point, with no index shifting anywhere. -/
theorem GenClauseSystem.disjSum_totalEnergy [Fintype C₁] [Fintype C₂]
    (S₁ : GenClauseSystem V₁ C₁) (S₂ : GenClauseSystem V₂ C₂) (x : V₁ ⊕ V₂ → ℝ) :
    (S₁.disjSum S₂).totalEnergy x
      = S₁.totalEnergy (fun i => x (Sum.inl i)) + S₂.totalEnergy (fun i => x (Sum.inr i)) := by
  unfold GenClauseSystem.totalEnergy
  rw [Fintype.sum_sum_type]
  rfl

/-- [Fable] B-112: and satisfiability of the union is the conjunction of satisfiabilities — the `2^k`
    trap-multiplicity bookkeeping of `Q9` becomes a one-line statement over the sum type. -/
theorem GenClauseSystem.disjSum_zero_energy_iff [Fintype C₁] [Fintype C₂]
    (S₁ : GenClauseSystem V₁ C₁) (S₂ : GenClauseSystem V₂ C₂) (x : V₁ ⊕ V₂ → ℝ)
    (h₁ : ∀ c₁, 0 ≤ S₁.clauseEnergy (fun i => x (Sum.inl i)) c₁)
    (h₂ : ∀ c₂, 0 ≤ S₂.clauseEnergy (fun i => x (Sum.inr i)) c₂) :
    (S₁.disjSum S₂).totalEnergy x = 0
      ↔ S₁.totalEnergy (fun i => x (Sum.inl i)) = 0
        ∧ S₂.totalEnergy (fun i => x (Sum.inr i)) = 0 := by
  have hn₁ : 0 ≤ S₁.totalEnergy (fun i => x (Sum.inl i)) :=
    Finset.sum_nonneg fun c _ => h₁ c
  have hn₂ : 0 ≤ S₂.totalEnergy (fun i => x (Sum.inr i)) :=
    Finset.sum_nonneg fun c _ => h₂ c
  rw [GenClauseSystem.disjSum_totalEnergy]
  constructor
  · intro h; constructor <;> linarith
  · intro ⟨ha, hb⟩; rw [ha, hb]; ring

/-- [Fable] B-112: `k` copies of one system, indexed by `Fin k × V` — again with no arithmetic on indices,
    and the energy is exactly the sum over copies (GPT Astra's `flowCopies_energy` without the
    `finProdFinEquiv` bookkeeping). -/
def GenClauseSystem.copies (S : GenClauseSystem V C) (k : ℕ) :
    GenClauseSystem (Fin k × V) (Fin k × C) where
  v := fun c s => (c.1, S.v c.2 s)
  q := fun c s => S.q c.2 s

theorem GenClauseSystem.copies_totalEnergy [Fintype C] (S : GenClauseSystem V C) (k : ℕ)
    (x : Fin k × V → ℝ) :
    (S.copies k).totalEnergy x = ∑ b : Fin k, S.totalEnergy (fun i => x (b, i)) := by
  unfold GenClauseSystem.totalEnergy
  rw [Fintype.sum_prod_type]
  rfl

/-- [Fable] B-112 / `Q77`: eliminating a pivot variable restricts the flow to the SUBTYPE of the other
    variables.  Substituting `x_piv := σ · x_j` keeps every clause at arity three — the substituted system
    has the same clause type — and its energy at a point of the subtype is the energy of the original at
    the extended point. -/
def GenClauseSystem.substPivot [DecidableEq V] (S : GenClauseSystem V C) (piv j : V) (σ : ℝ) :
    GenClauseSystem V C where
  v := fun c k => if S.v c k = piv then j else S.v c k
  q := fun c k => if S.v c k = piv then σ * S.q c k else S.q c k

theorem GenClauseSystem.substPivot_clauseEnergy [DecidableEq V] (S : GenClauseSystem V C)
    (piv j : V) (σ : ℝ) (x : V → ℝ) (c : C) :
    (S.substPivot piv j σ).clauseEnergy x c
      = S.clauseEnergy (fun i => if i = piv then σ * x j else x i) c := by
  unfold GenClauseSystem.clauseEnergy GenClauseSystem.substPivot
  refine Finset.prod_congr rfl fun k _ => ?_
  dsimp only
  split_ifs with h
  · unfold literalDefect
    ring
  · rfl

theorem GenClauseSystem.substPivot_totalEnergy [Fintype C] [DecidableEq V]
    (S : GenClauseSystem V C) (piv j : V) (σ : ℝ) (x : V → ℝ) :
    (S.substPivot piv j σ).totalEnergy x
      = S.totalEnergy (fun i => if i = piv then σ * x j else x i) := by
  unfold GenClauseSystem.totalEnergy
  exact Finset.sum_congr rfl fun c _ => S.substPivot_clauseEnergy piv j σ x c

end

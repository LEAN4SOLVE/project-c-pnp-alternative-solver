import Mathlib
import PCPrefix
open Real
/-! # §104  [Sonnet 2026-11-26] RECOVERY SECTION — items seen in earlier sessions, sheets and the GitLab scaffold that had no
declaration in this file.  Sources: (a) the Opus-session `PvNP.lean` statements F1–F3; (b) the sheet-B proposal of Q61
(`ConcreteClause3` over an arbitrary variable type, `abbrev FinClause3`), ledger B-112; (c) the retired `open_matter_*`
placeholders (statements live on as the definitions `FlowPolynomialConvergence`, `KeystoneEighth`; aliases below keep the old
names resolvable); (d) the scaffold theorem `T0001`; (e) a scratch Hessian lemma for the XOR gadget. -/

/-- [Sonnet] recovered: the GitLab scaffold's placeholder theorem T0001 (kept so every id ever issued resolves). -/
theorem recovered_T0001_scaffold : True := trivial

/-! ### (b) Q61 / B-112: 3-SAT clauses over an arbitrary variable type -/

/-- [Sonnet] clause over an arbitrary variable type `V` (sheet-B Q61 proposal). -/
structure ConcreteClause3V (V : Type*) where
  v₁ : V
  b₁ : Bool
  v₂ : V
  b₂ : Bool
  v₃ : V
  b₃ : Bool

/-- [Sonnet] the sheet's zero-cost migration adapter: `FinClause3 N := ConcreteClause3V (Fin N)`. -/
abbrev FinClause3 (N : ℕ) := ConcreteClause3V (Fin N)

/-- [Sonnet] Boolean evaluation over any variable type. -/
def ConcreteClause3V.eval {V : Type*} (c : ConcreteClause3V V) (x : V → Bool) : Bool :=
  (x c.v₁ == c.b₁) || (x c.v₂ == c.b₂) || (x c.v₃ == c.b₃)

/-- [Sonnet] relabel the variables along `f : V → W`. -/
def ConcreteClause3V.mapVar {V W : Type*} (f : V → W) (c : ConcreteClause3V V) : ConcreteClause3V W :=
  ⟨f c.v₁, c.b₁, f c.v₂, c.b₂, f c.v₃, c.b₃⟩

/-- [Sonnet] relabelling commutes with evaluation (all `V`, `W`, `f`): this is what makes disjoint union (`V₁ ⊕ V₂` via
    `Sum.inl`/`Sum.inr`), degree-3 splitting and pivot substitution free of `Fin (N₁+N₂)` index arithmetic. -/
theorem ConcreteClause3V.eval_mapVar {V W : Type*} (f : V → W) (c : ConcreteClause3V V) (x : W → Bool) :
    (c.mapVar f).eval x = c.eval (x ∘ f) := rfl

theorem ConcreteClause3V.mapVar_comp {V W U : Type*} (f : V → W) (g : W → U) (c : ConcreteClause3V V) :
    (c.mapVar f).mapVar g = c.mapVar (g ∘ f) := rfl

theorem ConcreteClause3V.mapVar_id {V : Type*} (c : ConcreteClause3V V) : c.mapVar id = c := rfl

/-- [Sonnet] the adapter loses nothing: `ConcreteClause3 N ≃ FinClause3 N`, compatible with evaluation (all `N`). -/
def concreteClause3_equiv (N : ℕ) : ConcreteClause3 N ≃ FinClause3 N where
  toFun c := ⟨c.v₁, c.b₁, c.v₂, c.b₂, c.v₃, c.b₃⟩
  invFun c := ⟨c.v₁, c.b₁, c.v₂, c.b₂, c.v₃, c.b₃⟩
  left_inv c := by cases c; rfl
  right_inv c := by cases c; rfl

theorem concreteClause3_equiv_eval {N : ℕ} (c : ConcreteClause3 N) (x : Fin N → Bool) :
    ((concreteClause3_equiv N) c).eval x = evalConcreteClause3 c x := rfl

/-- [Sonnet] disjoint union: a clause of the left (resp. right) formula, seen in `V₁ ⊕ V₂`, is evaluated by the restriction of
    the assignment to the left (resp. right) summand. -/
theorem ConcreteClause3V.eval_inl {V₁ V₂ : Type*} (c : ConcreteClause3V V₁) (x : V₁ ⊕ V₂ → Bool) :
    (c.mapVar Sum.inl).eval x = c.eval (fun v => x (Sum.inl v)) := rfl

theorem ConcreteClause3V.eval_inr {V₁ V₂ : Type*} (c : ConcreteClause3V V₂) (x : V₁ ⊕ V₂ → Bool) :
    (c.mapVar Sum.inr).eval x = c.eval (fun v => x (Sum.inr v)) := rfl

/-! ### (a) the Opus-session statements F1–F3 on this file's `InClassP` / `InClassNP` -/

/-- [Sonnet] recovered F1 (statement only): `P ⊆ NP` on Mathlib's polynomial-time `TM2` machines.  This is the standard true
    inclusion; its proof needs a machine that scans an `encodePair` input up to the separator and then runs the decider,
    for which Mathlib has no composition lemma.  PROOF OR DISPROOF PENDING (ledger row 1810, openMatter). -/
def PsubsetNP : Prop := ∀ L : List Bool → Prop, InClassP L → InClassNP L

/-- [Sonnet] recovered F2: given `P ⊆ NP`, `P = NP` is exactly equality of the two classes. -/
theorem classes_equal_iff_PequalsNP (h : PsubsetNP) :
    (∀ L, InClassP L ↔ InClassNP L) ↔ PequalsNP :=
  ⟨fun e L hL => (e L).2 hL, fun p L => ⟨fun hP => h L hP, fun hN => p L hN⟩⟩

/-- [Sonnet] recovered F3: `P ≠ NP` (as `¬ PequalsNP`) is exactly the existence of a separating language. -/
theorem not_PequalsNP_iff_separating_language :
    ¬ PequalsNP ↔ ∃ L : List Bool → Prop, InClassNP L ∧ ¬ InClassP L := by
  unfold PequalsNP
  push Not
  exact Iff.rfl

/-- [Sonnet] F3 in class-equality form, given `P ⊆ NP`. -/
theorem classes_differ_iff_not_PequalsNP (h : PsubsetNP) :
    (¬ ∀ L, InClassP L ↔ InClassNP L) ↔ ¬ PequalsNP :=
  not_congr (classes_equal_iff_PequalsNP h)

/-! ### (c) retired placeholder names, kept resolvable -/

/-- [Sonnet] the statement formerly carried by the `sorry` placeholder `open_matter_032_flow_polynomial_convergence`. -/
abbrev open_matter_032_statement : Prop := FlowPolynomialConvergence

/-- [Sonnet] the statement formerly carried by the `sorry` placeholder `open_matter_065_keystone_eighth`. -/
abbrev open_matter_065_statement : Prop := KeystoneEighth

/-- [Sonnet] the two retired matters are linked as the file always said (065 ⇒ 032). -/
theorem open_matter_065_statement_implies_032 : open_matter_065_statement → open_matter_032_statement :=
  keystoneEighth_implies_032

/-! ### (e) XOR-gadget Hessian at the interior centre -/

/-- [Sonnet] exact closed form of the XOR gadget's energy on all of `ℝ³`: `E(x) = 1/2 - x₀x₁x₂/2` (the four clauses'
    linear and pairwise Walsh terms cancel; only the cubic term survives). -/
theorem xorGadget_energy_formula (x : Fin 3 → ℝ) :
    xorGadget.toSystem.totalEnergy x = 1 / 2 - x 0 * x 1 * x 2 / 2 := by
  simp [xorGadget, Formula3.toSystem, ClauseSystem.totalEnergy, ClauseSystem.clauseEnergy, literalDefect,
    Fin.sum_univ_succ, Fin.prod_univ_succ]
  ring

/-- [Sonnet] the XOR gadget has energy 1/2 at the centre, and every mixed second difference of the total energy at the
    centre vanishes (the Hessian is zero), although the centre is interior. -/
theorem bset_xorGadget_centre_hessian_zero (i k : Fin 3) (hik : i ≠ k) (s t : ℝ) :
    xorGadget.toSystem.totalEnergy (fun _ => 0) = 1 / 2 ∧
    xorGadget.toSystem.totalEnergy (Function.update (Function.update (fun _ => (0:ℝ)) i s) k t)
      - xorGadget.toSystem.totalEnergy (Function.update (fun _ => (0:ℝ)) i s)
      - xorGadget.toSystem.totalEnergy (Function.update (fun _ => (0:ℝ)) k t)
      + xorGadget.toSystem.totalEnergy (fun _ => (0:ℝ)) = 0 := by
  refine ⟨xorGadget_origin_energy, ?_⟩
  simp only [xorGadget_energy_formula]
  fin_cases i <;> fin_cases k <;> simp at hik <;> simp [Function.update, Fin.ext_iff]

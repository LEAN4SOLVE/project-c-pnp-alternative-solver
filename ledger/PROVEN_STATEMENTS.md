# PROVEN STATEMENTS — numbered, proofs omitted

Generated 2026-11-25T00:40:00Z by Sonnet (`tools/gen_registry.py`) from `lean/ProjectC.lean`. Internal ids are STABLE (`ledger/REGISTRY.tsv`): a number is assigned once and never changes.
**174 theorems PROVED (compiled, axiom-audited), 1 OPEN (`sorry`, named `open_matter_*`).**

Part A lists every definition verbatim; Part B lists each theorem statement with its proof omitted. Only entries tagged PROVED are established mathematical truths; OPEN entries are pending MATTERS (neither judged true nor false).

## Part A — definitions

```lean
/-- Status of a MATTER (vocabulary revised by Fable 2026-11-24; replaces Sonnet's 12-value list). -/
inductive ClaimStatus
  | proved            -- the matter, as encoded, is proved in Lean in this file
  | provedRefined     -- the conclusion is proved in a refined form; the literal wording has a Lean counterexample (both named)
  | refuted           -- the opposite of the matter is proved in Lean in this file (theorem named)
  | partlyProved      -- named components are proved in Lean; the remainder is OPEN (pending, not judged)
  | definitionEncoded -- a definition / setting, encoded in Lean; its stated properties proved where named
  | openMatter        -- no Lean proof yet of the matter or of its opposite (pending, not judged)
  | receipt           -- an execution record (compile / run in the container), not a Lean proposition
  deriving DecidableEq, Repr
```

```lean
/-- One ledger row.  `id` = CLAIM number (1–40); 101+ = unlabeled sheet assertions;
    201–212 = the twelve sheet theorems; 301+ = the Rust deliverable. -/
structure LedgerEntry where
  id : Nat
  status : ClaimStatus
  lean : List Lean.Name
  note : String
```

```lean
/-- literal defect `d = (1 - q x)/2`: `0` iff the literal is satisfied (`q x = 1`). -/
def literalDefect (q x : ℝ) : ℝ := (1 - q * x) / 2
```

```lean
/-- CLAIM 012, smooth product form `C̃_m`. -/
def clauseEnergyProd (q₁ x₁ q₂ x₂ q₃ x₃ : ℝ) : ℝ :=
  literalDefect q₁ x₁ * literalDefect q₂ x₂ * literalDefect q₃ x₃
```

```lean
/-- CLAIM 012, min form `C_m`. -/
def clauseEnergyMin (q₁ x₁ q₂ x₂ q₃ x₃ : ℝ) : ℝ :=
  min (min (literalDefect q₁ x₁) (literalDefect q₂ x₂)) (literalDefect q₃ x₃)
```

```lean
/-- polarity `q ∈ {-1, +1}` -/
def IsPolarity (q : ℝ) : Prop := q = 1 ∨ q = -1
```

```lean
/-- spin value in the closed box `[-1, 1]` -/
def InBox (x : ℝ) : Prop := -1 ≤ x ∧ x ≤ 1
```

```lean
/-- CLAIM 016, primal force of ONE clause on its first variable
    `(1/2) a q₁ d₂ d₃` (the sheet's formula, memory weight `a`). -/
def forceOnFirst (a q₁ q₂ x₂ q₃ x₃ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * a * q₁ * literalDefect q₂ x₂ * literalDefect q₃ x₃
```

```lean
/-- CLAIM 016 / 029: exponential memory law `ȧ = γ a (C - δ)`. -/
def memExp (γ δ C a : ℝ) : ℝ := γ * a * (C - δ)
```

```lean
/-- CLAIM 030: bounded memory law `ȧ = γ (C - δ (a - 1))`. -/
def memBounded (γ δ C a : ℝ) : ℝ := γ * (C - δ * (a - 1))
```

```lean
/-- CLAIM 002: universal dual-base logarithm, written with named bases only:
    `L_{b,c}(X) = log_e(c) · log_c(b) · log_b(X)`  (`log_e(c)` is the sheet's `(ln c)`,
    `log_c(b)` is its scaling `S(b,c) = (ln b)/(ln c)`). -/
def Lbc (b c X : ℝ) : ℝ :=
  Real.logb (Real.exp 1) c * Real.logb c b * Real.logb b X
```

```lean
/-- CLAIM 011: a 3-SAT clause system over `N` spin variables and `M` clauses
    (variable index and real polarity for each of the 3 literal slots). -/
structure ClauseSystem (N M : ℕ) where
  v : Fin M → Fin 3 → Fin N
  q : Fin M → Fin 3 → ℝ
```

```lean
/-- clause violation energy of clause `m` (product form). -/
def ClauseSystem.clauseEnergy {N M : ℕ} (S : ClauseSystem N M) (x : Fin N → ℝ) (m : Fin M) : ℝ :=
  ∏ k : Fin 3, literalDefect (S.q m k) (x (S.v m k))
```

```lean
/-- total energy `Σ_m C̃_m(x)`. -/
def ClauseSystem.totalEnergy {N M : ℕ} (S : ClauseSystem N M) (x : Fin N → ℝ) : ℝ :=
  ∑ m : Fin M, S.clauseEnergy x m
```

```lean
/-- clause `m` is satisfied at `x`: some literal has `q x = 1`. -/
def ClauseSystem.ClauseSat {N M : ℕ} (S : ClauseSystem N M) (x : Fin N → ℝ) (m : Fin M) : Prop :=
  ∃ k : Fin 3, S.q m k * x (S.v m k) = 1
```

```lean
/-- all polarities are ±1. -/
def ClauseSystem.WellFormed {N M : ℕ} (S : ClauseSystem N M) : Prop :=
  ∀ m k, IsPolarity (S.q m k)
```

```lean
/-- `x` is a Boolean vertex `{-1,+1}^N`. -/
def IsBoolVertex {N : ℕ} (x : Fin N → ℝ) : Prop := ∀ i, x i = 1 ∨ x i = -1
```

```lean
/-- a Boolean CNF over `n` variables, `m` clauses of width 3 (used for CLAIM 033). -/
structure Cnf (n m : ℕ) where
  v : Fin m → Fin 3 → Fin n
  neg : Fin m → Fin 3 → Bool
```

```lean
/-- assignment `a` satisfies the CNF: every clause has a true literal. -/
def Cnf.Sat {n m : ℕ} (φ : Cnf n m) (a : Fin n → Bool) : Prop :=
  ∀ j : Fin m, ∃ k : Fin 3, a (φ.v j k) = !(φ.neg j k)
```

```lean
def Cnf.Satisfiable {n m : ℕ} (φ : Cnf n m) : Prop := ∃ a, φ.Sat a
```

```lean
/-- one SWAR clause evaluation: lane `i` of the result is 1 iff all three literals are 0 in lane `i`
    (clause UNSAT in trajectory `i`). -/
def swarClauseUnsat (l₀ l₁ l₂ : BitVec 64) : BitVec 64 := ~~~(l₀ ||| l₁ ||| l₂)
```

```lean
/-- [Fable] Energy `Σ_m C̃_m` of the SATISFIABLE 7-clause instance
    `(x₁∨x₂∨x₃) ∧ (¬x₁∨x₂∨x₃)² ∧ (x₁∨¬x₂∨x₃)² ∧ (x₁∨x₂∨¬x₃)²` (superscript = clause listed twice). -/
def trapEnergy (x₁ x₂ x₃ : ℝ) : ℝ :=
  clauseEnergyProd 1 x₁ 1 x₂ 1 x₃
    + 2 * clauseEnergyProd (-1) x₁ 1 x₂ 1 x₃
    + 2 * clauseEnergyProd 1 x₁ (-1) x₂ 1 x₃
    + 2 * clauseEnergyProd 1 x₁ 1 x₂ (-1) x₃
```

```lean
/-- [Fable] product of the two OTHER literal defects of clause `m` (slots `k+1`, `k+2` in `Fin 3`). -/
def ClauseSystem.slotCofactor {N M : ℕ} (S : ClauseSystem N M) (x : Fin N → ℝ) (m : Fin M)
    (k : Fin 3) : ℝ :=
  literalDefect (S.q m (k + 1)) (x (S.v m (k + 1))) * literalDefect (S.q m (k + 2)) (x (S.v m (k + 2)))
```

```lean
/-- [Fable] CLAIM 016, the primal vector field for a whole system:
    `F_i(x,a) = Σ_m a_m Σ_{slots k of m on variable i} (q_{m,k}/2)·(product of the other two defects)`. -/
def ClauseSystem.force {N M : ℕ} (S : ClauseSystem N M) (a : Fin M → ℝ) (x : Fin N → ℝ)
    (i : Fin N) : ℝ :=
  ∑ m, a m * ∑ k : Fin 3, if S.v m k = i then S.q m k / 2 * S.slotCofactor x m k else 0
```

```lean
/-- [Fable] the Boolean decoding of a point of the box: spin `+1` iff the coordinate is positive. -/
def signVertex {N : ℕ} (x : Fin N → ℝ) : Fin N → ℝ := fun i => if 0 < x i then 1 else -1
```

```lean
instance Cnf.decidableSat {n m : ℕ} (φ : Cnf n m) : DecidablePred φ.Sat := fun a => by
  unfold Cnf.Sat; infer_instance
```

```lean
/-- [Fable] satisfiability of a width-3 CNF is decidable (by search over the `2^n` assignments). -/
instance Cnf.decidableSatisfiable {n m : ℕ} (φ : Cnf n m) : Decidable φ.Satisfiable := by
  unfold Cnf.Satisfiable; infer_instance
```

```lean
/-- [Fable] greedy witness construction from a decision oracle on prefixes: `k` oracle calls. -/
def selfReduce (O : List Bool → Bool) : ℕ → List Bool → List Bool
  | 0, p => p
  | k + 1, p => if O (p ++ [true]) then selfReduce O k (p ++ [true]) else selfReduce O k (p ++ [false])
```

```lean
/-- [Fable] a width-3 clause: three variable indices and three negation flags. -/
abbrev Clause3 (n : ℕ) := (Fin 3 → Fin n) × (Fin 3 → Bool)
```

```lean
/-- [Fable] the clause holds under assignment `a`: some literal is true. -/
def Clause3.holds {n : ℕ} (c : Clause3 n) (a : Fin n → Bool) : Prop := ∃ k, a (c.1 k) = !(c.2 k)
```

```lean
instance {n : ℕ} (c : Clause3 n) (a : Fin n → Bool) : Decidable (c.holds a) := by
  unfold Clause3.holds; infer_instance
```

```lean
/-- [Fable] a formula with `m` clauses over `n` variables. -/
abbrev Formula3 (n m : ℕ) := Fin m → Clause3 n
```

```lean
def Formula3.satBy {n m : ℕ} (F : Formula3 n m) (a : Fin n → Bool) : Prop := ∀ j, (F j).holds a
```

```lean
instance {n m : ℕ} (F : Formula3 n m) (a : Fin n → Bool) : Decidable (F.satBy a) := by
  unfold Formula3.satBy; infer_instance
```

```lean
def Formula3.satisfiable {n m : ℕ} (F : Formula3 n m) : Prop := ∃ a, F.satBy a
```

```lean
instance {n m : ℕ} (F : Formula3 n m) : Decidable F.satisfiable := by
  unfold Formula3.satisfiable; infer_instance
```

```lean
/-- [Fable] Rust: `x_phase[i] = (x_phase[i] + x_vel[i]).clamp(-Q_ONE, Q_ONE)` with `Q_ONE = 1024`. -/
def rustPhaseUpdate (x v : ℤ) : ℤ := max (-1024) (min 1024 (x + v))
```

```lean
/-- [Fable] Rust: `a_mem[m] = (am + incr).clamp(A_MIN, A_MAX)` with `A_MIN = 256`, `A_MAX = 16384`. -/
def rustMemInflate (am incr : ℤ) : ℤ := max 256 (min 16384 (am + incr))
```

```lean
/-- [Fable] Rust: `a_mem[m] = (a_mem[m] - 16).max(A_MIN)`. -/
def rustMemRelax (am : ℤ) : ℤ := max (am - 16) 256
```

```lean
/-- [Fable] accumulate the per-lane UNSAT mask of a whole clause list (Rust `any_unsat_lane |= !clause_sat`). -/
def swarFormulaUnsat (cs : List (BitVec 64 × BitVec 64 × BitVec 64)) : BitVec 64 :=
  cs.foldl (fun acc c => acc ||| swarClauseUnsat c.1 c.2.1 c.2.2) 0
```

```lean
/-- [Fable] CLAIM 007 / XOR-SAT: if `A x = b` over GF(2) has a solution, its solutions are in bijection
    with the kernel of `A` (translate by a fixed solution). -/
def xorsatSolutionsEquivKernel {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) (b : Fin m → ZMod 2)
    (x₀ : Fin n → ZMod 2) (h₀ : A.mulVec x₀ = b) :
    {x : Fin n → ZMod 2 // A.mulVec x = b} ≃ {x : Fin n → ZMod 2 // A.mulVec x = 0} :=
  Equiv.subtypeEquiv (Equiv.addRight (-x₀)) (fun x => by
    simp only [Equiv.coe_addRight, Matrix.mulVec_add, Matrix.mulVec_neg, h₀]
    constructor
    · intro h; rw [h]; simp
    · intro h; exact (add_neg_eq_zero.1 h))
```

```lean
/-- [Fable] CLAIMS 026/027 (Conditions C1, C2) as a Lean predicate: `f` is polynomially bounded. -/
def PolyBounded (f : ℕ → ℕ) : Prop := ∃ c : ℕ, ∀ N, 2 ≤ N → f N ≤ N ^ c
```

```lean
/-- [Fable] CLAIM 011: the spin system of a Boolean width-3 formula (`q = -1` for a negated literal). -/
def Formula3.toSystem {n m : ℕ} (F : Formula3 n m) : ClauseSystem n m where
  v := fun j k => (F j).1 k
  q := fun j k => if (F j).2 k then -1 else 1
```

```lean
/-- [Fable] spin encoding of a Boolean assignment: `true ↦ +1`, `false ↦ -1`. -/
def spinOf {n : ℕ} (a : Fin n → Bool) : Fin n → ℝ := fun i => if a i then 1 else -1
```

```lean
/-- [Sonnet] every clause reads three DISTINCT variables. -/
def ClauseSystem.Distinct {N M : ℕ} (S : ClauseSystem N M) : Prop := ∀ m, Function.Injective (S.v m)
```

```lean
/-- [Sonnet] the formula-level shape of Fable's distinct clauses. -/
def Formula3.Distinct {n m : ℕ} (F : Formula3 n m) : Prop := ∀ j, Function.Injective (F j).1
```

```lean
/-- [Sonnet] projection onto `[-1,1]`. -/
def clampBox (t : ℝ) : ℝ := max (-1) (min 1 t)
```

```lean
/-- [Sonnet] one clamped Euler step of the force flow with memory weights `a` and step `h`. -/
def ClauseSystem.flowStep {N M : ℕ} (S : ClauseSystem N M) (h : ℝ) (a : Fin M → ℝ) (x : Fin N → ℝ) :
    Fin N → ℝ := fun i => clampBox (x i + h * S.force a x i)
```

```lean
/-- [Sonnet] the coupled state `(x, a)` started from `x₀` with unit memory: clamped Euler on `x`,
    forward Euler on the BOUNDED memory law (CLAIM 030). -/
def ClauseSystem.flowStateFrom {N M : ℕ} (S : ClauseSystem N M) (γ δ h : ℝ) (x₀ : Fin N → ℝ) :
    ℕ → (Fin N → ℝ) × (Fin M → ℝ)
  | 0 => (x₀, fun _ => 1)
  | T + 1 =>
    let s := S.flowStateFrom γ δ h x₀ T
    (S.flowStep h s.2 s.1, fun m => s.2 m + h * memBounded γ δ (S.clauseEnergy s.1 m) (s.2 m))
```

```lean
/-- [Sonnet] the flow started at the origin (the SYMMETRIC start). -/
def ClauseSystem.flowState {N M : ℕ} (S : ClauseSystem N M) (γ δ h : ℝ) : ℕ → (Fin N → ℝ) × (Fin M → ℝ) :=
  S.flowStateFrom γ δ h (fun _ => 0)
```

```lean
/-- [Sonnet] the origin-start version of the sheet's central conjecture, as FIRST encoded by Sonnet.
    It is REFUTED below (`flow_origin_start_conjecture_false`): see EUREKA 28.16. -/
def FlowFromOriginPolynomialConvergence : Prop :=
  ∃ γ δ h : ℝ, 0 < γ ∧ 0 < δ ∧ 0 < h ∧ h * γ * δ ≤ 1 ∧ ∃ c k : ℕ, ∀ n m (F : Formula3 n m),
    F.Distinct → F.satisfiable →
      ∃ T : ℕ, T ≤ c * (n + m) ^ k + c ∧ F.toSystem.totalEnergy (F.toSystem.flowState γ δ h T).1 < 1
```

```lean
/-- [Sonnet] OPEN MATTER 032 (the sheet's central conjecture, stated so that the symmetric-start obstruction of
    EUREKA 28.16 is excluded; PROOF OR DISPROOF PENDING): there are admissible parameters and a polynomial
    `c·(n+m)^k + c` such that for EVERY satisfiable distinct 3-CNF at least HALF (by Lebesgue measure) of the
    starting points in the box drive the energy below `1` within that many steps. -/
def FlowPolynomialConvergence : Prop :=
  ∃ γ δ h : ℝ, 0 < γ ∧ 0 < δ ∧ 0 < h ∧ h * γ * δ ≤ 1 ∧ ∃ c k : ℕ, ∀ n m (F : Formula3 n m),
    F.Distinct → F.satisfiable →
      ENNReal.ofReal ((2 : ℝ) ^ n / 2) ≤ MeasureTheory.volume
        {x₀ : Fin n → ℝ | (∀ i, InBox (x₀ i)) ∧ ∃ T : ℕ, T ≤ c * (n + m) ^ k + c ∧
          F.toSystem.totalEnergy (F.toSystem.flowStateFrom γ δ h x₀ T).1 < 1}
```

```lean
/-- [Sonnet] every variable occurs with total polarity zero (equally often positive and negative, signed). -/
def ClauseSystem.Balanced {N M : ℕ} (S : ClauseSystem N M) : Prop :=
  ∀ i : Fin N, ∑ m : Fin M, ∑ k : Fin 3, (if S.v m k = i then S.q m k else 0) = 0
```

```lean
/-- [Sonnet] an explicit satisfiable, distinct, balanced 3-CNF on 6 variables with 8 clauses. -/
def balancedF : Formula3 6 8 := ![
  (![0, 5, 1], ![false, true, true]), (![0, 5, 2], ![true, true, false]),
  (![1, 0, 2], ![false, true, true]), (![5, 3, 0], ![false, false, false]),
  (![0, 2, 4], ![false, true, true]), (![1, 3, 5], ![true, true, false]),
  (![4, 1, 5], ![false, false, false]), (![5, 2, 0], ![true, false, true])]
```

```lean
/-- [Sonnet] the lookup bit of a ternary-logic instruction (AVX-512 `vpternlog`-style) on three bits. -/
def ternlogBit (imm : BitVec 8) (a b c : Bool) : Bool := imm.getLsbD (a.toNat * 4 + b.toNat * 2 + c.toNat)
```

```lean
/-- [Sonnet] the 8-bit immediate that detects "clause with negation flags `n₁ n₂ n₃` is VIOLATED". -/
def clauseImm (n₁ n₂ n₃ : Bool) : BitVec 8 := BitVec.ofNat 8 (2 ^ (n₁.toNat * 4 + n₂.toNat * 2 + n₃.toNat))
```

```lean
/-- The complete ledger: all 40 CLAIM ids, the unlabeled assertions (101–113), the 12 sheet theorems
    (201–212) and the Rust deliverable (301–304).  Names in `lean` are resolved at compile time. -/
def claimLedger : List LedgerEntry := [
  -- ===== CLAIMS 001–040 (labeled in the sheet) =====
  ⟨1, proved, [``claim005_time_rescaling, ``claim005_convergence_time_scales_inversely, ``claim005_time_times_stiffness_invariant,
    ``projectC_thm6_beyond_tm_to_standard_tm_polynomial_simulation_bound],
    "Proved: continuous time and step count are different resources. Any flow can be run c times faster (time T/c) while time x stiffness is invariant; discrete step counts compose polynomially (thm6)."⟩,
  ⟨2, proved, [``Lbc, ``Lbc_eq_logb_e, ``claim038_effective_degree_is_logb_N],
    "Proved: L_{b,c}(X) = log_e(X) for all admissible bases b, c (base invariance), and L_{b,c}(T)/L_{b,c}(N) = log_N(T)."⟩,
  ⟨3, definitionEncoded, [``PolyBounded, ``projectC_thm10_cook_levin_np_complete_polynomial_closure, ``thm10_polynomial_bounds_compose],
    "Universe I. Encoded so far: polynomial boundedness of step counts and its closure laws. OPEN: instantiate the Turing-machine model itself from Mathlib.Computability and define P, NP on it."⟩,
  ⟨4, definitionEncoded, [``ClauseSystem.force, ``memExp, ``memBounded, ``swarFormulaUnsat, ``claim005_time_rescaling],
    "Universe II. Encoded: the continuous-time vector field (force + both memory laws) for all N, M, and the SWAR word model. OPEN: a formal cost measure and complexity class for Universe II."⟩,
  ⟨5, partlyProved, [``claim005_time_times_stiffness_invariant, ``claim028_euler_global_error_bound,
    ``claim028_polynomial_amplification_when_LT_logarithmic, ``claim031_primal_field_jointly_lipschitz,
    ``projectC_thm6_beyond_tm_to_standard_tm_polynomial_simulation_bound, ``claim028_step_exponent],
    "Proved: the boundary quantity is L*T (time x stiffness, rescaling-invariant); Euler error amplification is at most e^{LT}; it is polynomial when L*T <= c*log_e(N); polynomial step counts give polynomial TM cost. OPEN: whether B(N), kappa(N) are polynomial or exponential at the transition density."⟩,
  ⟨6, openMatter, [],
    "OPEN: the four barrier theorems (relativization, natural proofs, algebrization, GCT) and the two proof paths are not yet formalised here; no Lean proof either way."⟩,
  ⟨7, partlyProved, [``claim007_xorsat_solutions_closed_under_triple_sum, ``claim007_3sat_solutions_not_closed_under_triple_sum,
    ``claim007_xorsat_solution_count_is_power_of_two, ``claim007_single_3sat_clause_has_seven_solutions, ``xorsatSolutionsEquivKernel],
    "Proved (all sizes): XOR-SAT solution sets are affine over GF(2) with exactly 2^d solutions; 3-SAT solution sets are not affine (explicit clause, 7 solutions). OPEN: NP-completeness of 3-SAT / Subset-Sum in Lean, and optimality of the basis."⟩,
  ⟨8, partlyProved, [``claim028_euler_global_error_bound, ``claim030_euler_orbit_bounded_forever, ``claim033_any_trajectory_decoder_sound],
    "Proved: a discrete machine can simulate the flow with error at most e^{LT}(e0 + T*tau), keeps the memory bounded at every step, and decodes a verified solution from any trajectory. OPEN: 'better representation' as a formal statement."⟩,
  ⟨9, partlyProved, [``claim009_assignment_space_card, ``Cnf.decidableSatisfiable],
    "Proved: the assignment space has exactly 2^N points and satisfiability is decidable by searching it. OPEN: a formal model of DPLL/CDCL branching."⟩,
  ⟨10, partlyProved, [``ClauseSystem.force, ``claim017_memory_dominance_forces_flip, ``claim017_exponential_memory_exceeds_any_level,
    ``claim017_trap_released_by_memory_dominance],
    "Proved: the force on each spin is the simultaneous sum over all clauses; a trapped (violated) clause inflates its memory past any level in finite time and then drives its spins to flip. OPEN: the physical-reality statement."⟩,
  ⟨11, definitionEncoded, [``ClauseSystem, ``ClauseSystem.WellFormed, ``Formula3, ``Cnf, ``Formula3.toSystem, ``Formula3.satisfiable_iff_vertex],
    "Encoded: ClauseSystem N M (real spins, polarities), Boolean forms Cnf / Formula3, and the translation Formula3 -> ClauseSystem; proved: Boolean satisfiability = spin-vertex satisfiability. M = O(N) is a parameter choice."⟩,
  ⟨12, proved, [``clauseEnergyProd, ``clauseEnergyMin, ``projectC_thm1_genuine_energy_in_unit_interval,
    ``claim012_energyMin_in_unit_interval, ``claim012_prod_zero_iff_min_zero, ``ClauseSystem.clauseEnergy_nonneg_of_inBox],
    "Proved: both energy forms lie in [0,1] on the box with +-1 polarities and vanish together."⟩,
  ⟨13, proved, [``claim013_prod_zero_iff_literal_satisfied, ``claim013_min_zero_iff_literal_satisfied,
    ``projectC_thm2_clause_energy_zero_iff_literal_satisfied], "Proved, both forms."⟩,
  ⟨14, proved, [``claim014_prod_eq_one_iff_all_literals_false], "Proved on the box with +-1 polarities."⟩,
  ⟨15, proved, [``claim015_strict_nonsolution_local_minimum, ``claim015_local_minimum_is_strict, ``claim015_trap_vertex_energy,
    ``claim015_trap_instance_satisfiable, ``claim015_frustrated_critical_nonsolution_point],
    "Proved in full: an explicit SATISFIABLE instance whose all-false vertex is a strict local minimum of the naive energy with value 1 (energy >= 1 + sum(1+x_i)/8 on a whole neighbourhood); plus Sonnet's frustrated critical point."⟩,
  ⟨16, proved, [``forceOnFirst, ``ClauseSystem.force, ``memExp, ``claim016_hasDerivAt_clauseEnergy_first,
    ``claim016_force_eq_neg_weighted_gradient, ``claim019_exp_memory_has_no_stationary_satisfied_vertex],
    "Proved: the boxed force formula is exactly minus the memory-weighted gradient of the clause energies. The system is encoded for all N, M. Note (Lean): at a satisfied clause the exponential law has a' < 0, so memory relaxes toward the floor a = 1."⟩,
  ⟨17, proved, [``claim017_sign_violated_clause_energy_ge_eighth, ``claim017_memory_growth_when_sign_violated,
    ``claim017_memory_dominance_forces_flip, ``claim017_exponential_memory_exceeds_any_level,
    ``claim017_trap_force_formula, ``claim017_trap_released_by_memory_dominance],
    "Proved for all N, M: a sign-violated clause has energy >= 1/8 > delta so its memory grows; exponential memory exceeds any level in finite time; once it exceeds 3x the total competing weight, the force on each of its three spins points strictly inward (drives a flip)."⟩,
  ⟨18, provedRefined, [``claim019_solution_vertex_force_outward, ``claim018_corrected_force_pushes_outward,
    ``projectC_thm3_satisfied_clause_exerts_zero_transverse_force_for_all_memory_weights, ``claim018_false_as_stated_counterexample],
    "Conclusion proved for all N, M and ALL memory weights a >= 0: at a satisfying vertex every force component is zero or points outward, so x* is stationary for the box-confined flow. The literal wording 'gradient vanishes for every m individually' has a Lean counterexample (clause satisfied only through x_i has force 1/2 on x_i), hence the refined form."⟩,
  ⟨19, partlyProved, [``claim019_satisfiable_iff_memory_quiescent_state_exists, ``claim019_memory_quiescent_state_decodes_to_solution,
    ``claim019_solution_is_rest_point_of_confined_system, ``claim019_unsat_instance_memory_never_rests,
    ``claim019_low_energy_point_decodes_to_solution, ``claim019_core_zero_energy_iff_all_clauses_sat,
    ``claim019_bounded_memory_satisfied_vertex_stationary, ``claim019_exact_symmetric_trajectory],
    "Proved for all N, M: satisfiable <=> a memory-quiescent state exists; every such state decodes to a true solution (zero non-solution rest points); every solution vertex is a rest point of the confined system; unsatisfiable => memory never rests. Also an exact symmetric trajectory (x = 0) is exhibited. OPEN: asymptotic stability ('attractor') and convergence from generic initial data."⟩,
  ⟨20, openMatter, [], "OPEN: register-usage statement about conventional solvers; no formal model of them here yet."⟩,
  ⟨21, proved, [``swar_polarity_lane, ``claim022_swar_formula_lane_semantics], "Proved: 64 trajectories live in the 64 lanes of one word; polarity by XOR mask; lane semantics exact."⟩,
  ⟨22, partlyProved, [``swar_clause_unsat_lane_semantics, ``swar_polarity_lane, ``swar_foldl_lane, ``claim022_swar_formula_lane_semantics, ``clause_violation_is_one_ternlog],
    "Proved: one NOT-of-ORs evaluates a clause in all 64 lanes exactly, and one pass over a clause list checks 64 assignments exactly (formula level, any length). OPEN: the hardware cycle count (not a Lean matter yet)."⟩,
  ⟨23, partlyProved, [``claim039_phase_register_range, ``claim039_memory_register_invariant],
    "Proved on the Lean model of the Rust update: the phase register stays in [-1024, 1024], so it fits a signed 16-bit register and the stated ranges; memory register invariant. OPEN: heap/branch/cache statements (hardware-level)."⟩,
  ⟨24, partlyProved, [``headline_satisfiable_iff_energy_below_eighth, ``claim033_satisfiable_iff_energy_dips_below_eighth, ``claim028_C1_and_C2_give_polynomial_total_cost,
    ``projectC_thm6_beyond_tm_to_standard_tm_polynomial_simulation_bound, ``claim005_time_times_stiffness_invariant],
    "Proved: 3-SAT satisfiability is EQUIVALENT to the energy dipping below 1/8 in the box; polynomial convergence time and stiffness give polynomial total cost. OPEN: the converse direction of the reduction (necessity)."⟩,
  ⟨25, partlyProved, [``claim028_discrete_gronwall, ``claim028_euler_global_error_bound, ``claim036_ode_step_count_polynomial],
    "Proved: discrete Gronwall inequality and the Euler global error bound e^{LT}(e0 + T*tau); step-count arithmetic. OPEN: the full Bournez-Graca-Pouly equivalence (not yet formalised)."⟩,
  ⟨26, definitionEncoded, [``PolyBounded, ``PolyBounded.mul, ``PolyBounded.add, ``PolyBounded.pow], "Condition C1 encoded as PolyBounded; closure under +, x, powers proved."⟩,
  ⟨27, definitionEncoded, [``PolyBounded, ``claim031_primal_field_jointly_lipschitz, ``claim031_memory_field_lipschitz],
    "Condition C2 encoded as PolyBounded; for this system the Lipschitz constants are proved: 3*M*A (primal), gamma(3/2+delta) (memory)."⟩,
  ⟨28, partlyProved, [``claim028_step_exponent, ``claim028_C1_and_C2_give_polynomial_total_cost, ``claim028_discrete_gronwall,
    ``claim028_euler_global_error_bound, ``claim028_polynomial_amplification_when_LT_logarithmic,
    ``claim028_precision_bits_not_logarithmic, ``claim028_linear_error_growth_solution],
    "Proved: step exponent 2c1+2c2+2; C1 & C2 => polynomial total cost; Euler error <= e^{LT}(e0 + T*tau); amplification <= N^c exactly when L*T <= c*log_e(N); for the linear test equation the amplification is e^{LT} (N bits when L*T >= N). OPEN: sufficiency of O(L_{b,c}(N)) bits for this specific system."⟩,
  ⟨29, proved, [``claim029_exp_memory_closed_form, ``claim029_ode_solution_two_sided_exponential_bounds, ``claim029_exp_superpolynomial],
    "Proved for true ODE solutions: a(0)e^{-gamma*delta*t} <= a(t) <= a(0)e^{gamma(1-delta)t}, upper bound attained when C = 1; e^{gamma*kappa*N} exceeds every polynomial."⟩,
  ⟨30, proved, [``claim030_ode_solution_stays_in_interval, ``claim030_euler_step_preserves_interval, ``claim030_euler_orbit_bounded_forever,
    ``claim030_interval_inside_one_to_N_sq, ``claim030_bounded_memory_invariant_interval,
    ``projectC_thm5_bounded_memory_clamp_prevents_exponential_stiffness_blowup, ``claim030_ceiling_zero_drift_when_violated],
    "Proved: every true solution of the bounded law starting in [1, 1+1/delta] stays there for all t >= 0; every Euler orbit with h*gamma*delta <= 1 stays there for all steps; the interval lies in [1, N^2] iff delta >= 1/(N^2-1). (Lean fact: drift is exactly 0 at the ceiling when C = 1.)"⟩,
  ⟨31, proved, [``claim031_force_lipschitz, ``claim031_force_lipschitz_three_M_N_sq, ``claim031_force_lipschitz_in_memory,
    ``claim031_primal_field_jointly_lipschitz, ``claim031_clause_energy_lipschitz, ``claim031_memory_field_lipschitz,
    ``claim031_polynomial_stiffness_arithmetic],
    "Proved for all N, M (Lipschitz form of the Jacobian bound, sup norm): primal field constant <= 3*M*A, i.e. 3*M*N^2 for memories in [1, N^2]; memory field constant gamma(3/2+delta). Stiffness is polynomial."⟩,
  ⟨32, openMatter, [``headline_satisfiable_iff_energy_below_eighth, ``headline_satisfiable_iff_memory_quiescent, ``claim033_satisfiable_iff_energy_dips_below_eighth, ``claim019_satisfiable_iff_memory_quiescent_state_exists,
    ``claim030_ode_solution_stays_in_interval, ``open_matter_032_flow_polynomial_convergence, ``flow_conjecture_implies_bounded_horizon_criterion,
    ``flow_origin_start_conjecture_false, ``flowState_origin_stuck, ``headline_gap_one],
    "OPEN (the central question): is T_conv(N) polynomial under bounded memory on all satisfiable instances? No Lean proof either way yet for the matter as restated in `open_matter_032_flow_polynomial_convergence` (generic starts, by measure). Proved around it: exact equivalences of satisfiability with energy < 1/8 (Fable) and with energy < 1 for distinct-variable clauses (Sonnet, `headline_gap_one`); boundedness of memory; a conditional bounded-horizon criterion; and the REFUTATION in Lean of the symmetric-start (origin) version (Sonnet, 2026-11-25)."⟩,
  ⟨33, partlyProved, [``headline_decoded_assignment_satisfies, ``headline_unsat_energy_gap, ``claim033_total_cost_exponent, ``claim033_any_trajectory_decoder_sound, ``claim033_energy_below_eighth_decodes_to_solution,
    ``claim033_unsat_instance_energy_gap, ``claim033_conditional_decider, ``thm11_self_reduction_constructs_witness, ``eureka_gap_one, ``headline_gap_one, ``rounding_to_vertex],
    "Proved: exponent 2c1+6; the sign-decoder is sound on any trajectory once energy < 1/8; unsat instances keep energy >= 1/8 everywhere; sound + complete-within-T run => decider; decision => witness by self-reduction. OPEN: the final link to the class P needs the TM model (claim 003) and the YES premise (claim 032)."⟩,
  ⟨34, openMatter, [], "OPEN: exponential trapping on expander / 1-RSB instances and its link to circuit lower bounds; no Lean proof either way yet."⟩,
  ⟨35, proved, [``claim035_vertex_energy_counts_violated_clauses, ``claim035_nonsolution_vertex_energy_ge_one,
    ``projectC_thm4_violated_clause_forces_strict_memory_inflation_destabilizing_traps],
    "Proved for all N, M, sharpened: at every Boolean vertex the total energy EQUALS the number of violated clauses (so >= 1 at every non-solution vertex), and the violated clause's memory grows strictly."⟩,
  ⟨36, proved, [``claim036_ode_step_count_polynomial, ``projectC_thm6_beyond_tm_to_standard_tm_polynomial_simulation_bound,
    ``claim028_C1_and_C2_give_polynomial_total_cost], "Proved (step-count theorem is sheet theorem 6)."⟩,
  ⟨37, proved, [``projectC_thm7_bare_metal_swar_64bit_register_parallel_divisor, ``claim037_swar_accounting_identity,
    ``claim022_swar_formula_lane_semantics], "Proved: 64*m*M/64 = m*M, and the 64-lane pass is semantically exact."⟩,
  ⟨38, proved, [``projectC_thm8_dual_base_log_polynomial_degree_ratio_invariance, ``logb_ratio_base_independent,
    ``degree_le_iff_logb_ratio_le, ``claim038_effective_degree_is_logb_N, ``projectC_thm9_convergent_exponent_uniform_finite_ceiling,
    ``projectC_thm12_master_foundation_capstone], "Proved: degree ratio is base-invariant, equals log_N(T), and T <= N^d iff ratio <= d."⟩,
  ⟨39, partlyProved, [``rustPhaseUpdate, ``rustMemInflate, ``rustMemRelax, ``claim039_phase_register_range,
    ``claim039_memory_register_invariant, ``claim039_memory_dynamic_range, ``claim030_euler_orbit_bounded_forever],
    "Proved on the Lean model of the Rust update rules: phase in [-1024,1024] (inside [-4096,4096]); memory in [256,16384] for every increment and all steps; dynamic range 64 <= N^2 for N >= 8. OPEN: a proved correspondence between the integer scheme and the ODE (discretisation error)."⟩,
  ⟨40, partlyProved, [``claim040_first_moment_bound, ``claim040_satisfiable_fraction_bound, ``claim040_density_5_2_satisfiable_fraction_decays,
    ``claim040_planted_formula_satisfiable, ``claim040_planted_sample_space_card, ``Clause3.card_violated],
    "Proved for all n, m: #satisfiable <= 2^n (7n^3)^m of (8n^3)^m; at density 5.2 the satisfiable fraction decays like rho^t, rho = 32*7^26/8^26 < 1; planted instances are satisfiable and number (7n^3)^m. OPEN: the threshold value 4.267 itself. Receipt (Sonnet, rustc 1.97, 30 seeds, budget 20k): solved N=16:30/30, 24:28, 32:23, 48:24, 64:19, 96:18, 128:15."⟩,
  -- ===== Unlabeled assertions =====
  ⟨101, openMatter, [], "OPEN: the credences of Part I row 1 are probabilities, not yet a Lean proposition."⟩,
  ⟨102, openMatter, [``claim009_assignment_space_card], "OPEN: row 1 reasons cite barrier and lower-bound theorems not yet formalised here."⟩,
  ⟨103, partlyProved, [``claim007_xorsat_solution_count_is_power_of_two, ``claim007_xorsat_solutions_closed_under_triple_sum,
    ``claim007_3sat_solutions_not_closed_under_triple_sum],
    "Proved: the global algebraic structure of XOR-SAT (affine, 2^d solutions) that elimination exploits, and its absence for a 3-SAT clause. OPEN: existence or non-existence of a basis change that linearises 3-SAT."⟩,
  ⟨104, partlyProved, [``claim005_convergence_time_scales_inversely, ``claim019_satisfiable_iff_memory_quiescent_state_exists,
    ``claim019_exact_symmetric_trajectory],
    "Proved: any finite continuous convergence time can be rescaled to T/c for every c > 0 (so polynomial continuous time follows from convergence alone), and rest states exist iff satisfiable. OPEN: convergence itself for generic initial data (the trajectory x = 0 is an exact non-converging solution, so the statement concerns data off that set)."⟩,
  ⟨105, partlyProved, [``claim019_memory_quiescent_state_decodes_to_solution, ``claim017_memory_dominance_forces_flip,
    ``claim019_unsat_instance_memory_never_rests],
    "Proved for all N, M: the only rest states are solutions; traps are destabilised by memory dominance. OPEN: reaching the solution manifold in polynomial continuous time."⟩,
  ⟨106, openMatter, [], "OPEN: row 4 credences (finite-N and asymptotic) are probabilities, not yet a Lean proposition."⟩,
  ⟨107, partlyProved, [``claim028_C1_and_C2_give_polynomial_total_cost, ``claim031_primal_field_jointly_lipschitz,
    ``projectC_thm6_beyond_tm_to_standard_tm_polynomial_simulation_bound],
    "Proved: the IF direction (polynomial stiffness and convergence time => polynomial TM cost), and that stiffness IS polynomial under bounded memory. OPEN: the ONLY-IF direction."⟩,
  ⟨108, openMatter, [``claim029_exp_superpolynomial], "OPEN as a general statement about all existing attempts; proved here: exponential memory growth is super-polynomial."⟩,
  ⟨109, openMatter, [], "OPEN here: the BSD repository material (synergy theorems) is not in this repository; nothing to check yet."⟩,
  ⟨110, receipt, [], "Receipt: Track 2 executed. Lean file compiles (v4.36.0, Mathlib v4.36.0); Rust block compiles and runs."⟩,
  ⟨111, openMatter, [], "OPEN: predictive-accuracy figures; no data in this repository yet."⟩,
  ⟨112, openMatter, [], "OPEN: references to material outside this repository (receipt rust-ok:32, Constitution section III)."⟩,
  ⟨113, proved, [``projectC_thm12_master_foundation_capstone, ``projectC_thm7_bare_metal_swar_64bit_register_parallel_divisor],
    "Proved: all 12 sheet theorems are in this file, sorry-free, axiom audit passed. Receipt (Sonnet): 11 compile verbatim on Lean 4.36; theorem 7's tactic line was replaced (statement unchanged)."⟩,
  -- ===== The twelve sheet theorems =====
  ⟨201, proved, [``projectC_thm1_clause_violation_energy_nonneg, ``projectC_thm1_genuine_energy_in_unit_interval,
    ``ClauseSystem.clauseEnergy_nonneg_of_inBox], "Proved verbatim; strengthened: energy in [0,1] derived from x in the box and q = +-1, and at system level."⟩,
  ⟨202, proved, [``projectC_thm2_clause_energy_zero_iff_literal_satisfied], "Proved verbatim."⟩,
  ⟨203, proved, [``projectC_thm3_satisfied_clause_exerts_zero_transverse_force_for_all_memory_weights,
    ``claim018_corrected_force_pushes_outward, ``claim019_solution_vertex_force_outward],
    "Proved verbatim; both docstring cases proved, and lifted to whole systems for all N, M."⟩,
  ⟨204, proved, [``projectC_thm4_violated_clause_forces_strict_memory_inflation_destabilizing_traps,
    ``claim017_memory_dominance_forces_flip], "Proved verbatim; strengthened to an actual inward force on the spins (all N, M)."⟩,
  ⟨205, proved, [``projectC_thm5_bounded_memory_clamp_prevents_exponential_stiffness_blowup, ``claim030_bounded_memory_invariant_interval,
    ``claim030_ode_solution_stays_in_interval], "Proved verbatim; strengthened to invariance for true ODE solutions and Euler orbits."⟩,
  ⟨206, proved, [``projectC_thm6_beyond_tm_to_standard_tm_polynomial_simulation_bound, ``claim028_C1_and_C2_give_polynomial_total_cost],
    "Proved verbatim; predicate form added."⟩,
  ⟨207, proved, [``projectC_thm7_bare_metal_swar_64bit_register_parallel_divisor, ``claim022_swar_formula_lane_semantics],
    "Statement proved verbatim (tactic line replaced on Lean 4.36); lane-exactness of the 64-way pass added."⟩,
  ⟨208, proved, [``projectC_thm8_dual_base_log_polynomial_degree_ratio_invariance, ``claim038_effective_degree_is_logb_N], "Proved verbatim; log_N(T) form added."⟩,
  ⟨209, proved, [``projectC_thm9_convergent_exponent_uniform_finite_ceiling], "Proved verbatim."⟩,
  ⟨210, proved, [``projectC_thm10_cook_levin_np_complete_polynomial_closure, ``thm10_polynomial_bounds_compose],
    "Proved verbatim; strengthened to a composition law with explicit constants. OPEN beyond the theorem: the Cook-Levin reduction itself in Lean."⟩,
  ⟨211, proved, [``projectC_thm11_self_reducibility_decision_to_witness_construction, ``thm11_self_reduction_constructs_witness,
    ``thm11_witness_from_empty_prefix, ``selfReduce],
    "Proved verbatim; the self-reduction itself is now constructed and proved correct: n oracle calls yield an explicit witness."⟩,
  ⟨212, proved, [``projectC_thm12_master_foundation_capstone], "Proved verbatim."⟩,
  -- ===== Rust deliverable (rust/beyond_tm_bitwave_sat.rs, byte-identical to the sheet block) =====
  ⟨301, receipt, [], "Receipt: the Rust block compiles with rustc -O (Sonnet: 1.97.0; Fable: 1.100.0), no errors."⟩,
  ⟨302, receipt, [], "Receipt (sheet main, budget 50000 steps): N=64 PASS in 8 steps; N=32, 128, 256, 512 reach the step budget."⟩,
  ⟨303, receipt, [``swarFormulaUnsat], "Receipt: the SWAR checker is named check_swar_64_lanes and the solver solve_beyond_tm_bitwave in the code (sheet prose uses eval_clauses_swar_u64 / solve_bitwave_continuous_memory); the checker's semantics are proved in Lean. OPEN: wire the checker into the solver loop."⟩,
  ⟨304, receipt, [``claim038_effective_degree_is_logb_N], "Receipt: c_eff printed is log_N(steps) (proved identity); on rows that reach the budget it equals log_N(budget). OPEN: scaling measurement on solved rows across more sizes."⟩,
  -- ===== Sonnet eureka theorems (§28, added 2026-11-25; every row names Lean theorems) =====
  ⟨401, proved, [``clauseEnergy_update_affine, ``totalEnergy_update_affine, ``exists_endpoint_le],
    "EUREKA 28.1-28.2: with three distinct variables per clause the energy is AFFINE in each single coordinate (multilinear), for all N, M."⟩,
  ⟨402, proved, [``rounding_to_vertex],
    "EUREKA 28.3: every box point rounds, coordinate by coordinate, to a Boolean vertex without increasing the energy (all N, M)."⟩,
  ⟨403, proved, [``eureka_gap_one, ``headline_gap_one],
    "EUREKA 28.4/28.6: for distinct-variable 3-CNF, satisfiable <=> energy < 1 SOMEWHERE in the box (the gap is ONE; Fable's 1/8 gap is the general-clause version)."⟩,
  ⟨404, proved, [``eureka_repeated_variable_counterexample],
    "EUREKA 28.7: distinctness is necessary: (x v x v x)(~x v ~x v ~x) is unsatisfiable on every vertex yet has energy 1/4 < 1 at the origin."⟩,
  ⟨405, proved, [``eureka_box_min_at_vertex],
    "EUREKA 28.5: the minimum of the continuous energy over the whole box is attained at a Boolean vertex, i.e. continuous box-minimisation of this cubic = MAX-3-SAT (distinct clauses)."⟩,
  ⟨406, proved, [``flowStep_fixes_solution_vertex, ``ClauseSystem.flowStep_inBox, ``ClauseSystem.flowStateFrom_inBox, ``clampBox_inBox, ``clampBox_of_inBox],
    "EUREKA 28.8: every satisfying vertex is a fixed point of the clamped Euler step for all memory states a >= 0 and steps h >= 0; the orbit stays in the box."⟩,
  ⟨407, proved, [``flow_conjecture_implies_bounded_horizon_criterion, ``open_matter_032_flow_polynomial_convergence],
    "EUREKA 28.9 (CONDITIONAL, proved): if the (measure-form) flow conjecture holds then SAT of distinct 3-CNF <=> some start's flow gets below energy 1 within the polynomial horizon. The conjecture itself is the OPEN MATTER named here (carries sorry)."⟩,
  ⟨408, refuted, [``flow_origin_start_conjecture_false, ``flowState_origin_stuck, ``flowState_origin_energy_constant, ``force_at_origin_of_balanced, ``balancedF_satisfiable, ``balancedF_distinct, ``balancedF_balanced],
    "EUREKA 28.15-28.16: Sonnet's own FIRST encoding of CLAIM 032 (flow from the origin) is REFUTED in Lean: for balanced formulas the origin is a rest point, so E = M/8 forever; the explicit satisfiable distinct formula balancedF (6 vars, 8 clauses) never gets below energy 1 for any parameters. The open matter 032 is restated over generic starts."⟩,
  ⟨409, proved, [``clause_violation_is_one_ternlog],
    "EUREKA 28.12: one ternary-logic instruction on RAW variable bits decides a clause for every negation pattern (exhaustive truth table by the kernel); retires the earlier 3-op count note on CLAIM 022."⟩,
  ⟨410, proved, [``planted_clause_counts, ``planted_literal_agreement_four_sevenths],
    "EUREKA 28.13: among the 7 satisfying sign patterns of a clause a fixed literal agrees with the planted assignment in exactly 4 (probability 4/7)."⟩,
  ⟨411, proved, [``clauseEnergyProd_expansion, ``totalEnergy_origin],
    "EUREKA 28.10-28.11: the clause energy has the explicit degree-3 Walsh expansion; the energy at the origin is exactly M/8 for every system (all N, M)."⟩,
  ⟨412, proved, [``no_isolated_interior_minimum],
    "EUREKA 28.14: multilinearity forbids an isolated interior minimum: from any box point with a coordinate strictly inside (-1,1) there are arbitrarily close points, differing only there, with energy no larger."⟩,
  ⟨413, receipt, [],
    "Receipt (rust/sandbox_eureka.rs, rustc -O, 2026-11-25): rounding never increased energy (900/900 trials); mean violated fraction at random vertices 1/8; planted literal agreement 0.567-0.573 (Lean: 4/7); flow-from-random-start reaches E<1 in median 47/129/327/487/640 steps for N=40/80/160/320/640 (planted, alpha=4.267; log-log slope ~0.8-0.95); on SAT-certified uniform instances the flow stalls mostly at E in [1,2) and the rounded stall vertex has 1-2 violated clauses yet lies at normalised Hamming distance 0.27-0.35 from the solution WalkSAT finds, and is NOT a better WalkSAT warm start than a random vertex (median flips 4045 vs 3292 at N=60; 5757 vs 3984 at N=120)."⟩
]
```

## Part B — theorems

### #1 `projectC_thm1_clause_violation_energy_nonneg` — PROVED — Sheet/Sonnet
```lean
/-- Sheet theorem 1 (verbatim).  The version deriving `0 ≤ d_k` from `x ∈ [-1,1]`, `q = ±1` is
    `projectC_thm1_genuine_energy_in_unit_interval`. -/
theorem projectC_thm1_clause_violation_energy_nonneg
    (d₁ d₂ d₃ : ℝ)
    (h1 : 0 ≤ d₁) (h2 : 0 ≤ d₂) (h3 : 0 ≤ d₃) :
    let C_m := d₁ * d₂ * d₃
    0 ≤ C_m := …(proof omitted)
```

### #2 `projectC_thm2_clause_energy_zero_iff_literal_satisfied` — PROVED — Sheet/Sonnet
```lean
/-- Sheet theorem 2 (verbatim). -/
theorem projectC_thm2_clause_energy_zero_iff_literal_satisfied
    (q₁ x₁ q₂ x₂ q₃ x₃ : ℝ) :
    ((1 - q₁ * x₁) / 2) * ((1 - q₂ * x₂) / 2) * ((1 - q₃ * x₃) / 2) = 0 ↔
    (q₁ * x₁ = 1 ∨ q₂ * x₂ = 1 ∨ q₃ * x₃ = 1) := …(proof omitted)
```

### #3 `projectC_thm3_satisfied_clause_exerts_zero_transverse_force_for_all_memory_weights` — PROVED — Sheet/Sonnet
```lean
/-- Sheet theorem 3 (verbatim): the case "satisfied via ANOTHER literal".  The docstring's second
    case is `claim018_corrected_force_pushes_outward`; the whole-system form (all `N`, `M`) is
    `claim019_solution_vertex_force_outward`. -/
theorem projectC_thm3_satisfied_clause_exerts_zero_transverse_force_for_all_memory_weights
    (a_m q₁ q₂ x₂ q₃ x₃ : ℝ)
    (h_other_lit_sat : q₂ * x₂ = 1 ∨ q₃ * x₃ = 1) :
    let force_on_x1 := (1 / 2 : ℝ) * a_m * q₁ * ((1 - q₂ * x₂) / 2) * ((1 - q₃ * x₃) / 2)
    force_on_x1 = 0 := …(proof omitted)
```

### #4 `projectC_thm4_violated_clause_forces_strict_memory_inflation_destabilizing_traps` — PROVED — Sheet/Sonnet
```lean
/-- Sheet theorem 4 (verbatim). -/
theorem projectC_thm4_violated_clause_forces_strict_memory_inflation_destabilizing_traps
    (q₁ x₁ q₂ x₂ q₃ x₃ γ a_m δ_decay : ℝ)
    (h_viol1 : q₁ * x₁ = -1) (h_viol2 : q₂ * x₂ = -1) (h_viol3 : q₃ * x₃ = -1)
    (hγ : 0 < γ) (ha : 0 < a_m) (hδ : δ_decay < 1) :
    let C_m := ((1 - q₁ * x₁) / 2) * ((1 - q₂ * x₂) / 2) * ((1 - q₃ * x₃) / 2)
    let da_m_dt := γ * a_m * (C_m - δ_decay)
    C_m = 1 ∧ 0 < da_m_dt := …(proof omitted)
```

### #5 `projectC_thm5_bounded_memory_clamp_prevents_exponential_stiffness_blowup` — PROVED — Sheet/Sonnet
```lean
/-- Sheet theorem 5 (verbatim). -/
theorem projectC_thm5_bounded_memory_clamp_prevents_exponential_stiffness_blowup
    (γ C_m δ a_m : ℝ)
    (hγ : 0 < γ) (hC_le1 : C_m ≤ 1) (hδ_pos : 0 < δ)
    (ha_at_ceiling : a_m = 1 + 1 / δ) :
    let da_m_dt := γ * (C_m - δ * (a_m - 1))
    da_m_dt ≤ 0 := …(proof omitted)
```

### #6 `projectC_thm6_beyond_tm_to_standard_tm_polynomial_simulation_bound` — PROVED — Sheet/Sonnet
```lean
/-- Sheet theorem 6 (verbatim). -/
theorem projectC_thm6_beyond_tm_to_standard_tm_polynomial_simulation_bound
    (N c₁ c₂ c₃ T_conv inv_dt cost_step : ℕ)
    (h_conv : T_conv ≤ N ^ c₁)
    (h_dt : inv_dt ≤ N ^ c₂)
    (h_cost : cost_step ≤ N ^ c₃) :
    let T_TM := T_conv * inv_dt * cost_step
    let c_total := c₁ + c₂ + c₃
    T_TM ≤ N ^ c_total := …(proof omitted)
```

### #7 `projectC_thm7_bare_metal_swar_64bit_register_parallel_divisor` — PROVED — Sheet/Sonnet
```lean
/-- Sheet theorem 7 — statement verbatim; tactic line replaced (on Lean 4.36 `omega` does not close
    the nonlinear goal).  The identity is `64·m·M / 64 = m·M`; lane-exactness of the 64-way pass is
    `claim022_swar_formula_lane_semantics`. -/
theorem projectC_thm7_bare_metal_swar_64bit_register_parallel_divisor
    (m_batches M_clauses : ℕ) :
    let scalar_ops := 64 * m_batches * M_clauses
    let swar_u64_ops := m_batches * M_clauses
    scalar_ops / 64 = swar_u64_ops := …(proof omitted)
```

### #8 `projectC_thm8_dual_base_log_polynomial_degree_ratio_invariance` — PROVED — Sheet/Sonnet
```lean
/-- Sheet theorem 8 (verbatim; uses `Real.log` exactly as the sheet wrote it).
    The `logb`-only forms are `Lbc_eq_logb_e`, `logb_ratio_base_independent`,
    `degree_le_iff_logb_ratio_le`. -/
theorem projectC_thm8_dual_base_log_polynomial_degree_ratio_invariance
    (b c T_N N c_deg : ℝ)
    (hb_pos : 0 < b) (hb_ne : b ≠ 1) (hc_pos : 0 < c) (hc_ne : c ≠ 1)
    (hT_pos : 0 < T_N) (hN_gt1 : 1 < N) :
    let L_bc := fun z => Real.log c * (Real.log b / Real.log c) * Real.logb b z
    (L_bc T_N / L_bc N = Real.log T_N / Real.log N) ∧
    (T_N ≤ N ^ c_deg ↔ L_bc T_N / L_bc N ≤ c_deg) := …(proof omitted)
```

### #9 `projectC_thm9_convergent_exponent_uniform_finite_ceiling` — PROVED — Sheet/Sonnet
```lean
/-- Sheet theorem 9 (verbatim). -/
theorem projectC_thm9_convergent_exponent_uniform_finite_ceiling
    (c_inf α log_N : ℝ) (hα : 0 ≤ α) (hN : 1 ≤ log_N) :
    let c_N := c_inf + α / log_N
    let c_ceiling := c_inf + α
    c_N ≤ c_ceiling := …(proof omitted)
```

### #10 `projectC_thm10_cook_levin_np_complete_polynomial_closure` — PROVED — Sheet/Sonnet
```lean
/-- Sheet theorem 10 (verbatim). -/
theorem projectC_thm10_cook_levin_np_complete_polynomial_closure
    (N c_red c_sat N_sat T_L : ℕ)
    (h_red_size : N_sat ≤ N ^ c_red)
    (h_sat_solver : T_L ≤ N_sat ^ c_sat) :
    T_L ≤ N ^ (c_red * c_sat) := …(proof omitted)
```

### #11 `projectC_thm11_self_reducibility_decision_to_witness_construction` — PROVED — Sheet/Sonnet
```lean
/-- Sheet theorem 11 (verbatim). -/
theorem projectC_thm11_self_reducibility_decision_to_witness_construction
    (N c T_decide : ℕ) (h_dec : T_decide ≤ N ^ c) :
    N * T_decide ≤ N ^ (c + 1) := …(proof omitted)
```

### #12 `projectC_thm12_master_foundation_capstone` — PROVED — Sheet/Sonnet
```lean
/-- Sheet theorem 12 (verbatim). -/
theorem projectC_thm12_master_foundation_capstone
    (N c₁ c₂ c₃ c_red T_conv inv_dt cost_step N_sat T_L : ℕ)
    (h_conv : T_conv ≤ N_sat ^ c₁)
    (h_dt : inv_dt ≤ N_sat ^ c₂)
    (h_cost : cost_step ≤ N_sat ^ c₃)
    (h_red : N_sat ≤ N ^ c_red)
    (h_solve : T_L ≤ T_conv * inv_dt * cost_step) :
    T_L ≤ N ^ (c_red * (c₁ + c₂ + c₃)) := …(proof omitted)
```

### #13 `literalDefect_eq_zero_iff` — PROVED — Sheet/Sonnet
```lean
theorem literalDefect_eq_zero_iff (q x : ℝ) : literalDefect q x = 0 ↔ q * x = 1 := …(proof omitted)
```

### #14 `literalDefect_eq_one_iff` — PROVED — Sheet/Sonnet
```lean
theorem literalDefect_eq_one_iff (q x : ℝ) : literalDefect q x = 1 ↔ q * x = -1 := …(proof omitted)
```

### #15 `mul_le_one_aux` — PROVED — Sheet/Sonnet
```lean
/-- `a ≤ 1`, `0 ≤ b ≤ 1` give `a * b ≤ 1` (replaces the deprecated `mul_le_one₀`). -/
theorem mul_le_one_aux {a b : ℝ} (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : a * b ≤ 1 := …(proof omitted)
```

### #16 `literalDefect_mem_unit` — PROVED — Sheet/Sonnet
```lean
theorem literalDefect_mem_unit {q x : ℝ} (hq : IsPolarity q) (hx : InBox x) :
    0 ≤ literalDefect q x ∧ literalDefect q x ≤ 1 := …(proof omitted)
```

### #17 `projectC_thm1_genuine_energy_in_unit_interval` — PROVED — Sheet/Sonnet
```lean
/-- CLAIM 012 (genuine version of sheet theorem 1): on the box with ±1 polarities,
    `0 ≤ C̃_m ≤ 1`. -/
theorem projectC_thm1_genuine_energy_in_unit_interval
    {q₁ x₁ q₂ x₂ q₃ x₃ : ℝ}
    (hq₁ : IsPolarity q₁) (hq₂ : IsPolarity q₂) (hq₃ : IsPolarity q₃)
    (hx₁ : InBox x₁) (hx₂ : InBox x₂) (hx₃ : InBox x₃) :
    0 ≤ clauseEnergyProd q₁ x₁ q₂ x₂ q₃ x₃ ∧ clauseEnergyProd q₁ x₁ q₂ x₂ q₃ x₃ ≤ 1 := …(proof omitted)
```

### #18 `claim012_energyMin_in_unit_interval` — PROVED — Sheet/Sonnet
```lean
/-- CLAIM 012 (min form): also in `[0, 1]`. -/
theorem claim012_energyMin_in_unit_interval
    {q₁ x₁ q₂ x₂ q₃ x₃ : ℝ}
    (hq₁ : IsPolarity q₁) (hq₂ : IsPolarity q₂) (hq₃ : IsPolarity q₃)
    (hx₁ : InBox x₁) (hx₂ : InBox x₂) (hx₃ : InBox x₃) :
    0 ≤ clauseEnergyMin q₁ x₁ q₂ x₂ q₃ x₃ ∧ clauseEnergyMin q₁ x₁ q₂ x₂ q₃ x₃ ≤ 1 := …(proof omitted)
```

### #19 `min3_eq_zero_iff_of_nonneg` — PROVED — Sheet/Sonnet
```lean
theorem min3_eq_zero_iff_of_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    min (min a b) c = 0 ↔ (a = 0 ∨ b = 0 ∨ c = 0) := …(proof omitted)
```

### #20 `claim013_prod_zero_iff_literal_satisfied` — PROVED — Sheet/Sonnet
```lean
/-- CLAIM 013 (product form), via the definitions. No hypotheses needed. -/
theorem claim013_prod_zero_iff_literal_satisfied (q₁ x₁ q₂ x₂ q₃ x₃ : ℝ) :
    clauseEnergyProd q₁ x₁ q₂ x₂ q₃ x₃ = 0 ↔ (q₁ * x₁ = 1 ∨ q₂ * x₂ = 1 ∨ q₃ * x₃ = 1) := …(proof omitted)
```

### #21 `claim013_min_zero_iff_literal_satisfied` — PROVED — Sheet/Sonnet
```lean
/-- CLAIM 013 (min form) — on the box with ±1 polarities. -/
theorem claim013_min_zero_iff_literal_satisfied
    {q₁ x₁ q₂ x₂ q₃ x₃ : ℝ}
    (hq₁ : IsPolarity q₁) (hq₂ : IsPolarity q₂) (hq₃ : IsPolarity q₃)
    (hx₁ : InBox x₁) (hx₂ : InBox x₂) (hx₃ : InBox x₃) :
    clauseEnergyMin q₁ x₁ q₂ x₂ q₃ x₃ = 0 ↔ (q₁ * x₁ = 1 ∨ q₂ * x₂ = 1 ∨ q₃ * x₃ = 1) := …(proof omitted)
```

### #22 `claim012_prod_zero_iff_min_zero` — PROVED — Sheet/Sonnet
```lean
/-- CLAIM 012: the two energy forms vanish together on the box. -/
theorem claim012_prod_zero_iff_min_zero
    {q₁ x₁ q₂ x₂ q₃ x₃ : ℝ}
    (hq₁ : IsPolarity q₁) (hq₂ : IsPolarity q₂) (hq₃ : IsPolarity q₃)
    (hx₁ : InBox x₁) (hx₂ : InBox x₂) (hx₃ : InBox x₃) :
    clauseEnergyProd q₁ x₁ q₂ x₂ q₃ x₃ = 0 ↔ clauseEnergyMin q₁ x₁ q₂ x₂ q₃ x₃ = 0 := …(proof omitted)
```

### #23 `unit_prod3_eq_one_iff` — PROVED — Sheet/Sonnet
```lean
/-- product of three numbers in `[0,1]` equals 1 iff all are 1. -/
theorem unit_prod3_eq_one_iff {a b c : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    a * b * c = 1 ↔ (a = 1 ∧ b = 1 ∧ c = 1) := …(proof omitted)
```

### #24 `claim014_prod_eq_one_iff_all_literals_false` — PROVED — Sheet/Sonnet
```lean
/-- CLAIM 014: on the box, `C̃ = 1` iff all three literals are false (`q x = -1`). -/
theorem claim014_prod_eq_one_iff_all_literals_false
    {q₁ x₁ q₂ x₂ q₃ x₃ : ℝ}
    (hq₁ : IsPolarity q₁) (hq₂ : IsPolarity q₂) (hq₃ : IsPolarity q₃)
    (hx₁ : InBox x₁) (hx₂ : InBox x₂) (hx₃ : InBox x₃) :
    clauseEnergyProd q₁ x₁ q₂ x₂ q₃ x₃ = 1 ↔ (q₁ * x₁ = -1 ∧ q₂ * x₂ = -1 ∧ q₃ * x₃ = -1) := …(proof omitted)
```

### #25 `claim015_frustrated_critical_nonsolution_point` — PROVED — Sheet/Sonnet
```lean
/-- CLAIM 015 (first form): on the SATISFIABLE formula
    `(x₁ ∨ x₂ ∨ x₃) ∧ (¬x₁ ∨ ¬x₂ ∨ ¬x₃)` the origin of the box has strictly positive energy
    yet the two clauses' forces on `x₁` cancel exactly (a critical, non-solution point), while a
    satisfying point `(1,-1,1)` exists.  The full claim — a strict non-solution LOCAL MINIMUM —
    is `claim015_strict_nonsolution_local_minimum` (§12). -/
theorem claim015_frustrated_critical_nonsolution_point :
    (0 < clauseEnergyProd 1 0 1 0 1 0 + clauseEnergyProd (-1) 0 (-1) 0 (-1) 0) ∧
    (forceOnFirst 1 1 1 0 1 0 + forceOnFirst 1 (-1) (-1) 0 (-1) 0 = 0) ∧
    (clauseEnergyProd 1 1 1 (-1) 1 1 + clauseEnergyProd (-1) 1 (-1) (-1) (-1) 1 = 0) := …(proof omitted)
```

### #26 `claim017_sign_violated_clause_energy_ge_eighth` — PROVED — Sheet/Sonnet
```lean
/-- CLAIM 017, first half, made precise: if the SIGN-projection of a clause is violated
    (`q x ≤ 0` for all three literals) then `C̃ ≥ 1/8` (every defect is ≥ 1/2). -/
theorem claim017_sign_violated_clause_energy_ge_eighth
    {q₁ x₁ q₂ x₂ q₃ x₃ : ℝ} (h₁ : q₁ * x₁ ≤ 0) (h₂ : q₂ * x₂ ≤ 0) (h₃ : q₃ * x₃ ≤ 0) :
    1 / 8 ≤ clauseEnergyProd q₁ x₁ q₂ x₂ q₃ x₃ := …(proof omitted)
```

### #27 `claim017_memory_growth_when_sign_violated` — PROVED — Sheet/Sonnet
```lean
/-- CLAIM 017: with `δ < 1/8`, `γ,a > 0`, a sign-violated clause has strictly growing exponential
    memory.  ("Physically forces a variable to flip" is `claim017_memory_dominance_forces_flip`, §13.) -/
theorem claim017_memory_growth_when_sign_violated
    {q₁ x₁ q₂ x₂ q₃ x₃ γ δ a : ℝ}
    (h₁ : q₁ * x₁ ≤ 0) (h₂ : q₂ * x₂ ≤ 0) (h₃ : q₃ * x₃ ≤ 0)
    (hγ : 0 < γ) (ha : 0 < a) (hδ : δ < 1 / 8) :
    0 < memExp γ δ (clauseEnergyProd q₁ x₁ q₂ x₂ q₃ x₃) a := …(proof omitted)
```

### #28 `claim018_false_as_stated_counterexample` — PROVED — Sheet/Sonnet
```lean
/-- CLAIM 018, literal wording ("the gradient vanishes for every `m` individually"): Lean
    counterexample — a clause satisfied ONLY by literal 1 (`q₁x₁ = 1`, the other two literals false)
    has `C̃ = 0` but primal force `1/2 ≠ 0` on `x₁`.  The claim's conclusion (stationarity of `x*` for
    all memory weights) is proved in refined form: `claim019_solution_vertex_force_outward`. -/
theorem claim018_false_as_stated_counterexample :
    clauseEnergyProd 1 1 1 (-1) 1 (-1) = 0 ∧ forceOnFirst 1 1 1 (-1) 1 (-1) ≠ 0 := …(proof omitted)
```

### #29 `claim018_corrected_force_pushes_outward` — PROVED — Sheet/Sonnet
```lean
/-- CLAIM 018 corrected: if the clause is satisfied through literal 1 the force on `x₁` points
    OUTWARD (`q₁ · force ≥ 0`), so `x₁ = q₁` is a fixed point of the BOX-PROJECTED flow, not of the
    free flow.  (Needs `a ≥ 0` and the other two spins in the box.) -/
theorem claim018_corrected_force_pushes_outward
    {a q₂ x₂ q₃ x₃ : ℝ} (q₁ : ℝ) (ha : 0 ≤ a)
    (hq₂ : IsPolarity q₂) (hq₃ : IsPolarity q₃) (hx₂ : InBox x₂) (hx₃ : InBox x₃) :
    0 ≤ q₁ * forceOnFirst a q₁ q₂ x₂ q₃ x₃ := …(proof omitted)
```

### #30 `claim019_exp_memory_has_no_stationary_satisfied_vertex` — PROVED — Sheet/Sonnet
```lean
/-- CLAIM 019 / 016: with the sheet's exponential memory law, a satisfied clause (`C = 0`) has
    `ȧ = -γδa < 0` for `γ,δ,a > 0`: the sheet's "stationary point (ẋ = 0 AND ȧ = 0)" does not
    exist at a satisfying assignment unless `a = 0`, outside the sheet's domain `a ∈ [1,∞)`. -/
theorem claim019_exp_memory_has_no_stationary_satisfied_vertex
    {γ δ a : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (ha : 0 < a) :
    memExp γ δ 0 a < 0 := …(proof omitted)
```

### #31 `claim019_bounded_memory_satisfied_vertex_stationary` — PROVED — Sheet/Sonnet
```lean
/-- CLAIM 019 corrected: with the BOUNDED memory law a satisfied clause has the fixed point
    `a = 1`, and it is the only one. -/
theorem claim019_bounded_memory_satisfied_vertex_stationary {γ δ a : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) :
    memBounded γ δ 0 1 = 0 ∧ (memBounded γ δ 0 a = 0 → a = 1) := …(proof omitted)
```

### #32 `claim019_clause_energy_zero_iff_sat` — PROVED — Sheet/Sonnet
```lean
/-- CLAIM 011/019 core, SYSTEM level: on a well-formed system at a Boolean vertex, the clause
    energy is `0` iff the clause is satisfied. -/
theorem claim019_clause_energy_zero_iff_sat {N M : ℕ} (S : ClauseSystem N M) (x : Fin N → ℝ)
    (m : Fin M) : S.clauseEnergy x m = 0 ↔ S.ClauseSat x m := …(proof omitted)
```

### #33 `clauseEnergy_nonneg_of_boolVertex` — PROVED — Sheet/Sonnet
```lean
theorem clauseEnergy_nonneg_of_boolVertex {N M : ℕ} (S : ClauseSystem N M) (hS : S.WellFormed)
    {x : Fin N → ℝ} (hx : IsBoolVertex x) (m : Fin M) : 0 ≤ S.clauseEnergy x m := …(proof omitted)
```

### #34 `claim019_core_zero_energy_iff_all_clauses_sat` — PROVED — Sheet/Sonnet
```lean
/-- CLAIM 019 core: at a Boolean vertex of a well-formed system, total energy `= 0` iff every
    clause is satisfied.  (Rest-point characterisation for all `N`, `M`: §13; asymptotic stability: open.) -/
theorem claim019_core_zero_energy_iff_all_clauses_sat {N M : ℕ} (S : ClauseSystem N M)
    (hS : S.WellFormed) {x : Fin N → ℝ} (hx : IsBoolVertex x) :
    S.totalEnergy x = 0 ↔ ∀ m, S.ClauseSat x m := …(proof omitted)
```

### #35 `claim035_nonsolution_vertex_energy_ge_one` — PROVED — Sheet/Sonnet
```lean
/-- CLAIM 035: at a Boolean vertex of a well-formed system that violates some clause,
    `Σ_m C̃_m ≥ 1`, and the violated clause has exponential-memory growth `> 0`
    (for `γ,a > 0`, `δ < 1`). -/
theorem claim035_nonsolution_vertex_energy_ge_one {N M : ℕ} (S : ClauseSystem N M)
    (hS : S.WellFormed) {x : Fin N → ℝ} (hx : IsBoolVertex x) (m₀ : Fin M)
    (hviol : ¬ S.ClauseSat x m₀) {γ δ a : ℝ} (hγ : 0 < γ) (ha : 0 < a) (hδ : δ < 1) :
    1 ≤ S.totalEnergy x ∧ 0 < memExp γ δ (S.clauseEnergy x m₀) a := …(proof omitted)
```

### #36 `claim030_bounded_memory_invariant_interval` — PROVED — Sheet/Sonnet
```lean
/-- CLAIM 030: the interval `[1, 1 + 1/δ]` is forward-invariant for `memBounded` when `C ∈ [0,1]`:
    drift `≥ 0` at the floor `a = 1`, drift `≤ 0` at/above the ceiling. -/
theorem claim030_bounded_memory_invariant_interval {γ δ C a : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (hC0 : 0 ≤ C) (hC1 : C ≤ 1) :
    0 ≤ memBounded γ δ C 1 ∧ (1 + 1 / δ ≤ a → memBounded γ δ C a ≤ 0) := …(proof omitted)
```

### #37 `claim030_ceiling_zero_drift_when_violated` — PROVED — Sheet/Sonnet
```lean
/-- CLAIM 030, ceiling behaviour: a VIOLATED clause (`C = 1`) sitting AT the ceiling `1 + 1/δ` has
    memory drift exactly `0` — under the bounded law, strict growth stops at the ceiling. -/
theorem claim030_ceiling_zero_drift_when_violated {γ δ : ℝ} (hδ : 0 < δ) :
    memBounded γ δ 1 (1 + 1 / δ) = 0 := …(proof omitted)
```

### #38 `claim031_polynomial_stiffness_arithmetic` — PROVED — Sheet/Sonnet
```lean
/-- CLAIM 031 (arithmetic part): `M ≤ c N` and `a ≤ N²` give `3 M a ≤ 3 c N³`.
    The bound `3 M N²` itself (Lipschitz form) is `claim031_primal_field_jointly_lipschitz`, §26. -/
theorem claim031_polynomial_stiffness_arithmetic (N M c a : ℕ) (hM : M ≤ c * N) (ha : a ≤ N ^ 2) :
    3 * M * a ≤ 3 * c * N ^ 3 := …(proof omitted)
```

### #39 `claim029_exp_memory_closed_form` — PROVED — Sheet/Sonnet
```lean
/-- CLAIM 029: exact solution of the exponential-memory law at constant drift `κ = C - δ`:
    `a(t) = a₀ e^{γ κ t}` satisfies `ȧ = γ κ a`. -/
theorem claim029_exp_memory_closed_form (a₀ γ κ t : ℝ) :
    HasDerivAt (fun s : ℝ => a₀ * Real.exp (γ * κ * s))
      (γ * κ * (a₀ * Real.exp (γ * κ * t))) t := …(proof omitted)
```

### #40 `claim029_exp_superpolynomial` — PROVED — Sheet/Sonnet
```lean
/-- CLAIM 029: for every degree `k`, `e^{γκN}` dominates `(γκN)^k / k!`, i.e. exceeds every
    fixed polynomial in `N` once `γκ > 0`: exponential stiffness is super-polynomial. -/
theorem claim029_exp_superpolynomial (g N : ℝ) (hg : 0 ≤ g) (hN : 0 ≤ N) (k : ℕ) :
    (g * N) ^ k / (k.factorial : ℝ) ≤ Real.exp (g * N) := …(proof omitted)
```

### #41 `claim036_ode_step_count_polynomial` — PROVED — Sheet/Sonnet
```lean
/-- CLAIM 036 (and the arithmetic core of 028): step count `T_conv · Δt⁻¹ ≤ N^(c₁+c₂)`.
    (Indexing: the step-count theorem is sheet theorem 6; theorem 5 is the memory clamp.) -/
theorem claim036_ode_step_count_polynomial (N c₁ c₂ T_conv inv_dt : ℕ)
    (h₁ : T_conv ≤ N ^ c₁) (h₂ : inv_dt ≤ N ^ c₂) : T_conv * inv_dt ≤ N ^ (c₁ + c₂) := …(proof omitted)
```

### #42 `claim028_step_exponent` — PROVED — Sheet/Sonnet
```lean
/-- CLAIM 028 (arithmetic part): `T ≤ N^c₁`, `Δt⁻¹ ≤ N^(c₁+2c₂)`, per-step cost `≤ N²`
    give total cost `≤ N^(2c₁+2c₂+2)`. -/
theorem claim028_step_exponent (N c₁ c₂ T_conv inv_dt cost : ℕ)
    (h₁ : T_conv ≤ N ^ c₁) (h₂ : inv_dt ≤ N ^ (c₁ + 2 * c₂)) (h₃ : cost ≤ N ^ 2) :
    T_conv * inv_dt * cost ≤ N ^ (2 * c₁ + 2 * c₂ + 2) := …(proof omitted)
```

### #43 `claim028_precision_bits_not_logarithmic` — PROVED — Sheet/Sonnet
```lean
/-- CLAIM 028, precision for the linear test equation `ε' = L ε`: the amplification is `e^{L T}`, so
    if `L·T ≥ N` at least `N` guard bits are needed (`log_2 e^{LT} ≥ N`).  The matching positive result
    (`L·T ≤ c·log_e N` ⇒ amplification `≤ N^c`) is `claim028_polynomial_amplification_when_LT_logarithmic`. -/
theorem claim028_precision_bits_not_logarithmic (L T N : ℝ) (hN : 0 ≤ N) (hLT : N ≤ L * T) :
    N ≤ Real.logb 2 (Real.exp (L * T)) := …(proof omitted)
```

### #44 `claim028_linear_error_growth_solution` — PROVED — Sheet/Sonnet
```lean
/-- CLAIM 028 supporting fact: the perturbation `ε₀ e^{L t}` solves `ε' = L ε`. -/
theorem claim028_linear_error_growth_solution (ε₀ L t : ℝ) :
    HasDerivAt (fun s : ℝ => ε₀ * Real.exp (L * s)) (L * (ε₀ * Real.exp (L * t))) t := …(proof omitted)
```

### #45 `claim033_conditional_decider` — PROVED — Sheet/Sonnet
```lean
/-- CLAIM 033, logically made precise.  If a (deterministic) run `run : ℕ → Option assignment`
    is SOUND (anything it outputs satisfies `φ`) and COMPLETE within budget `T` on satisfiable
    `φ`, then "some run of ≤ T steps yields an assignment" decides satisfiability.
    The hypotheses (poly `T`, completeness on ALL satisfiable instances) are exactly the open
    part; nothing here asserts they hold for the sheet's dynamical system. -/
theorem claim033_conditional_decider {n m : ℕ} (φ : Cnf n m) (run : ℕ → Option (Fin n → Bool))
    (T : ℕ) (hsound : ∀ k a, run k = some a → φ.Sat a)
    (hcomplete : φ.Satisfiable → ∃ k ≤ T, (run k).isSome = true) :
    (∃ k ≤ T, (run k).isSome = true) ↔ φ.Satisfiable := …(proof omitted)
```

### #46 `swar_clause_unsat_lane_semantics` — PROVED — Sheet/Sonnet
```lean
/-- CLAIM 022 (semantics): lane `i < 64` of `swarClauseUnsat` is exactly "no literal true in lane i". -/
theorem swar_clause_unsat_lane_semantics (l₀ l₁ l₂ : BitVec 64) (i : ℕ) (hi : i < 64) :
    (swarClauseUnsat l₀ l₁ l₂).getLsbD i =
      (!(l₀.getLsbD i || l₁.getLsbD i || l₂.getLsbD i)) := …(proof omitted)
```

### #47 `swar_polarity_lane` — PROVED — Sheet/Sonnet
```lean
/-- CLAIM 021/022: polarity by XOR with an all-ones mask negates every lane; mask `0` keeps lanes. -/
theorem swar_polarity_lane (x : BitVec 64) (i : ℕ) (hi : i < 64) :
    ((x ^^^ BitVec.allOnes 64).getLsbD i = !(x.getLsbD i)) ∧ ((x ^^^ 0).getLsbD i = x.getLsbD i) := …(proof omitted)
```

### #48 `claim037_swar_accounting_identity` — PROVED — Sheet/Sonnet
```lean
/-- CLAIM 037 (corrected reading): the sheet's "64× speed-up identity" is the accounting identity
    `64·(m·M)/64 = m·M`; it is `projectC_thm7…`, restated here with no `let`s. -/
theorem claim037_swar_accounting_identity (m M : ℕ) : 64 * m * M / 64 = m * M := …(proof omitted)
```

### #49 `Lbc_eq_logb_e` — PROVED — Sheet/Sonnet
```lean
/-- CLAIM 002: `L_{b,c}(X) = log_e X` for every admissible pair of bases — base invariance
    (`log_e c · log_c b · log_b X = log_e X`). -/
theorem Lbc_eq_logb_e {b c : ℝ} (hb0 : 0 < b) (hb1 : b ≠ 1) (hc0 : 0 < c) (hc1 : c ≠ 1) (X : ℝ) :
    Lbc b c X = Real.logb (Real.exp 1) X := …(proof omitted)
```

### #50 `logb_ratio_base_independent` — PROVED — Sheet/Sonnet
```lean
/-- CLAIM 038: the ratio `log_b T / log_b N` does not depend on the base `b` (nor `c`). -/
theorem logb_ratio_base_independent {b c T N : ℝ} (hb0 : 0 < b) (hb1 : b ≠ 1) (hc0 : 0 < c)
    (hc1 : c ≠ 1) (hN : 1 < N) :
    Real.logb b T / Real.logb b N = Real.logb c T / Real.logb c N := …(proof omitted)
```

### #51 `degree_le_iff_logb_ratio_le` — PROVED — Sheet/Sonnet
```lean
/-- CLAIM 038: for base `b > 1`, `N > 1`, `T > 0`:  `T ≤ N^d ↔ log_b T / log_b N ≤ d`. -/
theorem degree_le_iff_logb_ratio_le {b T N d : ℝ} (hb : 1 < b) (hN : 1 < N) (hT : 0 < T) :
    T ≤ N ^ d ↔ Real.logb b T / Real.logb b N ≤ d := …(proof omitted)
```

### #52 `claim015_trap_instance_satisfiable` — PROVED — Fable
```lean
/-- [Fable] the trap instance is satisfiable: `(T,T,F)` has energy `0`. -/
theorem claim015_trap_instance_satisfiable : trapEnergy 1 1 (-1) = 0 := …(proof omitted)
```

### #53 `claim015_trap_vertex_energy` — PROVED — Fable
```lean
/-- [Fable] the all-false vertex is a non-solution: energy exactly `1` there. -/
theorem claim015_trap_vertex_energy : trapEnergy (-1) (-1) (-1) = 1 := …(proof omitted)
```

### #54 `trap_poly_aux` — PROVED — Sheet/Sonnet
```lean
theorem trap_poly_aux {u₁ u₂ u₃ : ℝ} (h₁ : 0 ≤ u₁) (h₂ : 0 ≤ u₂) (h₃ : 0 ≤ u₃)
    (k₁ : u₁ ≤ 1 / 4) (k₂ : u₂ ≤ 1 / 4) (k₃ : u₃ ≤ 1 / 4) :
    1 + (u₁ + u₂ + u₃) / 4 ≤ (1 - u₁) * (1 - u₂) * (1 - u₃) + 2 * (u₁ * (1 - u₂) * (1 - u₃))
      + 2 * ((1 - u₁) * u₂ * (1 - u₃)) + 2 * ((1 - u₁) * (1 - u₂) * u₃) := …(proof omitted)
```

### #55 `claim015_strict_nonsolution_local_minimum` — PROVED — Fable
```lean
/-- [Fable] CLAIM 015, full strength: on the whole neighbourhood `[-1,-1/2]³` of the all-false vertex
    (inside the box) the energy is `≥ 1 + Σ(1+xᵢ)/8`.  So that vertex is a STRICT local minimum of
    the naive energy with value `1 > 0` on a satisfiable instance: naive gradient descent started
    in this neighbourhood can never reach energy `0`. -/
theorem claim015_strict_nonsolution_local_minimum {x₁ x₂ x₃ : ℝ}
    (l₁ : -1 ≤ x₁) (l₂ : -1 ≤ x₂) (l₃ : -1 ≤ x₃)
    (r₁ : x₁ ≤ -1 / 2) (r₂ : x₂ ≤ -1 / 2) (r₃ : x₃ ≤ -1 / 2) :
    1 + ((1 + x₁) + (1 + x₂) + (1 + x₃)) / 8 ≤ trapEnergy x₁ x₂ x₃ := …(proof omitted)
```

### #56 `claim015_local_minimum_is_strict` — PROVED — Fable
```lean
/-- [Fable] strictness: any other point of that neighbourhood has energy strictly above `1`. -/
theorem claim015_local_minimum_is_strict {x₁ x₂ x₃ : ℝ}
    (l₁ : -1 ≤ x₁) (l₂ : -1 ≤ x₂) (l₃ : -1 ≤ x₃)
    (r₁ : x₁ ≤ -1 / 2) (r₂ : x₂ ≤ -1 / 2) (r₃ : x₃ ≤ -1 / 2)
    (hne : ¬ (x₁ = -1 ∧ x₂ = -1 ∧ x₃ = -1)) : 1 < trapEnergy x₁ x₂ x₃ := …(proof omitted)
```

### #57 `claim016_hasDerivAt_clauseEnergy_first` — PROVED — Fable
```lean
/-- [Fable] CLAIM 016: the sheet's force formula is exactly minus the weighted partial derivative:
    `d/dx₁ C̃(x₁,x₂,x₃) = -(q₁/2)·d₂·d₃`, so `forceOnFirst a … = -a · ∂C̃/∂x₁`. -/
theorem claim016_hasDerivAt_clauseEnergy_first (q₁ q₂ x₂ q₃ x₃ t : ℝ) :
    HasDerivAt (fun s : ℝ => clauseEnergyProd q₁ s q₂ x₂ q₃ x₃)
      (-(q₁ / 2) * literalDefect q₂ x₂ * literalDefect q₃ x₃) t := …(proof omitted)
```

### #58 `claim016_force_eq_neg_weighted_gradient` — PROVED — Sheet/Sonnet
```lean
theorem claim016_force_eq_neg_weighted_gradient (a q₁ q₂ x₂ q₃ x₃ : ℝ) :
    forceOnFirst a q₁ q₂ x₂ q₃ x₃ = -a * (-(q₁ / 2) * literalDefect q₂ x₂ * literalDefect q₃ x₃) := …(proof omitted)
```

### #59 `claim017_trap_force_formula` — PROVED — Fable
```lean
/-- [Fable] CLAIM 015/017 on the trap instance with memory weight `a` on the violated clause and
    weight `b` on each of the six competing clauses: the net force on `x₁` at the all-false vertex
    is `a/2 - b`.  With equal weights it points outward (`< 0`: the trap holds); as soon as the
    violated clause's memory exceeds `2b` it points inward (`> 0`: the variable is driven to flip). -/
theorem claim017_trap_force_formula (a b : ℝ) :
    forceOnFirst a 1 1 (-1) 1 (-1) + 2 * forceOnFirst b (-1) 1 (-1) 1 (-1)
      + 2 * forceOnFirst b 1 (-1) (-1) 1 (-1) + 2 * forceOnFirst b 1 1 (-1) (-1) (-1) = a / 2 - b := …(proof omitted)
```

### #60 `claim017_trap_released_by_memory_dominance` — PROVED — Sheet/Sonnet
```lean
theorem claim017_trap_released_by_memory_dominance {a b : ℝ} (h : 2 * b < a) :
    0 < forceOnFirst a 1 1 (-1) 1 (-1) + 2 * forceOnFirst b (-1) 1 (-1) 1 (-1)
      + 2 * forceOnFirst b 1 (-1) (-1) 1 (-1) + 2 * forceOnFirst b 1 1 (-1) (-1) (-1) := …(proof omitted)
```

### #61 `fin3_trichotomy` — PROVED — Sheet/Sonnet
```lean
theorem fin3_trichotomy : ∀ k k' : Fin 3, k' = k ∨ k' = k + 1 ∨ k' = k + 2 := …(proof omitted)
```

### #62 `ClauseSystem.clauseEnergy_eq_defect_mul_cofactor` — PROVED — Sheet/Sonnet
```lean
theorem ClauseSystem.clauseEnergy_eq_defect_mul_cofactor {N M : ℕ} (S : ClauseSystem N M)
    (x : Fin N → ℝ) (m : Fin M) (k : Fin 3) :
    S.clauseEnergy x m = literalDefect (S.q m k) (x (S.v m k)) * S.slotCofactor x m k := …(proof omitted)
```

### #63 `boolVertex_inBox` — PROVED — Sheet/Sonnet
```lean
theorem boolVertex_inBox {N : ℕ} {x : Fin N → ℝ} (hx : IsBoolVertex x) (i : Fin N) : InBox (x i) := …(proof omitted)
```

### #64 `ClauseSystem.slotCofactor_mem_unit` — PROVED — Sheet/Sonnet
```lean
theorem ClauseSystem.slotCofactor_mem_unit {N M : ℕ} (S : ClauseSystem N M) (hS : S.WellFormed)
    {x : Fin N → ℝ} (hx : ∀ i, InBox (x i)) (m : Fin M) (k : Fin 3) :
    0 ≤ S.slotCofactor x m k ∧ S.slotCofactor x m k ≤ 1 := …(proof omitted)
```

### #65 `ClauseSystem.all_literals_false_of_not_sat` — PROVED — Fable
```lean
/-- [Fable] at a Boolean vertex of a well-formed system a non-satisfied clause has EVERY literal false. -/
theorem ClauseSystem.all_literals_false_of_not_sat {N M : ℕ} (S : ClauseSystem N M)
    (hS : S.WellFormed) {x : Fin N → ℝ} (hx : IsBoolVertex x) {m : Fin M} (h : ¬ S.ClauseSat x m)
    (k : Fin 3) : S.q m k * x (S.v m k) = -1 := …(proof omitted)
```

### #66 `ClauseSystem.mul_force` — PROVED — Sheet/Sonnet
```lean
theorem ClauseSystem.mul_force {N M : ℕ} (S : ClauseSystem N M) (a : Fin M → ℝ) (x : Fin N → ℝ)
    (i : Fin N) :
    x i * S.force a x i
      = ∑ m, a m * ∑ k : Fin 3, x i * (if S.v m k = i then S.q m k / 2 * S.slotCofactor x m k else 0) := …(proof omitted)
```

### #67 `claim019_solution_vertex_force_outward` — PROVED — Fable
```lean
/-- [Fable] CLAIM 018/019 (⇐), system level, ALL memory weights `a ≥ 0`: at a satisfying Boolean
    vertex every force component points outward or vanishes (`x_i · F_i ≥ 0`), i.e. `x*` is a
    stationary point of the box-confined flow for every admissible memory state. -/
theorem claim019_solution_vertex_force_outward {N M : ℕ} (S : ClauseSystem N M) (hS : S.WellFormed)
    {x : Fin N → ℝ} (hx : IsBoolVertex x) (hsat : ∀ m, S.ClauseSat x m)
    {a : Fin M → ℝ} (ha : ∀ m, 0 ≤ a m) (i : Fin N) : 0 ≤ x i * S.force a x i := …(proof omitted)
```

### #68 `ClauseSystem.slot_term_le_half` — PROVED — Sheet/Sonnet
```lean
theorem ClauseSystem.slot_term_le_half {N M : ℕ} (S : ClauseSystem N M) (hS : S.WellFormed)
    {x : Fin N → ℝ} (hx : IsBoolVertex x) (m : Fin M) (k : Fin 3) (i : Fin N) :
    x i * (if S.v m k = i then S.q m k / 2 * S.slotCofactor x m k else 0) ≤ 1 / 2 := …(proof omitted)
```

### #69 `claim017_memory_dominance_forces_flip` — PROVED — Fable
```lean
/-- [Fable] CLAIM 017, system level, general `N`, `M` ("memory dominance physically forces a flip"):
    at a Boolean vertex violating clause `m₀` (with three distinct variables), once the memory weight
    of `m₀` exceeds three times the total weight of all other clauses, the force on EVERY variable of
    `m₀` points strictly inward (`x_i · F_i < 0`): each of its three spins is driven to change sign. -/
theorem claim017_memory_dominance_forces_flip {N M : ℕ} (S : ClauseSystem N M) (hS : S.WellFormed)
    {x : Fin N → ℝ} (hx : IsBoolVertex x) (m₀ : Fin M) (hviol : ¬ S.ClauseSat x m₀)
    (hinj : Function.Injective (S.v m₀)) {a : Fin M → ℝ} (ha : ∀ m, 0 ≤ a m)
    (hdom : 3 * ∑ m ∈ Finset.univ.erase m₀, a m < a m₀) (k₀ : Fin 3) :
    x (S.v m₀ k₀) * S.force a x (S.v m₀ k₀) < 0 := …(proof omitted)
```

### #70 `signVertex_isBoolVertex` — PROVED — Sheet/Sonnet
```lean
theorem signVertex_isBoolVertex {N : ℕ} (x : Fin N → ℝ) : IsBoolVertex (signVertex x) := …(proof omitted)
```

### #71 `claim019_low_energy_point_decodes_to_solution` — PROVED — Fable
```lean
/-- [Fable] CLAIM 019 (⇒), continuous version, general `N`, `M`: if EVERY clause energy is `≤ δ < 1/8`
    at some point `x` (anywhere, not only at vertices), then the sign pattern of `x` is a genuine
    satisfying assignment of the whole formula. -/
theorem claim019_low_energy_point_decodes_to_solution {N M : ℕ} (S : ClauseSystem N M)
    (hS : S.WellFormed) (x : Fin N → ℝ) {δ : ℝ} (hδ : δ < 1 / 8)
    (hE : ∀ m, S.clauseEnergy x m ≤ δ) : ∀ m, S.ClauseSat (signVertex x) m := …(proof omitted)
```

### #72 `claim019_memory_quiescent_state_decodes_to_solution` — PROVED — Fable
```lean
/-- [Fable] CLAIM 019 / sheet "ZERO non-solution fixed points", general `N`, `M`: at ANY state `(x,a)`
    with positive memory where no memory variable is still growing (`ȧ_m ≤ 0` for all `m`, exponential
    law, `γ > 0`, `δ < 1/8`), the sign pattern of `x` satisfies every clause.  In particular every
    stationary point of the coupled system decodes to a true 3-SAT solution. -/
theorem claim019_memory_quiescent_state_decodes_to_solution {N M : ℕ} (S : ClauseSystem N M)
    (hS : S.WellFormed) (x : Fin N → ℝ) (a : Fin M → ℝ) {γ δ : ℝ} (hγ : 0 < γ) (hδ : δ < 1 / 8)
    (ha : ∀ m, 0 < a m) (hq : ∀ m, memExp γ δ (S.clauseEnergy x m) (a m) ≤ 0) :
    IsBoolVertex (signVertex x) ∧ ∀ m, S.ClauseSat (signVertex x) m := …(proof omitted)
```

### #73 `claim019_unsat_instance_memory_never_rests` — PROVED — Fable
```lean
/-- [Fable] contrapositive, general `N`, `M`: on an UNSATISFIABLE instance the memory can never come
    to rest — at every state with positive memory some clause has strictly growing memory. -/
theorem claim019_unsat_instance_memory_never_rests {N M : ℕ} (S : ClauseSystem N M)
    (hS : S.WellFormed) (hunsat : ¬ ∃ y : Fin N → ℝ, IsBoolVertex y ∧ ∀ m, S.ClauseSat y m)
    (x : Fin N → ℝ) (a : Fin M → ℝ) {γ δ : ℝ} (hγ : 0 < γ) (hδ : δ < 1 / 8) (ha : ∀ m, 0 < a m) :
    ∃ m, 0 < memExp γ δ (S.clauseEnergy x m) (a m) := …(proof omitted)
```

### #74 `claim019_satisfiable_iff_memory_quiescent_state_exists` — PROVED — Fable
```lean
/-- [Fable] CLAIM 019 as an EXACT CHARACTERISATION, general `N`, `M` (`γ > 0`, `0 < δ < 1/8`):
    the formula is satisfiable  ⇔  the coupled system has a memory-quiescent state in
    `box × [1,∞)^M` (all `ȧ_m ≤ 0`, i.e. stationary for the floor-clamped memory). -/
theorem claim019_satisfiable_iff_memory_quiescent_state_exists {N M : ℕ} (S : ClauseSystem N M)
    (hS : S.WellFormed) {γ δ : ℝ} (hγ : 0 < γ) (hδ0 : 0 < δ) (hδ : δ < 1 / 8) :
    (∃ y : Fin N → ℝ, IsBoolVertex y ∧ ∀ m, S.ClauseSat y m) ↔
    (∃ (x : Fin N → ℝ) (a : Fin M → ℝ), (∀ i, InBox (x i)) ∧ (∀ m, 1 ≤ a m) ∧
        ∀ m, memExp γ δ (S.clauseEnergy x m) (a m) ≤ 0) := …(proof omitted)
```

### #75 `claim019_solution_is_rest_point_of_confined_system` — PROVED — Fable
```lean
/-- [Fable] CLAIM 019, the full stationary package at a solution, general `N`, `M`: a satisfying vertex
    with all memories at the floor `a ≡ 1` has outward-or-zero force on every spin AND non-positive
    memory drift on every clause: it is a rest point of the box/floor-confined coupled system. -/
theorem claim019_solution_is_rest_point_of_confined_system {N M : ℕ} (S : ClauseSystem N M)
    (hS : S.WellFormed) {x : Fin N → ℝ} (hx : IsBoolVertex x) (hsat : ∀ m, S.ClauseSat x m)
    {γ δ : ℝ} (hγ : 0 < γ) (hδ0 : 0 < δ) :
    (∀ i, 0 ≤ x i * S.force (fun _ => 1) x i) ∧
    (∀ m, memExp γ δ (S.clauseEnergy x m) 1 ≤ 0) := …(proof omitted)
```

### #76 `claim030_ode_solution_stays_in_interval` — PROVED — Fable
```lean
/-- [Fable] CLAIM 030 for TRUE ODE solutions: if `a : ℝ → ℝ` solves the bounded memory law
    `ȧ = γ (C(t) - δ (a - 1))` for an arbitrary clause-energy signal `C(t) ∈ [0,1]` and starts in
    `[1, 1 + 1/δ]`, then it stays in `[1, 1 + 1/δ]` for all `t ≥ 0`. -/
theorem claim030_ode_solution_stays_in_interval {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    (C a : ℝ → ℝ) (hC0 : ∀ t, 0 ≤ C t) (hC1 : ∀ t, C t ≤ 1)
    (hode : ∀ t, HasDerivAt a (memBounded γ δ (C t) (a t)) t)
    (h0 : 1 ≤ a 0) (h0' : a 0 ≤ 1 + 1 / δ) :
    ∀ t, 0 ≤ t → 1 ≤ a t ∧ a t ≤ 1 + 1 / δ := …(proof omitted)
```

### #77 `claim029_ode_solution_two_sided_exponential_bounds` — PROVED — Fable
```lean
/-- [Fable] CLAIM 029 for TRUE ODE solutions (two-sided): a non-negative solution of the exponential
    memory law `ȧ = γ a (C(t) - δ)` with `C(t) ∈ [0,1]` satisfies, for all `t ≥ 0`,
    `a(0)·e^{-γδt} ≤ a(t) ≤ a(0)·e^{γ(1-δ)t}`.  The upper bound is attained when `C ≡ 1`
    (`claim029_exp_memory_closed_form`), so exponential growth is exactly the worst case. -/
theorem claim029_ode_solution_two_sided_exponential_bounds {γ δ : ℝ} (hγ : 0 < γ)
    (C a : ℝ → ℝ) (hC0 : ∀ t, 0 ≤ C t) (hC1 : ∀ t, C t ≤ 1) (ha : ∀ t, 0 ≤ a t)
    (hode : ∀ t, HasDerivAt a (memExp γ δ (C t) (a t)) t) :
    ∀ t, 0 ≤ t → a 0 * Real.exp (-(γ * δ) * t) ≤ a t ∧ a t ≤ a 0 * Real.exp (γ * (1 - δ) * t) := …(proof omitted)
```

### #78 `claim017_exponential_memory_exceeds_any_level` — PROVED — Fable
```lean
/-- [Fable] CLAIM 017 (timing): exponential memory `a₀ e^{κ t}` with `a₀, κ > 0` exceeds ANY prescribed
    level `B` at an explicit finite time, so the dominance hypothesis of
    `claim017_memory_dominance_forces_flip` is reached in finite time at a frozen violated vertex. -/
theorem claim017_exponential_memory_exceeds_any_level {a₀ κ : ℝ} (ha : 0 < a₀) (hκ : 0 < κ) (B : ℝ) :
    ∃ T : ℝ, 0 ≤ T ∧ B < a₀ * Real.exp (κ * T) := …(proof omitted)
```

### #79 `claim030_euler_step_preserves_interval` — PROVED — Fable
```lean
/-- [Fable] CLAIM 030, discrete time: one explicit Euler step of size `h` (with `h γ δ ≤ 1`) of the
    bounded memory law maps `[1, 1 + 1/δ]` into itself.  So the Euler simulation (and its Rust
    fixed-point analogue) keeps the memory bounded for ALL step counts. -/
theorem claim030_euler_step_preserves_interval {γ δ h C a : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    (hh : 0 ≤ h) (hstep : h * γ * δ ≤ 1) (hC0 : 0 ≤ C) (hC1 : C ≤ 1)
    (ha1 : 1 ≤ a) (ha2 : a ≤ 1 + 1 / δ) :
    1 ≤ a + h * memBounded γ δ C a ∧ a + h * memBounded γ δ C a ≤ 1 + 1 / δ := …(proof omitted)
```

### #80 `claim030_euler_orbit_bounded_forever` — PROVED — Sheet/Sonnet
```lean
theorem claim030_euler_orbit_bounded_forever {γ δ h : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    (hh : 0 ≤ h) (hstep : h * γ * δ ≤ 1) (C a : ℕ → ℝ) (hC0 : ∀ n, 0 ≤ C n) (hC1 : ∀ n, C n ≤ 1)
    (hrec : ∀ n, a (n + 1) = a n + h * memBounded γ δ (C n) (a n))
    (h0 : 1 ≤ a 0) (h0' : a 0 ≤ 1 + 1 / δ) : ∀ n, 1 ≤ a n ∧ a n ≤ 1 + 1 / δ := …(proof omitted)
```

### #81 `claim028_discrete_gronwall` — PROVED — Fable
```lean
/-- [Fable] discrete Gronwall inequality: `e_{k+1} ≤ (1 + hL) e_k + hτ` implies
    `e_n ≤ (1 + hL)^n (e_0 + n h τ)` for all `n`. -/
theorem claim028_discrete_gronwall {L h τ : ℝ} (hL : 0 ≤ L) (hh : 0 ≤ h) (hτ : 0 ≤ τ)
    (e : ℕ → ℝ) (hstep : ∀ k, e (k + 1) ≤ (1 + h * L) * e k + h * τ) :
    ∀ n : ℕ, e n ≤ (1 + h * L) ^ n * (e 0 + n * h * τ) := …(proof omitted)
```

### #82 `claim028_euler_global_error_bound` — PROVED — Fable
```lean
/-- [Fable] exponential form: after `n` Euler steps of size `h` (elapsed time `T = n h`) the error is
    at most `e^{L T} (e_0 + T τ)`: the amplification factor is exactly the Gronwall factor `e^{LT}`. -/
theorem claim028_euler_global_error_bound {L h τ : ℝ} (hL : 0 ≤ L) (hh : 0 ≤ h) (hτ : 0 ≤ τ)
    (e : ℕ → ℝ) (he0 : 0 ≤ e 0) (hstep : ∀ k, e (k + 1) ≤ (1 + h * L) * e k + h * τ) (n : ℕ) :
    e n ≤ Real.exp (L * (n * h)) * (e 0 + n * h * τ) := …(proof omitted)
```

### #83 `claim028_polynomial_amplification_when_LT_logarithmic` — PROVED — Fable
```lean
/-- [Fable] CLAIM 028, the precision criterion made exact: if `L·T ≤ c · log_e N` (`N > 0`), the
    Gronwall amplification `e^{LT}` is at most `N^c` — polynomial — so `c · log_2 N` guard bits per
    variable suffice.  (Bases named: `log_e` is `Real.logb (Real.exp 1)`.) -/
theorem claim028_polynomial_amplification_when_LT_logarithmic {L T c N : ℝ} (hN : 0 < N)
    (h : L * T ≤ c * Real.logb (Real.exp 1) N) : Real.exp (L * T) ≤ N ^ c := …(proof omitted)
```

### #84 `claim033_total_cost_exponent` — PROVED — Fable
```lean
/-- [Fable] CLAIM 033 exponent bookkeeping: `T_conv ≤ N^{c₁}`, `Δt⁻¹ ≤ N^{c₁+4}`, per-step cost `≤ N²`
    give total cost `≤ N^{2c₁+6}`, the exponent stated in the sheet. -/
theorem claim033_total_cost_exponent (N c₁ T_conv inv_dt cost : ℕ)
    (h₁ : T_conv ≤ N ^ c₁) (h₂ : inv_dt ≤ N ^ (c₁ + 4)) (h₃ : cost ≤ N ^ 2) :
    T_conv * inv_dt * cost ≤ N ^ (2 * c₁ + 6) := …(proof omitted)
```

### #85 `claim038_effective_degree_is_logb_N` — PROVED — Fable
```lean
/-- [Fable] CLAIM 002/038: the effective degree is a single logarithm with VARIABLE base `N`:
    `L_{b,c}(T) / L_{b,c}(N) = log_N T`. -/
theorem claim038_effective_degree_is_logb_N {b c T N : ℝ} (hb0 : 0 < b) (hb1 : b ≠ 1) (hc0 : 0 < c)
    (hc1 : c ≠ 1) : Lbc b c T / Lbc b c N = Real.logb N T := …(proof omitted)
```

### #86 `thm10_polynomial_bounds_compose` — PROVED — Fable
```lean
/-- [Fable] THEOREM 10 strengthened to a closure law: polynomially bounded maps compose to a
    polynomially bounded map, with explicit constants (`f ≤ A·N^p`, `g ≤ B·n^q` ⇒ `g∘f ≤ B·A^q·N^{pq}`). -/
theorem thm10_polynomial_bounds_compose (f g : ℕ → ℕ) (A B p q : ℕ) (hg : Monotone g)
    (hf : ∀ N, f N ≤ A * N ^ p) (hgb : ∀ n, g n ≤ B * n ^ q) (N : ℕ) :
    g (f N) ≤ B * A ^ q * N ^ (p * q) := …(proof omitted)
```

### #87 `claim009_assignment_space_card` — PROVED — Fable
```lean
/-- [Fable] CLAIM 009: the assignment space has exactly `2^N` points. -/
theorem claim009_assignment_space_card (N : ℕ) : Fintype.card (Fin N → Bool) = 2 ^ N := …(proof omitted)
```

### #88 `thm11_self_reduction_constructs_witness` — PROVED — Fable
```lean
/-- [Fable] THEOREM 11, genuine content (self-reducibility, search-to-decision): for ANY property `P`
    of length-`n` bit strings, an oracle `O` that decides "this prefix extends to a string with `P`"
    yields, by `n` oracle calls, an explicit string with `P` whenever one exists. -/
theorem thm11_self_reduction_constructs_witness (P : List Bool → Prop) (n : ℕ) (O : List Bool → Bool)
    (hO : ∀ p, O p = true ↔ ∃ s, (p ++ s).length = n ∧ P (p ++ s)) :
    ∀ (k : ℕ) (p : List Bool), p.length + k = n → O p = true →
      P (selfReduce O k p) ∧ (selfReduce O k p).length = n := …(proof omitted)
```

### #89 `thm11_witness_from_empty_prefix` — PROVED — Sheet/Sonnet
```lean
theorem thm11_witness_from_empty_prefix (P : List Bool → Prop) (n : ℕ) (O : List Bool → Bool)
    (hO : ∀ p, O p = true ↔ ∃ s, (p ++ s).length = n ∧ P (p ++ s))
    (hex : ∃ s : List Bool, s.length = n ∧ P s) :
    P (selfReduce O n []) ∧ (selfReduce O n []).length = n := …(proof omitted)
```

### #90 `Clause3.card_all` — PROVED — Sheet/Sonnet
```lean
theorem Clause3.card_all (n : ℕ) : Fintype.card (Clause3 n) = 8 * n ^ 3 := …(proof omitted)
```

### #91 `Clause3.card_violated` — PROVED — Fable
```lean
/-- [Fable] for a fixed assignment exactly `n³` of the `8n³` clauses are violated
    (the negation pattern must equal `a ∘ v`): the "1-in-8" of the sheet's planted generator. -/
theorem Clause3.card_violated {n : ℕ} (a : Fin n → Bool) :
    (Finset.univ.filter fun c : Clause3 n => ¬ c.holds a).card = n ^ 3 := …(proof omitted)
```

### #92 `Clause3.card_holds` — PROVED — Sheet/Sonnet
```lean
theorem Clause3.card_holds {n : ℕ} (a : Fin n → Bool) :
    (Finset.univ.filter fun c : Clause3 n => c.holds a).card = 7 * n ^ 3 := …(proof omitted)
```

### #93 `Formula3.card_satBy` — PROVED — Fable
```lean
/-- [Fable] for a fixed assignment exactly `(7n³)^m` formulas are satisfied by it. -/
theorem Formula3.card_satBy {n m : ℕ} (a : Fin n → Bool) :
    (Finset.univ.filter fun F : Formula3 n m => F.satBy a).card = (7 * n ^ 3) ^ m := …(proof omitted)
```

### #94 `Formula3.card_all` — PROVED — Sheet/Sonnet
```lean
theorem Formula3.card_all (n m : ℕ) : Fintype.card (Formula3 n m) = (8 * n ^ 3) ^ m := …(proof omitted)
```

### #95 `claim040_first_moment_bound` — PROVED — Fable
```lean
/-- [Fable] FIRST-MOMENT BOUND, exact and for ALL `n`, `m`: the number of satisfiable width-3 formulas
    with `m` clauses over `n` variables is at most `2^n · (7n³)^m`, out of `(8n³)^m` formulas. -/
theorem claim040_first_moment_bound (n m : ℕ) :
    (Finset.univ.filter fun F : Formula3 n m => F.satisfiable).card ≤ 2 ^ n * (7 * n ^ 3) ^ m := …(proof omitted)
```

### #96 `claim040_satisfiable_fraction_bound` — PROVED — Fable
```lean
/-- [Fable] density form, ALL `n`, `m`: `#satisfiable · 8^m ≤ 2^n · 7^m · #all`, i.e. the satisfiable
    fraction is at most `2^n (7/8)^m`. -/
theorem claim040_satisfiable_fraction_bound (n m : ℕ) :
    (Finset.univ.filter fun F : Formula3 n m => F.satisfiable).card * 8 ^ m
      ≤ 2 ^ n * 7 ^ m * Fintype.card (Formula3 n m) := …(proof omitted)
```

### #97 `first_moment_numeric` — PROVED — Sheet/Sonnet
```lean
theorem first_moment_numeric : 32 * 7 ^ 26 < 8 ^ 26 := …(proof omitted)
```

### #98 `claim040_density_5_2_satisfiable_fraction_decays` — PROVED — Fable
```lean
/-- [Fable] INFINITE FAMILY (all `t`): at clause density `α = 26/5 = 5.2` (`n = 5t`, `m = 26t`) the
    satisfiable fraction is at most `ρ^t` with `ρ = 32·7²⁶/8²⁶ < 1`: it decays exponentially in `t`.
    Hence the satisfiability threshold of this model lies below 5.2 (the sheet's 4.267 is consistent). -/
theorem claim040_density_5_2_satisfiable_fraction_decays (t : ℕ) :
    (Finset.univ.filter fun F : Formula3 (5 * t) (26 * t) => F.satisfiable).card * (8 ^ 26) ^ t
      ≤ (32 * 7 ^ 26) ^ t * Fintype.card (Formula3 (5 * t) (26 * t)) := …(proof omitted)
```

### #99 `claim007_xorsat_solutions_closed_under_triple_sum` — PROVED — Fable
```lean
/-- [Fable] XOR-SAT solution sets are AFFINE over GF(2): the sum of any three solutions of `A x = b`
    is again a solution (all sizes).  This is the global structure Gaussian elimination exploits. -/
theorem claim007_xorsat_solutions_closed_under_triple_sum {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) (b : Fin m → ZMod 2) (x y z : Fin n → ZMod 2)
    (hx : A.mulVec x = b) (hy : A.mulVec y = b) (hz : A.mulVec z = b) :
    A.mulVec (x + y + z) = b := …(proof omitted)
```

### #100 `claim007_3sat_solutions_not_closed_under_triple_sum` — PROVED — Fable
```lean
/-- [Fable] 3-SAT solution sets are NOT affine: for the single clause `x₁ ∨ x₂ ∨ x₃` the assignments
    `110`, `101`, `011` are solutions but their GF(2)-sum `000` is not. -/
theorem claim007_3sat_solutions_not_closed_under_triple_sum :
    ∃ x y z : Fin 3 → Bool, (∃ k, x k = true) ∧ (∃ k, y k = true) ∧ (∃ k, z k = true) ∧
      ¬ ∃ k, (xor (xor (x k) (y k)) (z k)) = true := …(proof omitted)
```

### #101 `claim039_phase_register_range` — PROVED — Fable
```lean
/-- [Fable] CLAIM 039/023: after every update the phase register lies in `[-1024, 1024]`, hence inside
    the sheet's stated range `[-4096, +4096]` and inside a signed 16-bit register. -/
theorem claim039_phase_register_range (x v : ℤ) :
    -1024 ≤ rustPhaseUpdate x v ∧ rustPhaseUpdate x v ≤ 1024 ∧
    -4096 ≤ rustPhaseUpdate x v ∧ rustPhaseUpdate x v ≤ 4096 ∧
    -32768 ≤ rustPhaseUpdate x v ∧ rustPhaseUpdate x v ≤ 32767 := …(proof omitted)
```

### #102 `claim039_memory_register_invariant` — PROVED — Fable
```lean
/-- [Fable] CLAIM 039: the clause memory stays in `[256, 16384]` under BOTH Rust update rules, for every
    increment — the bounded-stiffness clamp holds for all time steps. -/
theorem claim039_memory_register_invariant (am incr : ℤ) (h1 : 256 ≤ am) (h2 : am ≤ 16384) :
    (256 ≤ rustMemInflate am incr ∧ rustMemInflate am incr ≤ 16384) ∧
    (256 ≤ rustMemRelax am ∧ rustMemRelax am ≤ 16384) := …(proof omitted)
```

### #103 `claim039_memory_dynamic_range` — PROVED — Fable
```lean
/-- [Fable] the dynamic range of the Rust memory is the fixed constant `16384 / 256 = 64 = 2^6`,
    independent of `N` (so it is `≤ N²` as soon as `N ≥ 8`, matching CLAIM 030's window `[1, N²]`). -/
theorem claim039_memory_dynamic_range (N : ℕ) (hN : 8 ≤ N) : 16384 / 256 = 64 ∧ 64 ≤ N ^ 2 := …(proof omitted)
```

### #104 `swar_foldl_lane` — PROVED — Sheet/Sonnet
```lean
theorem swar_foldl_lane (cs : List (BitVec 64 × BitVec 64 × BitVec 64)) (acc : BitVec 64) (i : ℕ)
    (hi : i < 64) :
    (cs.foldl (fun acc c => acc ||| swarClauseUnsat c.1 c.2.1 c.2.2) acc).getLsbD i
      = (acc.getLsbD i || cs.any fun c => !(c.1.getLsbD i || c.2.1.getLsbD i || c.2.2.getLsbD i)) := …(proof omitted)
```

### #105 `claim022_swar_formula_lane_semantics` — PROVED — Fable
```lean
/-- [Fable] CLAIM 022 at FORMULA level, any number of clauses: lane `i` of the accumulated mask is set
    iff trajectory `i` violates some clause; so lane `i` is a satisfying assignment iff its bit is `0`.
    One pass of word operations checks 64 assignments exactly. -/
theorem claim022_swar_formula_lane_semantics (cs : List (BitVec 64 × BitVec 64 × BitVec 64)) (i : ℕ)
    (hi : i < 64) :
    (swarFormulaUnsat cs).getLsbD i = false ↔
      ∀ c ∈ cs, (c.1.getLsbD i || c.2.1.getLsbD i || c.2.2.getLsbD i) = true := …(proof omitted)
```

### #106 `prod_diff_bound` — PROVED — Sheet/Sonnet
```lean
theorem prod_diff_bound {a b a' b' η : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (ha0' : 0 ≤ a') (ha1' : a' ≤ 1)
    (hA : |a - a'| ≤ η) (hB : |b - b'| ≤ η) : |a * b - a' * b'| ≤ 2 * η := …(proof omitted)
```

### #107 `literalDefect_diff` — PROVED — Sheet/Sonnet
```lean
theorem literalDefect_diff {q x y ε : ℝ} (hq : IsPolarity q) (h : |x - y| ≤ ε) :
    |literalDefect q x - literalDefect q y| ≤ ε / 2 := …(proof omitted)
```

### #108 `ClauseSystem.slotCofactor_lipschitz` — PROVED — Sheet/Sonnet
```lean
theorem ClauseSystem.slotCofactor_lipschitz {N M : ℕ} (S : ClauseSystem N M) (hS : S.WellFormed)
    {x y : Fin N → ℝ} (hx : ∀ i, InBox (x i)) (hy : ∀ i, InBox (y i)) {ε : ℝ}
    (hxy : ∀ i, |x i - y i| ≤ ε) (m : Fin M) (k : Fin 3) :
    |S.slotCofactor x m k - S.slotCofactor y m k| ≤ ε := …(proof omitted)
```

### #109 `claim031_force_lipschitz` — PROVED — Fable
```lean
/-- [Fable] CLAIM 031, general `N`, `M`: with memory weights bounded by `A` the force field is Lipschitz
    in `x` on the box with constant `(3/2)·M·A` (sup norm): `|F_i(x) - F_i(y)| ≤ (3/2)·M·A·‖x-y‖∞`. -/
theorem claim031_force_lipschitz {N M : ℕ} (S : ClauseSystem N M) (hS : S.WellFormed)
    {x y : Fin N → ℝ} (hx : ∀ i, InBox (x i)) (hy : ∀ i, InBox (y i)) {ε A : ℝ} (hε : 0 ≤ ε)
    (hxy : ∀ i, |x i - y i| ≤ ε) {a : Fin M → ℝ} (ha : ∀ m, |a m| ≤ A) (i : Fin N) :
    |S.force a x i - S.force a y i| ≤ 3 / 2 * M * A * ε := …(proof omitted)
```

### #110 `claim031_force_lipschitz_three_M_N_sq` — PROVED — Fable
```lean
/-- [Fable] CLAIM 031 in the sheet's own form: with `a_m ∈ [-N², N²]` the Lipschitz constant of the
    force field is at most `3·M·N²` — polynomial in `N` whenever `M` is. -/
theorem claim031_force_lipschitz_three_M_N_sq {N M : ℕ} (S : ClauseSystem N M) (hS : S.WellFormed)
    {x y : Fin N → ℝ} (hx : ∀ i, InBox (x i)) (hy : ∀ i, InBox (y i)) {ε : ℝ} (hε : 0 ≤ ε)
    (hxy : ∀ i, |x i - y i| ≤ ε) {a : Fin M → ℝ} (ha : ∀ m, |a m| ≤ (N : ℝ) ^ 2) (i : Fin N) :
    |S.force a x i - S.force a y i| ≤ 3 * M * (N : ℝ) ^ 2 * ε := …(proof omitted)
```

### #111 `claim019_exact_symmetric_trajectory` — PROVED — Fable
```lean
/-- [Fable] On the satisfiable instance `(x₁∨x₂∨x₃) ∧ (¬x₁∨¬x₂∨¬x₃)` the curve `x(t) ≡ 0`,
    `a₁(t) = a₂(t) = a₀·e^{γ(1/8-δ)t}` is an EXACT solution of the coupled exponential-memory system:
    the two clause forces cancel for all time while both memories obey `ȧ = γ a (C̃ - δ)`, and the
    total energy stays `1/4`.  Convergence statements for this system therefore concern initial data
    off this symmetric set. -/
theorem claim019_exact_symmetric_trajectory (a₀ γ δ t : ℝ) :
    (forceOnFirst (a₀ * Real.exp (γ * (1 / 8 - δ) * t)) 1 1 0 1 0
        + forceOnFirst (a₀ * Real.exp (γ * (1 / 8 - δ) * t)) (-1) (-1) 0 (-1) 0 = 0) ∧
    HasDerivAt (fun s : ℝ => a₀ * Real.exp (γ * (1 / 8 - δ) * s))
      (memExp γ δ (clauseEnergyProd 1 0 1 0 1 0) (a₀ * Real.exp (γ * (1 / 8 - δ) * t))) t ∧
    HasDerivAt (fun s : ℝ => a₀ * Real.exp (γ * (1 / 8 - δ) * s))
      (memExp γ δ (clauseEnergyProd (-1) 0 (-1) 0 (-1) 0) (a₀ * Real.exp (γ * (1 / 8 - δ) * t))) t ∧
    clauseEnergyProd 1 0 1 0 1 0 + clauseEnergyProd (-1) 0 (-1) 0 (-1) 0 = 1 / 4 := …(proof omitted)
```

### #112 `ClauseSystem.clauseEnergy_nonneg_of_inBox` — PROVED — Sheet/Sonnet
```lean
theorem ClauseSystem.clauseEnergy_nonneg_of_inBox {N M : ℕ} (S : ClauseSystem N M) (hS : S.WellFormed)
    {x : Fin N → ℝ} (hx : ∀ i, InBox (x i)) (m : Fin M) : 0 ≤ S.clauseEnergy x m := …(proof omitted)
```

### #113 `claim035_vertex_energy_counts_violated_clauses` — PROVED — Fable
```lean
/-- [Fable] CLAIM 035 sharpened, general `N`, `M`: at every Boolean vertex the total energy EQUALS the
    number of violated clauses.  (So minimising the energy over vertices is exactly MAX-3-SAT.) -/
theorem claim035_vertex_energy_counts_violated_clauses {N M : ℕ} (S : ClauseSystem N M)
    (hS : S.WellFormed) {x : Fin N → ℝ} (hx : IsBoolVertex x) :
    S.totalEnergy x = ((Finset.univ.filter fun m => ¬ S.ClauseSat x m).card : ℝ) := …(proof omitted)
```

### #114 `claim033_energy_below_eighth_decodes_to_solution` — PROVED — Fable
```lean
/-- [Fable] THE 1/8 ENERGY GAP, general `N`, `M`: if the total energy is below `1/8` at ANY point of the
    box, the sign pattern of that point satisfies the whole formula.  A simulation may therefore stop
    and decode as soon as the monitored energy drops below `1/8` — no need to reach a vertex. -/
theorem claim033_energy_below_eighth_decodes_to_solution {N M : ℕ} (S : ClauseSystem N M)
    (hS : S.WellFormed) {x : Fin N → ℝ} (hx : ∀ i, InBox (x i)) (hE : S.totalEnergy x < 1 / 8) :
    IsBoolVertex (signVertex x) ∧ ∀ m, S.ClauseSat (signVertex x) m := …(proof omitted)
```

### #115 `claim033_unsat_instance_energy_gap` — PROVED — Fable
```lean
/-- [Fable] equivalently, general `N`, `M`: an UNSATISFIABLE instance has total energy `≥ 1/8` at EVERY
    point of the box — a uniform, size-independent energy certificate of unsatisfiability. -/
theorem claim033_unsat_instance_energy_gap {N M : ℕ} (S : ClauseSystem N M) (hS : S.WellFormed)
    (hunsat : ¬ ∃ y : Fin N → ℝ, IsBoolVertex y ∧ ∀ m, S.ClauseSat y m)
    {x : Fin N → ℝ} (hx : ∀ i, InBox (x i)) : 1 / 8 ≤ S.totalEnergy x := …(proof omitted)
```

### #116 `claim033_satisfiable_iff_energy_dips_below_eighth` — PROVED — Fable
```lean
/-- [Fable] CLAIM 032/033 as an exact criterion, general `N`, `M`: satisfiable ⇔ the energy takes a
    value below `1/8` somewhere in the box.  Deciding 3-SAT is thus EQUIVALENT to deciding whether
    `inf_box Σ C̃_m < 1/8`. -/
theorem claim033_satisfiable_iff_energy_dips_below_eighth {N M : ℕ} (S : ClauseSystem N M)
    (hS : S.WellFormed) :
    (∃ y : Fin N → ℝ, IsBoolVertex y ∧ ∀ m, S.ClauseSat y m) ↔
    (∃ x : Fin N → ℝ, (∀ i, InBox (x i)) ∧ S.totalEnergy x < 1 / 8) := …(proof omitted)
```

### #117 `claim033_any_trajectory_decoder_sound` — PROVED — Fable
```lean
/-- [Fable] CLAIM 033, run-time form: for ANY trajectory (continuous flow sampled, Euler orbit, or
    the Rust integer orbit rescaled into the box) the first time the energy is below `1/8` yields a
    verified solution by decoding signs.  Soundness of the decoder needs NO convergence hypothesis. -/
theorem claim033_any_trajectory_decoder_sound {N M : ℕ} (S : ClauseSystem N M) (hS : S.WellFormed)
    (traj : ℕ → Fin N → ℝ) (hbox : ∀ k i, InBox (traj k i)) (T : ℕ)
    (hreach : ∃ k ≤ T, S.totalEnergy (traj k) < 1 / 8) :
    ∃ k ≤ T, ∀ m, S.ClauseSat (signVertex (traj k)) m := …(proof omitted)
```

### #118 `claim005_time_rescaling` — PROVED — Fable
```lean
/-- [Fable] if `y` solves `ẏ = F(y)` then `z(s) = y(c·s)` solves `ż = c·F(z)`, in any normed space. -/
theorem claim005_time_rescaling {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (y : ℝ → E) (hy : ∀ t, HasDerivAt y (F (y t)) t) (c t : ℝ) :
    HasDerivAt (fun s => y (c * s)) (c • F (y (c * t))) t := …(proof omitted)
```

### #119 `claim005_convergence_time_scales_inversely` — PROVED — Fable
```lean
/-- [Fable] consequence: a flow that reaches a state at time `T` is matched by the `c`-times-faster flow
    `ż = c·F(z)` reaching the SAME state at time `T/c`.  Continuous convergence time alone can be made
    as small as desired; what cannot be rescaled away is `T × (size of the vector field)` — exactly the
    stiffness quantity `L·T` that governs the Turing-machine cost in CLAIMS 005/027/028. -/
theorem claim005_convergence_time_scales_inversely {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (y : ℝ → E) (hy : ∀ t, HasDerivAt y (F (y t)) t) {c : ℝ} (hc : c ≠ 0) (T : ℝ) :
    (∀ t, HasDerivAt (fun s => y (c * s)) (c • F (y (c * t))) t) ∧ (fun s => y (c * s)) (T / c) = y T := …(proof omitted)
```

### #120 `claim005_time_times_stiffness_invariant` — PROVED — Fable
```lean
/-- [Fable] the product `(time) × (Lipschitz constant)` is invariant under that rescaling. -/
theorem claim005_time_times_stiffness_invariant {c T L : ℝ} (hc : c ≠ 0) :
    (T / c) * (c * L) = T * L := …(proof omitted)
```

### #121 `claim040_planted_formula_satisfiable` — PROVED — Fable
```lean
/-- [Fable] CLAIM 040: the planted generator's acceptance rule ("keep a clause iff the hidden assignment
    satisfies it") produces satisfiable formulas, for all sizes. -/
theorem claim040_planted_formula_satisfiable {n m : ℕ} (planted : Fin n → Bool) (F : Formula3 n m)
    (haccept : ∀ j, (F j).holds planted) : F.satisfiable := …(proof omitted)
```

### #122 `claim040_planted_sample_space_card` — PROVED — Fable
```lean
/-- [Fable] and the generator's sample space has exactly `(7n³)^m` formulas (7 of every 8 sign patterns). -/
theorem claim040_planted_sample_space_card {n m : ℕ} (planted : Fin n → Bool) :
    (Finset.univ.filter fun F : Formula3 n m => F.satBy planted).card = (7 * n ^ 3) ^ m := …(proof omitted)
```

### #123 `claim007_xorsat_solution_count_is_power_of_two` — PROVED — Fable
```lean
/-- [Fable] CLAIM 007 / XOR-SAT, all sizes: a solvable XOR-SAT system has exactly `2^d` solutions, where
    `d` is the GF(2)-dimension of the kernel of `A`.  (3-SAT solution counts obey no such law:
    one clause on 3 variables has 7 solutions.) -/
theorem claim007_xorsat_solution_count_is_power_of_two {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) (b : Fin m → ZMod 2)
    (x₀ : Fin n → ZMod 2) (h₀ : A.mulVec x₀ = b) :
    Fintype.card {x : Fin n → ZMod 2 // A.mulVec x = b}
      = 2 ^ Module.finrank (ZMod 2) (LinearMap.ker A.mulVecLin) := …(proof omitted)
```

### #124 `claim007_single_3sat_clause_has_seven_solutions` — PROVED — Sheet/Sonnet
```lean
theorem claim007_single_3sat_clause_has_seven_solutions :
    (Finset.univ.filter fun x : Fin 3 → Bool => ∃ k, x k = true).card = 7 := …(proof omitted)
```

### #125 `ClauseSystem.slot_term_abs_le_half` — PROVED — Sheet/Sonnet
```lean
theorem ClauseSystem.slot_term_abs_le_half {N M : ℕ} (S : ClauseSystem N M) (hS : S.WellFormed)
    {x : Fin N → ℝ} (hx : ∀ i, InBox (x i)) (m : Fin M) (k : Fin 3) (i : Fin N) :
    |(if S.v m k = i then S.q m k / 2 * S.slotCofactor x m k else 0)| ≤ 1 / 2 := …(proof omitted)
```

### #126 `claim031_force_lipschitz_in_memory` — PROVED — Fable
```lean
/-- [Fable] CLAIM 031 (memory block), general `N`, `M`: the force field is Lipschitz in the memory vector
    with constant `(3/2)·M`: `|F_i(x,a) - F_i(x,a')| ≤ (3/2)·M·‖a-a'‖∞`. -/
theorem claim031_force_lipschitz_in_memory {N M : ℕ} (S : ClauseSystem N M) (hS : S.WellFormed)
    {x : Fin N → ℝ} (hx : ∀ i, InBox (x i)) {η : ℝ} {a a' : Fin M → ℝ}
    (haa : ∀ m, |a m - a' m| ≤ η) (i : Fin N) :
    |S.force a x i - S.force a' x i| ≤ 3 / 2 * M * η := …(proof omitted)
```

### #127 `claim031_primal_field_jointly_lipschitz` — PROVED — Fable
```lean
/-- [Fable] CLAIM 031, the whole primal block, general `N`, `M`: for states `(x,a)`, `(y,a')` with spins in
    the box, memories bounded by `A ≥ 1`, and `‖x-y‖∞, ‖a-a'‖∞ ≤ ε`:
    `|F_i(x,a) - F_i(y,a')| ≤ 3·M·A·ε`.  With `A = N²` this is the sheet's constant `3·M·N²`. -/
theorem claim031_primal_field_jointly_lipschitz {N M : ℕ} (S : ClauseSystem N M) (hS : S.WellFormed)
    {x y : Fin N → ℝ} (hx : ∀ i, InBox (x i)) (hy : ∀ i, InBox (y i)) {ε A : ℝ} (hε : 0 ≤ ε)
    (hA : 1 ≤ A) (hxy : ∀ i, |x i - y i| ≤ ε) {a a' : Fin M → ℝ} (ha : ∀ m, |a m| ≤ A)
    (haa : ∀ m, |a m - a' m| ≤ ε) (i : Fin N) :
    |S.force a x i - S.force a' y i| ≤ 3 * M * A * ε := …(proof omitted)
```

### #128 `claim031_clause_energy_lipschitz` — PROVED — Fable
```lean
/-- [Fable] clause energies are Lipschitz on the box with constant `3/2` (sup norm), general `N`, `M`. -/
theorem claim031_clause_energy_lipschitz {N M : ℕ} (S : ClauseSystem N M) (hS : S.WellFormed)
    {x y : Fin N → ℝ} (hx : ∀ i, InBox (x i)) (hy : ∀ i, InBox (y i)) {ε : ℝ}
    (hxy : ∀ i, |x i - y i| ≤ ε) (m : Fin M) :
    |S.clauseEnergy x m - S.clauseEnergy y m| ≤ 3 / 2 * ε := …(proof omitted)
```

### #129 `claim031_memory_field_lipschitz` — PROVED — Fable
```lean
/-- [Fable] CLAIM 031 (dual block), general `N`, `M`: the bounded memory law is Lipschitz with constant
    `γ(3/2 + δ)` — independent of `N` and `M`. -/
theorem claim031_memory_field_lipschitz {N M : ℕ} (S : ClauseSystem N M) (hS : S.WellFormed)
    {x y : Fin N → ℝ} (hx : ∀ i, InBox (x i)) (hy : ∀ i, InBox (y i)) {ε γ δ : ℝ}
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hxy : ∀ i, |x i - y i| ≤ ε) {a a' : Fin M → ℝ}
    (haa : ∀ m, |a m - a' m| ≤ ε) (m : Fin M) :
    |memBounded γ δ (S.clauseEnergy x m) (a m) - memBounded γ δ (S.clauseEnergy y m) (a' m)|
      ≤ γ * (3 / 2 + δ) * ε := …(proof omitted)
```

### #130 `claim030_interval_inside_one_to_N_sq` — PROVED — Fable
```lean
/-- [Fable] CLAIM 030: the invariant interval `[1, 1 + 1/δ]` sits inside the sheet's window `[1, N²]`
    exactly when `δ ≥ 1/(N² - 1)`. -/
theorem claim030_interval_inside_one_to_N_sq {δ N : ℝ} (hδ : 0 < δ) (hN : 1 < N ^ 2) :
    1 + 1 / δ ≤ N ^ 2 ↔ 1 / (N ^ 2 - 1) ≤ δ := …(proof omitted)
```

### #131 `PolyBounded.mul` — PROVED — Sheet/Sonnet
```lean
theorem PolyBounded.mul {f g : ℕ → ℕ} (hf : PolyBounded f) (hg : PolyBounded g) :
    PolyBounded fun N => f N * g N := …(proof omitted)
```

### #132 `PolyBounded.add` — PROVED — Sheet/Sonnet
```lean
theorem PolyBounded.add {f g : ℕ → ℕ} (hf : PolyBounded f) (hg : PolyBounded g) :
    PolyBounded fun N => f N + g N := …(proof omitted)
```

### #133 `PolyBounded.pow` — PROVED — Sheet/Sonnet
```lean
theorem PolyBounded.pow {f : ℕ → ℕ} (hf : PolyBounded f) (k : ℕ) : PolyBounded fun N => f N ^ k := …(proof omitted)
```

### #134 `claim028_C1_and_C2_give_polynomial_total_cost` — PROVED — Fable
```lean
/-- [Fable] CLAIMS 025–028 bridge in predicate form: if the convergence time (C1), the stiffness (C2)
    and the per-step cost are polynomially bounded, so is the total Turing-machine cost
    `T_conv · (T_conv · L²) · cost` (step count `T/Δt` with `Δt⁻¹ = T·L²`). -/
theorem claim028_C1_and_C2_give_polynomial_total_cost {T L cost : ℕ → ℕ} (hT : PolyBounded T)
    (hL : PolyBounded L) (hcost : PolyBounded cost) :
    PolyBounded fun N => T N * (T N * L N ^ 2) * cost N := …(proof omitted)
```

### #135 `Formula3.toSystem_wellFormed` — PROVED — Sheet/Sonnet
```lean
theorem Formula3.toSystem_wellFormed {n m : ℕ} (F : Formula3 n m) : F.toSystem.WellFormed := …(proof omitted)
```

### #136 `spinOf_isBoolVertex` — PROVED — Sheet/Sonnet
```lean
theorem spinOf_isBoolVertex {n : ℕ} (a : Fin n → Bool) : IsBoolVertex (spinOf a) := …(proof omitted)
```

### #137 `Formula3.clauseSat_spinOf_iff` — PROVED — Sheet/Sonnet
```lean
theorem Formula3.clauseSat_spinOf_iff {n m : ℕ} (F : Formula3 n m) (a : Fin n → Bool) (j : Fin m) :
    F.toSystem.ClauseSat (spinOf a) j ↔ (F j).holds a := …(proof omitted)
```

### #138 `Formula3.satisfiable_iff_vertex` — PROVED — Fable
```lean
/-- [Fable] CLAIM 011: Boolean satisfiability of `F` is exactly spin-vertex satisfiability of its system. -/
theorem Formula3.satisfiable_iff_vertex {n m : ℕ} (F : Formula3 n m) :
    F.satisfiable ↔ ∃ y : Fin n → ℝ, IsBoolVertex y ∧ ∀ j, F.toSystem.ClauseSat y j := …(proof omitted)
```

### #139 `headline_satisfiable_iff_energy_below_eighth` — PROVED — Fable
```lean
/-- [Fable] HEADLINE 1 (all `n`, `m`): a Boolean 3-CNF `F` is satisfiable  ⇔  its continuous energy
    `Σ_m C̃_m` takes a value below `1/8` somewhere in the box `[-1,1]^n`. -/
theorem headline_satisfiable_iff_energy_below_eighth {n m : ℕ} (F : Formula3 n m) :
    F.satisfiable ↔ ∃ x : Fin n → ℝ, (∀ i, InBox (x i)) ∧ F.toSystem.totalEnergy x < 1 / 8 := …(proof omitted)
```

### #140 `headline_satisfiable_iff_memory_quiescent` — PROVED — Fable
```lean
/-- [Fable] HEADLINE 2 (all `n`, `m`; `γ > 0`, `0 < δ < 1/8`): `F` is satisfiable  ⇔  the coupled
    wave-memory system of `F` has a memory-quiescent state in `box × [1,∞)^m`. -/
theorem headline_satisfiable_iff_memory_quiescent {n m : ℕ} (F : Formula3 n m) {γ δ : ℝ}
    (hγ : 0 < γ) (hδ0 : 0 < δ) (hδ : δ < 1 / 8) :
    F.satisfiable ↔ ∃ (x : Fin n → ℝ) (a : Fin m → ℝ), (∀ i, InBox (x i)) ∧ (∀ j, 1 ≤ a j) ∧
        ∀ j, memExp γ δ (F.toSystem.clauseEnergy x j) (a j) ≤ 0 := …(proof omitted)
```

### #141 `headline_decoded_assignment_satisfies` — PROVED — Fable
```lean
/-- [Fable] HEADLINE 3 (all `n`, `m`): an explicit, checkable Boolean witness is read off from ANY point of
    the box with energy below `1/8`: the assignment "`x_i > 0`". -/
theorem headline_decoded_assignment_satisfies {n m : ℕ} (F : Formula3 n m) {x : Fin n → ℝ}
    (hx : ∀ i, InBox (x i)) (hE : F.toSystem.totalEnergy x < 1 / 8) :
    F.satBy (fun i => decide (0 < x i)) := …(proof omitted)
```

### #142 `headline_unsat_energy_gap` — PROVED — Fable
```lean
/-- [Fable] HEADLINE 4 (all `n`, `m`): on an unsatisfiable `F` the energy is at least `1/8` on the whole box. -/
theorem headline_unsat_energy_gap {n m : ℕ} (F : Formula3 n m) (hF : ¬ F.satisfiable)
    {x : Fin n → ℝ} (hx : ∀ i, InBox (x i)) : 1 / 8 ≤ F.toSystem.totalEnergy x := …(proof omitted)
```

### #143 `clauseEnergy_update_affine` — PROVED — Sonnet
```lean
/-- [Sonnet] EUREKA 28.1 (all `N`,`M`): with distinct variables per clause, each clause energy is an
    AFFINE function of any single coordinate (the polynomial is multilinear). -/
theorem clauseEnergy_update_affine {N M : ℕ} (S : ClauseSystem N M) (hS : S.Distinct)
    (x : Fin N → ℝ) (i : Fin N) (m : Fin M) :
    ∃ A B : ℝ, ∀ t, S.clauseEnergy (Function.update x i t) m = A + B * t := …(proof omitted)
```

### #144 `totalEnergy_update_affine` — PROVED — Sonnet
```lean
/-- [Sonnet] EUREKA 28.2: the TOTAL energy is affine in each coordinate. -/
theorem totalEnergy_update_affine {N M : ℕ} (S : ClauseSystem N M) (hS : S.Distinct)
    (x : Fin N → ℝ) (i : Fin N) :
    ∃ A B : ℝ, ∀ t, S.totalEnergy (Function.update x i t) = A + B * t := …(proof omitted)
```

### #145 `exists_endpoint_le` — PROVED — Sonnet
```lean
/-- [Sonnet] an affine function on `[-1,1]` is beaten (weakly) by one of its endpoints. -/
theorem exists_endpoint_le (A B t : ℝ) (ht : InBox t) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ A + B * s ≤ A + B * t := …(proof omitted)
```

### #146 `rounding_to_vertex` — PROVED — Sonnet
```lean
/-- [Sonnet] EUREKA 28.3 (rounding lemma, all `N`,`M`): for distinct-variable systems every point of
    the box can be rounded, coordinate by coordinate, to a Boolean vertex WITHOUT INCREASING the energy. -/
theorem rounding_to_vertex {N M : ℕ} (S : ClauseSystem N M) (hS : S.Distinct)
    {x : Fin N → ℝ} (hx : ∀ i, InBox (x i)) :
    ∃ y : Fin N → ℝ, IsBoolVertex y ∧ S.totalEnergy y ≤ S.totalEnergy x := …(proof omitted)
```

### #147 `eureka_gap_one` — PROVED — Sonnet
```lean
/-- [Sonnet] EUREKA 28.4 — the GAP IS ONE (all `N`,`M`; distinct variables, well-formed): if the energy
    is `< 1` anywhere in the box then a Boolean vertex satisfies EVERY clause.  (Fable's gap was `1/8`.) -/
theorem eureka_gap_one {N M : ℕ} (S : ClauseSystem N M) (hS : S.Distinct) (hW : S.WellFormed)
    {x : Fin N → ℝ} (hx : ∀ i, InBox (x i)) (hE : S.totalEnergy x < 1) :
    ∃ y : Fin N → ℝ, IsBoolVertex y ∧ ∀ m, S.ClauseSat y m := …(proof omitted)
```

### #148 `eureka_box_min_at_vertex` — PROVED — Sonnet
```lean
/-- [Sonnet] EUREKA 28.5 (box minimum = vertex minimum = MAX-SAT, all `N`,`M`): for distinct-variable
    systems the minimum of the continuous energy over the whole box is attained at a Boolean vertex. -/
theorem eureka_box_min_at_vertex {N M : ℕ} (S : ClauseSystem N M) (hS : S.Distinct) :
    ∃ y : Fin N → ℝ, IsBoolVertex y ∧ ∀ x : Fin N → ℝ, (∀ i, InBox (x i)) → S.totalEnergy y ≤ S.totalEnergy x := …(proof omitted)
```

### #149 `Formula3.toSystem_distinct` — PROVED — Sheet/Sonnet
```lean
theorem Formula3.toSystem_distinct {n m : ℕ} (F : Formula3 n m) (hF : F.Distinct) :
    F.toSystem.Distinct := …(proof omitted)
```

### #150 `headline_gap_one` — PROVED — Sonnet
```lean
/-- [Sonnet] EUREKA 28.6 (HEADLINE, gap one; all `n`, `m`): for a Boolean 3-CNF with three distinct variables
    per clause, `F` is satisfiable ⇔ the polynomial energy is `< 1` SOMEWHERE in the box. -/
theorem headline_gap_one {n m : ℕ} (F : Formula3 n m) (hF : F.Distinct) :
    F.satisfiable ↔ ∃ x : Fin n → ℝ, (∀ i, InBox (x i)) ∧ F.toSystem.totalEnergy x < 1 := …(proof omitted)
```

### #151 `eureka_repeated_variable_counterexample` — PROVED — Sonnet
```lean
/-- [Sonnet] EUREKA 28.7 (distinctness is NECESSARY): the one-variable system with clauses `(x∨x∨x)`, `(¬x∨¬x∨¬x)`
    is unsatisfiable on every vertex yet has energy `1/4 < 1` at the origin: the gap-one theorem fails
    without distinctness (Fable's `1/8` gap is what survives). -/
theorem eureka_repeated_variable_counterexample :
    ∃ S : ClauseSystem 1 2, S.WellFormed ∧ ¬ S.Distinct ∧
      (∀ x : Fin 1 → ℝ, IsBoolVertex x → ¬ ∀ m, S.ClauseSat x m) ∧
      S.totalEnergy (fun _ => 0) = 1 / 4 := …(proof omitted)
```

### #152 `clampBox_inBox` — PROVED — Sheet/Sonnet
```lean
theorem clampBox_inBox (t : ℝ) : InBox (clampBox t) := …(proof omitted)
```

### #153 `clampBox_of_inBox` — PROVED — Sheet/Sonnet
```lean
theorem clampBox_of_inBox {t : ℝ} (h : InBox t) : clampBox t = t := …(proof omitted)
```

### #154 `ClauseSystem.flowStep_inBox` — PROVED — Sheet/Sonnet
```lean
theorem ClauseSystem.flowStep_inBox {N M : ℕ} (S : ClauseSystem N M) (h : ℝ) (a : Fin M → ℝ)
    (x : Fin N → ℝ) (i : Fin N) : InBox (S.flowStep h a x i) := …(proof omitted)
```

### #155 `flowStep_fixes_solution_vertex` — PROVED — Sonnet
```lean
/-- [Sonnet] EUREKA 28.8: every satisfying Boolean vertex is a FIXED POINT of the clamped Euler step, for
    all `N`, `M`, every memory state `a ≥ 0` and every step `h ≥ 0`. -/
theorem flowStep_fixes_solution_vertex {N M : ℕ} (S : ClauseSystem N M) (hS : S.WellFormed)
    {x : Fin N → ℝ} (hx : IsBoolVertex x) (hsat : ∀ m, S.ClauseSat x m)
    {a : Fin M → ℝ} (ha : ∀ m, 0 ≤ a m) {h : ℝ} (hh : 0 ≤ h) : S.flowStep h a x = x := …(proof omitted)
```

### #169 `ClauseSystem.flowStateFrom_inBox` — PROVED — Sheet/Sonnet
```lean
theorem ClauseSystem.flowStateFrom_inBox {N M : ℕ} (S : ClauseSystem N M) (γ δ h : ℝ) {x₀ : Fin N → ℝ}
    (hx₀ : ∀ i, InBox (x₀ i)) (T : ℕ) (i : Fin N) : InBox ((S.flowStateFrom γ δ h x₀ T).1 i) := …(proof omitted)
```

### #157 `open_matter_032_flow_polynomial_convergence` — OPEN — Sheet/Sonnet
```lean
theorem open_matter_032_flow_polynomial_convergence : FlowPolynomialConvergence := …(proof omitted)
```

### #158 `flow_conjecture_implies_bounded_horizon_criterion` — PROVED — Sonnet
```lean
/-- [Sonnet] EUREKA 28.9 (CONDITIONAL, proved): if the flow conjecture holds then satisfiability of a
    distinct 3-CNF is EXACTLY "some starting point's flow dips below energy 1 within the polynomial horizon". -/
theorem flow_conjecture_implies_bounded_horizon_criterion (hC : FlowPolynomialConvergence) :
    ∃ γ δ h : ℝ, ∃ c k : ℕ, ∀ n m (F : Formula3 n m), F.Distinct →
      (F.satisfiable ↔ ∃ x₀ : Fin n → ℝ, (∀ i, InBox (x₀ i)) ∧ ∃ T : ℕ, T ≤ c * (n + m) ^ k + c ∧
        F.toSystem.totalEnergy (F.toSystem.flowStateFrom γ δ h x₀ T).1 < 1) := …(proof omitted)
```

### #159 `clauseEnergyProd_expansion` — PROVED — Sonnet
```lean
/-- [Sonnet] EUREKA 28.10: the clause energy is a cubic with an explicit Fourier–Walsh expansion. -/
theorem clauseEnergyProd_expansion (q₁ x₁ q₂ x₂ q₃ x₃ : ℝ) :
    clauseEnergyProd q₁ x₁ q₂ x₂ q₃ x₃ =
      (1 - (q₁ * x₁ + q₂ * x₂ + q₃ * x₃)
         + (q₁ * x₁ * (q₂ * x₂) + q₁ * x₁ * (q₃ * x₃) + q₂ * x₂ * (q₃ * x₃))
         - q₁ * x₁ * (q₂ * x₂) * (q₃ * x₃)) / 8 := …(proof omitted)
```

### #160 `totalEnergy_origin` — PROVED — Sonnet
```lean
/-- [Sonnet] EUREKA 28.11 (all `N`, `M`, NO hypotheses): the energy at the ORIGIN is exactly `M/8`.
    Hence for `M ≥ 8` the flow's starting point lies in the `E ≥ 1` region and must descend by at least `M/8 − 1`. -/
theorem totalEnergy_origin {N M : ℕ} (S : ClauseSystem N M) : S.totalEnergy (fun _ => 0) = (M : ℝ) / 8 := …(proof omitted)
```

### #170 `force_at_origin_of_balanced` — PROVED — Sheet/Sonnet
```lean
theorem force_at_origin_of_balanced {N M : ℕ} (S : ClauseSystem N M) (hB : S.Balanced) (α : ℝ) (i : Fin N) :
    S.force (fun _ => α) (fun _ => 0) i = 0 := …(proof omitted)
```

### #171 `flowState_origin_stuck` — PROVED — Sonnet
```lean
/-- [Sonnet] EUREKA 28.15: for a BALANCED system the flow started at the origin NEVER LEAVES the origin
    (all `N`, `M`, all parameters), while the memory stays uniform. -/
theorem flowState_origin_stuck {N M : ℕ} (S : ClauseSystem N M) (hB : S.Balanced) (γ δ h : ℝ) (T : ℕ) :
    (S.flowState γ δ h T).1 = (fun _ => 0) ∧ ∃ α : ℝ, (S.flowState γ δ h T).2 = fun _ => α := …(proof omitted)
```

### #172 `flowState_origin_energy_constant` — PROVED — Sonnet
```lean
/-- [Sonnet] hence the energy along the symmetric-start flow is CONSTANT `M/8` forever. -/
theorem flowState_origin_energy_constant {N M : ℕ} (S : ClauseSystem N M) (hB : S.Balanced) (γ δ h : ℝ) (T : ℕ) :
    S.totalEnergy (S.flowState γ δ h T).1 = (M : ℝ) / 8 := …(proof omitted)
```

### #173 `balancedF_satisfiable` — PROVED — Sheet/Sonnet
```lean
theorem balancedF_satisfiable : balancedF.satisfiable := …(proof omitted)
```

### #174 `balancedF_distinct` — PROVED — Sheet/Sonnet
```lean
theorem balancedF_distinct : balancedF.Distinct := …(proof omitted)
```

### #175 `balancedF_balanced` — PROVED — Sheet/Sonnet
```lean
theorem balancedF_balanced : balancedF.toSystem.Balanced := …(proof omitted)
```

### #176 `flow_origin_start_conjecture_false` — PROVED — Sonnet
```lean
/-- [Sonnet] EUREKA 28.16 (REFUTATION in Lean of Sonnet's own first encoding): the origin-start polynomial
    convergence statement is FALSE — for EVERY parameter choice, the satisfiable distinct formula `balancedF`
    keeps energy exactly `8/8 = 1` forever (never `< 1`) from the symmetric start.  This is why the open matter
    032 quantifies over a measurable set of generic starting points instead. -/
theorem flow_origin_start_conjecture_false : ¬ FlowFromOriginPolynomialConvergence := …(proof omitted)
```

### #161 `clause_violation_is_one_ternlog` — PROVED — Sonnet
```lean
/-- [Sonnet] EUREKA 28.12 (decided over ALL 8 flag patterns × 8 inputs): ONE ternary-logic instruction on the
    RAW variable bits decides a whole clause (violated ⇔ every literal false), with no separate XOR/AND
    steps for polarity — the exhaustive truth table is checked by the kernel. -/
theorem clause_violation_is_one_ternlog :
    ∀ n₁ n₂ n₃ a b c : Bool, ternlogBit (clauseImm n₁ n₂ n₃) a b c = ((a == n₁) && (b == n₂) && (c == n₃)) := …(proof omitted)
```

### #162 `planted_clause_counts` — PROVED — Sonnet
```lean
/-- [Sonnet] EUREKA 28.13: planted 3-SAT bias.  Among the 7 satisfying sign-patterns of a clause, a fixed
    literal agrees with the planted assignment in exactly 4 (so with probability 4/7 > 1/2). -/
theorem planted_clause_counts :
    (Finset.univ.filter (fun p : Fin 3 → Bool => ∃ j, p j = true)).card = 7 ∧
    (∀ k : Fin 3, (Finset.univ.filter (fun p : Fin 3 → Bool => (∃ j, p j = true) ∧ p k = true)).card = 4) ∧
    (∀ k k' : Fin 3, k ≠ k' → (Finset.univ.filter (fun p : Fin 3 → Bool => p k = true ∧ p k' = true)).card = 2) := …(proof omitted)
```

### #163 `planted_literal_agreement_four_sevenths` — PROVED — Sheet/Sonnet
```lean
theorem planted_literal_agreement_four_sevenths (k : Fin 3) :
    ((Finset.univ.filter (fun p : Fin 3 → Bool => (∃ j, p j = true) ∧ p k = true)).card : ℚ) /
      (Finset.univ.filter (fun p : Fin 3 → Bool => ∃ j, p j = true)).card = 4 / 7 := …(proof omitted)
```

### #164 `no_isolated_interior_minimum` — PROVED — Sonnet
```lean
/-- [Sonnet] EUREKA 28.14 (all `N`,`M`; multilinearity ⇒ no isolated interior minimum): at any box point with a
    coordinate strictly inside `(-1,1)` there are box points arbitrarily close, differing only in that
    coordinate, whose energy is NO larger.  Local minima of the energy are therefore never strict in the
    interior: the only genuine "traps" live on faces/vertices (cf. Fable's `trapEnergy`). -/
theorem no_isolated_interior_minimum {N M : ℕ} (S : ClauseSystem N M) (hS : S.Distinct)
    {x : Fin N → ℝ} (hx : ∀ i, InBox (x i)) (i : Fin N) (hlo : -1 < x i) (hhi : x i < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ y : Fin N → ℝ, (∀ j, InBox (y j)) ∧ y ≠ x ∧ |y i - x i| < ε ∧ (∀ j, j ≠ i → y j = x j) ∧
      S.totalEnergy y ≤ S.totalEnergy x := …(proof omitted)
```

### #165 `claimLedger_ids_nodup` — PROVED — Sheet/Sonnet
```lean
/-- Ledger ids are pairwise distinct. -/
theorem claimLedger_ids_nodup : (claimLedger.map LedgerEntry.id).Nodup := …(proof omitted)
```

### #166 `claimLedger_covers_claims_1_to_40` — PROVED — Sheet/Sonnet
```lean
/-- Every CLAIM id 1..40 of the sheet has a ledger entry. -/
theorem claimLedger_covers_claims_1_to_40 :
    ∀ i ∈ List.range' 1 40, i ∈ claimLedger.map LedgerEntry.id := …(proof omitted)
```

### #167 `claimLedger_covers_sheet_theorems` — PROVED — Sheet/Sonnet
```lean
/-- All twelve sheet theorems (201..212) have entries. -/
theorem claimLedger_covers_sheet_theorems :
    ∀ i ∈ List.range' 201 12, i ∈ claimLedger.map LedgerEntry.id := …(proof omitted)
```

### #168 `claimLedger_no_flag_without_lean_proof` — PROVED — Fable
```lean
/-- [Fable] No entry is marked `refuted` or `provedRefined` without naming at least one Lean theorem:
    nothing is ever flagged without a Lean proof attached. -/
theorem claimLedger_no_flag_without_lean_proof :
    ∀ e ∈ claimLedger, (e.status = ClaimStatus.refuted ∨ e.status = ClaimStatus.provedRefined) → e.lean ≠ [] := …(proof omitted)
```

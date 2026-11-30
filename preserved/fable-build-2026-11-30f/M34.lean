import Base

noncomputable section

/-! # §191  [Fable] SHEET 009 (Layer 46): the Clifford identity proved, the solution-count identity
proved canonically, and Paths PNP-7, PNP-9 and the 2-SAT backdoor route each refuted or bounded

Timestamp 2026-11-30T21:40Z — Fable (Claude Opus 5.5).  Sheet saved verbatim at
`preserved/ASI_NP_Sheet_009.md`.

* §191.1  CLAIM 209, for real.  The sheet's `layer46_thm1` is a scalar identity about three real
  numbers.  `s191_clifford_square` is the actual statement: in ANY real algebra, if generators
  square to one and pairwise anticommute, `(∑ u_a γ_a)² = (∑ u_a²)·1`.  Every finite index set.
* §191.2  PATH PNP-7 IS BLIND ON THE PARITY WITNESS.  The margin-zero witness of §175 has every
  singleton moment `0` and every pair moment `0` off the diagonal.  So it IS a Regime-A Clifford
  configuration of CLAIM 214 exactly — `y_i = 0`, `δ_ij = 0` for all `i ≠ j`, realised by explicit
  orthonormal unit vectors (`s191_regimeA_realization`), Gram matrix positive semidefinite — and its
  degree-three completion has energy exactly `0` on every XOR-structured unsatisfiable formula.
  Representing bits as Clifford reflections changes the bookkeeping of `X_i² = 1`; it does not add
  a single valid inequality on the moments the energy reads.
* §191.3  CLAIM 218, proved against the canonical energy: `∑_a ∏_j (1 − C_j(a)) = #solutions`, every
  `n`, every `m`.  True — and it is the #SAT count, so evaluating it is no easier than counting.
* §191.4  PATH PNP-9, READ LITERALLY, IS UNSOUND.  With `Ψ_m = P_{≤3}(Ψ_{m−1}·S_m)` and `P_{≤3}` the
  orthogonal Walsh projection, an explicit unsatisfiable formula on 4 variables and 10 clauses ends
  with constant term `1/256 > 0`.  Exact integer certificate, step by step, checked by the kernel.
  Rust `rs187`: false positives on 21/35, 90/145, 5/7 unsatisfiable random formulas at
  `n = 4, 5, 6`; no false negatives observed.  The sheet's "Wick closure" variant is not defined
  precisely enough to test and is recorded as open.
* §191.5  CLAIM 222's hypothesis fails on an explicit family: any strong 2-SAT backdoor of a formula
  whose clauses have pairwise disjoint variables has at least `m` variables.  With `m = n/3` that is
  linear, so `2^k` is exponential.  The sheet's `layer46_thm13` is correct and conditional.
-/

/-! ## §191.1  The Clifford square -/

/-- [Fable] **CLAIM 209, proved.**  Pairwise anticommuting generators that square to one: the square
of any real combination is the sum of squares of the coefficients. -/
theorem s191_clifford_square {ι R : Type*} [Ring R] [Algebra ℝ R] [DecidableEq ι]
    (g : ι → R) (u : ι → ℝ) (hsq : ∀ a, g a * g a = 1)
    (hanti : ∀ a b, a ≠ b → g a * g b + g b * g a = 0) (s : Finset ι) :
    (∑ a ∈ s, u a • g a) * (∑ a ∈ s, u a • g a) = (∑ a ∈ s, u a ^ 2) • (1 : R) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb]
    set S := ∑ a ∈ s, u a • g a with hS
    have hcross : u b • g b * S + S * (u b • g b) = 0 := by
      rw [hS, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun a ha => ?_
      rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (u a) (u b), ← smul_add,
        hanti b a (fun h => hb (h ▸ ha)), smul_zero]
    have e : (u b • g b + S) * (u b • g b + S)
        = u b • g b * (u b • g b) + (u b • g b * S + S * (u b • g b)) + S * S := by
      rw [add_mul, mul_add, mul_add]; abel
    rw [e, hcross, ih, smul_mul_smul_comm, hsq, add_zero, add_smul, sq]

/-! ## §191.2  Path PNP-7 is blind on the parity witness -/

/-- [Fable] The witness's pair-slot coordinates: `1` on the diagonal, `0` off it. -/
theorem s191_xorLift_pair {n : ℕ} (c : Finset (Fin n) → ℝ) (i j : Fin n) :
    s175_xorLift c (PartE.pairSlot i j) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h; simp [s175_xorLift, PartE.pairSlot]
  · simp [s175_xorLift, PartE.pairSlot, h, Finset.card_pair h]

/-- [Fable] The witness's singleton coordinates are `0`. -/
theorem s191_xorLift_single {n : ℕ} (c : Finset (Fin n) → ℝ) (i : Fin n) :
    s175_xorLift c ⟨{i}, by simp⟩ = 0 := by
  simp [s175_xorLift]

/-- [Fable] Its pair matrix is positive semidefinite: the quadratic form is `∑ v_i²`. -/
theorem s191_xorLift_psd {n : ℕ} (c : Finset (Fin n) → ℝ) (v : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, v i * v j * s175_xorLift c (PartE.pairSlot i j) := by
  have : ∀ i, ∑ j, v i * v j * s175_xorLift c (PartE.pairSlot i j) = v i * v i := by
    intro i
    simp only [s191_xorLift_pair, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]; simp
  rw [Finset.sum_congr rfl fun i _ => this i]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

/-- [Fable] Euclidean dot product on `Option (Fin n) → ℝ`, the pole being `none`. -/
def s191_dot {n : ℕ} (f g : Option (Fin n) → ℝ) : ℝ := ∑ o, f o * g o

theorem s191_dot_single {n : ℕ} (a b : Option (Fin n)) :
    s191_dot (Pi.single a (1:ℝ)) (Pi.single b 1) = if a = b then 1 else 0 := by
  unfold s191_dot
  rw [Finset.sum_eq_single a]
  · simp [Pi.single_apply]
  · intro o _ ho; simp [Pi.single_apply, ho]
  · simp

/-- [Fable] **The Regime-A realisation (CLAIM 214, exactly).**  Pole `u₀ = e_none`, variables
`u_i = e_(some i)`: unit vectors, every `y_i = ⟨u₀, u_i⟩ = 0`, every `y_ij = ⟨u_i, u_j⟩` equal to the
witness's pair coordinate, hence every `δ_ij = y_ij − y_i y_j = 0` for `i ≠ j`. -/
theorem s191_regimeA_realization {n : ℕ} (c : Finset (Fin n) → ℝ) :
    s191_dot (Pi.single (none : Option (Fin n)) (1:ℝ)) (Pi.single none 1) = 1
      ∧ (∀ i : Fin n, s191_dot (Pi.single (some i) (1:ℝ)) (Pi.single (some i) 1) = 1)
      ∧ (∀ i : Fin n, s191_dot (Pi.single none (1:ℝ)) (Pi.single (some i) 1)
            = s175_xorLift c ⟨{i}, by simp⟩)
      ∧ (∀ i j : Fin n, s191_dot (Pi.single (some i) (1:ℝ)) (Pi.single (some j) 1)
            = s175_xorLift c (PartE.pairSlot i j))
      ∧ (∀ i j : Fin n, i ≠ j →
            s175_xorLift c (PartE.pairSlot i j)
              - s175_xorLift c ⟨{i}, by simp⟩ * s175_xorLift c ⟨{j}, by simp⟩ = 0) := by
  refine ⟨by simp [s191_dot_single], fun i => by simp [s191_dot_single],
    fun i => by simp [s191_dot_single, s191_xorLift_single], fun i j => ?_, fun i j h => ?_⟩
  · rw [s191_dot_single, s191_xorLift_pair]; simp
  · rw [s191_xorLift_pair, s191_xorLift_single, s191_xorLift_single]; simp [h]

/-- [Fable] **PATH PNP-7 IS BLIND.**  On every XOR-structured clause system, a point satisfying every
constraint of Regime A — unit vectors, zero marginals, zero Segre residuals, positive semidefinite
Gram matrix — completes in degree three to energy exactly `0`.  So no unsatisfiable XOR-structured
formula is refuted by anything Path PNP-7 adds. -/
theorem s191_pnp7_regimeA_blind {n m : ℕ} (S : ClauseSystem n m) (hS : S.Distinct)
    (hW : S.WellFormed) (c : Finset (Fin n) → ℝ)
    (hc : ∀ j, c (Finset.univ.image (S.v j)) = ∏ k, S.q j k) :
    (∀ i j : Fin n, i ≠ j →
        s175_xorLift c (PartE.pairSlot i j)
          - s175_xorLift c ⟨{i}, by simp⟩ * s175_xorLift c ⟨{j}, by simp⟩ = 0)
      ∧ (∀ v : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, v i * v j * s175_xorLift c (PartE.pairSlot i j))
      ∧ cLiftEnergy S (s175_xorLift c) = 0 :=
  ⟨(s191_regimeA_realization c).2.2.2.2, s191_xorLift_psd c,
    s175_xorLift_energy_zero S hS hW c hc⟩

/-! ## §191.3  CLAIM 218, canonically -/

/-- [Fable] **CLAIM 218, proved.**  The sum over the cube of the product of clause-satisfaction
indicators is the number of satisfying assignments.  Every `n`, every `m`. -/
theorem s191_solution_count {n m : ℕ} (F : Formula3 n m) :
    ∑ a : Fin n → Bool, ∏ j, (1 - F.toSystem.clauseEnergy (spinOf a) j)
      = ((Finset.univ.filter fun a => F.satBy a).card : ℝ) := by
  classical
  have h : ∀ a : Fin n → Bool,
      ∏ j, (1 - F.toSystem.clauseEnergy (spinOf a) j) = if F.satBy a then 1 else 0 := by
    intro a
    by_cases hs : F.satBy a
    · rw [show (if F.satBy a then (1:ℝ) else 0) = 1 from by simp [hs]]
      exact Finset.prod_eq_one fun j _ => by simp [clauseEnergy_spinOf_eq_ite, hs j]
    · rw [show (if F.satBy a then (1:ℝ) else 0) = 0 from by simp [hs]]
      obtain ⟨j, hj⟩ : ∃ j, ¬ (F j).holds a := by
        by_contra hne; exact hs (fun j => by by_contra h; exact hne ⟨j, h⟩)
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [clauseEnergy_spinOf_eq_ite, hj])
  rw [Finset.sum_congr rfl fun a _ => h a, Finset.sum_boole]

/-- [Fable] Hence satisfiable exactly when the count is positive — the decision content of CLAIM 218,
which is #SAT and so carries no algorithmic content by itself. -/
theorem s191_satisfiable_iff_count_pos {n m : ℕ} (F : Formula3 n m) :
    F.satisfiable ↔ 0 < ∑ a : Fin n → Bool, ∏ j, (1 - F.toSystem.clauseEnergy (spinOf a) j) := by
  classical
  rw [s191_solution_count]
  constructor
  · rintro ⟨a, ha⟩
    have : 0 < (Finset.univ.filter fun a => F.satBy a).card :=
      Finset.card_pos.2 ⟨a, by simp [ha]⟩
    exact_mod_cast this
  · intro h
    have h' : 0 < (Finset.univ.filter fun a => F.satBy a).card := by exact_mod_cast h
    obtain ⟨a, ha⟩ := Finset.card_pos.1 h'
    exact ⟨a, (Finset.mem_filter.1 ha).2⟩

/-! ## §191.4  Path PNP-9 read literally is unsound: an exact certificate -/

namespace S191Walsh

/-- A clause on 4 variables: variable indices, and for each literal whether it is positive. -/
abbrev Cl := (ℕ × ℕ × ℕ) × (Bool × Bool × Bool)

/-- Bit `v` of the assignment `x < 16`. -/
def bit (x v : ℕ) : Bool := (x / 2 ^ v) % 2 = 1

def satC (c : Cl) (x : ℕ) : Bool :=
  (bit x c.1.1 == c.2.1) || (bit x c.1.2.1 == c.2.2.1) || (bit x c.1.2.2 == c.2.2.2)

/-- The top Walsh character `χ_{1234}` at the point `x`. -/
def par4 (x : ℕ) : ℤ := if (x % 2 + x / 2 % 2 + x / 4 % 2 + x / 8 % 2) % 2 = 1 then -1 else 1

/-- One step of Path PNP-9 in point-value form, scaled by 16: multiply by the clause indicator,
then remove the degree-4 Walsh component.  `16·h − ⟨h, χ⟩·χ` is exactly `16·P_{≤3}(h)`. -/
def stepL (c : Cl) (g : List ℤ) : List ℤ :=
  let h := (List.range 16).map fun y => if satC c y then g.getD y 0 else 0
  let coef := ((List.range 16).map fun y => h.getD y 0 * par4 y).sum
  (List.range 16).map fun x => 16 * h.getD x 0 - coef * par4 x

def G0 : List ℤ := List.replicate 16 1

def c1 : Cl := ((3, 1, 0), (false, false, true))
def c2 : Cl := ((3, 2, 1), (true, true, true))
def c3 : Cl := ((1, 2, 3), (true, false, true))
def c4 : Cl := ((2, 1, 0), (true, false, false))
def c5 : Cl := ((3, 1, 0), (false, true, false))
def c6 : Cl := ((1, 2, 0), (false, true, true))
def c7 : Cl := ((2, 1, 0), (false, false, true))
def c8 : Cl := ((2, 3, 1), (true, false, true))
def c9 : Cl := ((0, 1, 2), (false, false, false))
def c10 : Cl := ((3, 2, 0), (false, false, true))

def G1 : List ℤ := [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 0, 16, 16, 16, 0, 16]
def G2 : List ℤ := [0, 0, 256, 256, 256, 256, 256, 256, 256, 256, 0, 256, 256, 256, 0, 256]
def G3 : List ℤ := [0, 0, 4096, 4096, 0, 0, 4096, 4096, 4096, 4096, 0, 4096, 4096, 4096, 0, 4096]
def G4 : List ℤ := [0, 0, 65536, 0, 0, 0, 65536, 65536, 65536, 65536, 0, 0, 65536, 65536, 0, 65536]
def G5 : List ℤ := [0, 0, 1048576, 0, 0, 0, 1048576, 1048576, 1048576, 0, 0, 0, 1048576, 0, 0, 1048576]
def G6 : List ℤ := [-1048576, 1048576, 1048576, -1048576, 1048576, -1048576, 15728640, 17825792, 17825792, -1048576, -1048576, 1048576, 15728640, 1048576, 1048576, 15728640]
def G7 : List ℤ := [-2097152, 2097152, 2097152, -2097152, 2097152, -2097152, 14680064, 270532608, 270532608, -2097152, -2097152, 2097152, 266338304, 2097152, -14680064, 266338304]
def G8 : List ℤ := [-306184192, 306184192, 306184192, -306184192, 306184192, -306184192, -37748736, 4601151488, 272629760, -272629760, -306184192, 306184192, 3988783104, 306184192, 37748736, 3988783104]
def G9 : List ℤ := [-5511315456, 5511315456, 5511315456, -5511315456, 5511315456, -5511315456, -1216348160, 612368384, 4974444544, -4974444544, -5511315456, 5511315456, 63208161280, 5511315456, 1216348160, -612368384]
def G10 : List ℤ := [-26189234176, 26189234176, 26189234176, -26189234176, 26189234176, -26189234176, 42530242560, -52193918976, 17599299584, -17599299584, -26189234176, 26189234176, 61991813120, 26189234176, -61991813120, 52193918976]

/-- The formula is unsatisfiable: every one of the 16 assignments violates some clause. -/
theorem unsat : (List.range 16).all (fun x =>
    [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10].any fun c => !satC c x) = true := by decide

theorem step1 : stepL c1 G0 = G1 := by decide +kernel
theorem step2 : stepL c2 G1 = G2 := by decide +kernel
theorem step3 : stepL c3 G2 = G3 := by decide +kernel
theorem step4 : stepL c4 G3 = G4 := by decide +kernel
theorem step5 : stepL c5 G4 = G5 := by decide +kernel
theorem step6 : stepL c6 G5 = G6 := by decide +kernel
theorem step7 : stepL c7 G6 = G7 := by decide +kernel
theorem step8 : stepL c8 G7 = G8 := by decide +kernel
theorem step9 : stepL c9 G8 = G9 := by decide +kernel
theorem step10 : stepL c10 G9 = G10 := by decide +kernel

/-- The truncated state has no degree-4 component, as a degree-≤3 projection must. -/
theorem G10_top_zero : ((List.range 16).map fun y => G10.getD y 0 * par4 y).sum = 0 := by decide

/-- **PATH PNP-9 FALSE POSITIVE.**  The final constant term is `(∑ G10)/16^11 = 2^36/2^44 = 1/256`,
strictly positive, on an UNSATISFIABLE formula. -/
theorem G10_sum : G10.sum = 68719476736 := by decide

end S191Walsh

/-- [Fable] **PATH PNP-9, READ LITERALLY, IS UNSOUND** — the kernel-checked package. -/
theorem s191_pnp9_false_positive :
    (List.range 16).all (fun x => [S191Walsh.c1, S191Walsh.c2, S191Walsh.c3, S191Walsh.c4,
        S191Walsh.c5, S191Walsh.c6, S191Walsh.c7, S191Walsh.c8, S191Walsh.c9,
        S191Walsh.c10].any fun c => !S191Walsh.satC c x) = true
      ∧ 0 < S191Walsh.G10.sum := by
  refine ⟨S191Walsh.unsat, ?_⟩
  rw [S191Walsh.G10_sum]; norm_num

/-- [Fable] The sheet's `layer46_thm5` is TRUE but its `nlinarith` proof does not compile; repaired. -/
theorem s191_layer46_thm5_repaired (N : ℕ) (hN : 1 ≤ N) :
    N * (N + 1) * (2 * N + 1) ≤ 6 * (N ^ 3) := by
  have h1 : N * N ≤ N * N * N := Nat.le_mul_of_pos_right _ hN
  have h2 : N ≤ N * N := Nat.le_mul_of_pos_left _ hN
  nlinarith [h1, h2]

/-! ## §191.5  The 2-SAT backdoor hypothesis fails on an explicit family -/

/-- [Fable] A strong 2-SAT backdoor in the syntactic sense: every clause has a variable in `B`.  A
clause with no variable in `B` keeps all three literals under every assignment to `B`, so the
residual is not 2-CNF; for clauses with distinct variables the two notions coincide. -/
def s191_IsStrong2Backdoor {n m : ℕ} (F : Formula3 n m) (B : Finset (Fin n)) : Prop :=
  ∀ j, ∃ k, (F j).1 k ∈ B

/-- [Fable] **Lower bound.**  If distinct clauses share no variable, every strong 2-SAT backdoor has at
least `m` variables.  With `m = n/3` this is linear, so `2^k` is exponential: CLAIM 222's
`k = O(log N)` is a hypothesis that fails on an explicit family, not a consequence. -/
theorem s191_backdoor_card_ge {n m : ℕ} (F : Formula3 n m)
    (hdisj : ∀ j j' k k', (F j).1 k = (F j').1 k' → j = j')
    (B : Finset (Fin n)) (hB : s191_IsStrong2Backdoor F B) : m ≤ B.card := by
  classical
  choose k hk using hB
  have hinj : ∀ j j', (F j).1 (k j) = (F j').1 (k j') → j = j' :=
    fun j j' h => hdisj j j' (k j) (k j') h
  have h := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin m))) (t := B)
    (fun j => (F j).1 (k j)) (by intro j _; exact hk j)
    (by intro j _ j' _ h; exact hinj j j' h)
  simpa using h

end

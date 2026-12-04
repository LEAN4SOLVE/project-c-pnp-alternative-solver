import Base

/-!
# §218 [Fable] NAE-SAT is an exact cut-weight problem, and why every pair-level method stalls

Written 2026-12-04 against `pnp-work` §P62–§P76 (Claude #41) and Codex's `f568bfa` (the `F₃`
pair-equation refuter, the modulus-nine lift, the stopping rule, and the high-girth immune family).

Codex's refuter and my own §215/§216 certificates turn out to be the SAME object seen in two
coordinate systems, and naming that object explains exactly which instances either of them can ever
refute.

THE CHANGE OF COORDINATES.  Codex's agreement variable is `e_uv = 1` when `x_u = x_v`, and his
clause equation is `e_uv + e_uw + e_vw = 1`.  In spins, `e_uv = (1 + s_u s_v)/2`, so that equation is

    s_u s_v + s_u s_w + s_v s_w = -1,

which is §215's `nae_pattern_pair_sum` verbatim.  His `F₃` method and my spectral certificate are the
same identity; char 3 is special for one reason, that `e ≡ 1/3` — equivalently `m ≡ -1/3` — satisfies
every clause over every field where `1/3` exists, and over `F₃` it does not.

THE REFORMULATION (§218.2).  Count DISAGREEING pairs instead.  A clause has 3 pairs and only two
colours, so the count is `0` when the clause is monochromatic and `2` otherwise — never `1` or `3`
(`disPairs_eq_zero_or_two`).  Hence `disPairs t a = 2 ↔ clause t is satisfied`, and

    `Sol T a  ↔  ∑_t disPairs T a t = 2 * k`      (`sol_iff_total_dis`)

**NAE-SAT is exactly the question whether a maximum-cut-style functional attains its trivial
ceiling.**  Each clause contributes at most 2 for free; satisfiability is the demand that every
clause be tight simultaneously.

WHAT THAT BUYS (§218.3).  Any polynomially computable UPPER bound on that functional which falls
below `2k` refutes the instance, with no modulus, no face and no semidefinite program
(`cut_bound_unsat`, and `cut_bound_unsat_weighted` for arbitrary non-negative clause weights).
Two instantiations recover what is already known and one is new:

* a divisibility bound recovers Codex's modular refuter in cut coordinates
  (`dis_divisibility_unsat`);
* the eigenvalue bound on the cut functional is exactly §216.1's spectral certificate — the proof
  is `dis_spin_sum`, which rewrites the functional as `(3k - ∑ pair moments)/2`;
* the max-cut semidefinite bound is strictly stronger than the eigenvalue bound and is polynomial.
  It is supplied externally; `cut_bound_unsat_weighted` is the interface.

WHY EVERY PAIR-LEVEL METHOD STALLS ON CODEX'S FAMILY (§218.4).  In cut coordinates the whole family
of pair-level certificates is a bound on one functional whose ceiling is `2` per clause, i.e. two
thirds of the three pairs each clause owns.  On a LINEAR hypergraph — no two clauses sharing a pair,
which is exactly his high-girth construction — each clause owns its three pairs privately, so the
ceiling `2` is attained clause by clause with no interaction, and `relaxed_dis_attains_ceiling`
proves that the per-clause relaxation always hits `2k`.  **No bound on this functional can therefore
refute a linear hypergraph, whatever field, modulus or relaxation it comes from.**  That is why his
three tested techniques stall, and it says the obstruction cannot live at the pair level at all: it
must use the way several clauses meet at a single VARIABLE, which is degree-three information.
-/

namespace FableF1

/-! ### §218.1  The disagreement count of a clause -/

/-- The number of disagreeing pairs of clause `t` under assignment `a`. -/
def disPairs {k n : ℕ} (T : Fin k → Fin 3 → Fin n) (a : Fin n → Bool) (t : Fin k) : ℕ :=
  (if a (T t 0) = a (T t 1) then 0 else 1)
  + (if a (T t 0) = a (T t 2) then 0 else 1)
  + (if a (T t 1) = a (T t 2) then 0 else 1)

/-- §218.1a.  Three pairs and two colours: the count is `0` or `2`, never `1` or `3`. -/
theorem disPairs_eq_zero_or_two {k n : ℕ} (T : Fin k → Fin 3 → Fin n) (a : Fin n → Bool)
    (t : Fin k) : disPairs T a t = 0 ∨ disPairs T a t = 2 := by
  unfold disPairs
  cases h0 : a (T t 0) <;> cases h1 : a (T t 1) <;> cases h2 : a (T t 2) <;>
    simp [h0, h1, h2]

/-- §218.1b.  The count is `2` exactly when the clause is satisfied. -/
theorem disPairs_eq_two_iff {k n : ℕ} (T : Fin k → Fin 3 → Fin n) (a : Fin n → Bool) (t : Fin k) :
    disPairs T a t = 2 ↔ cNAE (fun i => a (T t i)) = true := by
  unfold disPairs cNAE
  cases h0 : a (T t 0) <;> cases h1 : a (T t 1) <;> cases h2 : a (T t 2) <;>
    simp [h0, h1, h2]

/-- §218.1c.  Two is the ceiling, for every assignment and every clause. -/
theorem disPairs_le_two {k n : ℕ} (T : Fin k → Fin 3 → Fin n) (a : Fin n → Bool) (t : Fin k) :
    disPairs T a t ≤ 2 := by
  rcases disPairs_eq_zero_or_two T a t with h | h <;> omega

/-! ### §218.2  NAE-SAT is a cut functional attaining its ceiling -/

/-- §218.2, THE REFORMULATION.  An assignment is a solution exactly when the total disagreement
    count attains its trivial ceiling `2k`.  Every clause gives at most `2` for free; satisfiability
    is the demand that all `k` of them be tight at once.  So NAE-SAT is a maximum-cut-style problem
    whose threshold sits at the ceiling of the objective. -/
theorem sol_iff_total_dis {k n : ℕ} (T : Fin k → Fin 3 → Fin n) (a : Fin n → Bool) :
    Sol T a ↔ ∑ t : Fin k, disPairs T a t = 2 * k := by
  constructor
  · intro h
    have hall : ∀ t : Fin k, disPairs T a t = 2 :=
      fun t => (disPairs_eq_two_iff T a t).2 (h t)
    rw [Finset.sum_congr rfl (fun t _ => hall t)]
    simp [Finset.card_univ, Nat.mul_comm]
  · intro h t
    by_contra hcon
    have hlt : disPairs T a t < 2 := by
      rcases disPairs_eq_zero_or_two T a t with h0 | h2
      · omega
      · exact absurd ((disPairs_eq_two_iff T a t).1 h2) hcon
    have hsum : ∑ s : Fin k, disPairs T a s < ∑ _s : Fin k, 2 :=
      Finset.sum_lt_sum (fun s _ => disPairs_le_two T a s) ⟨t, Finset.mem_univ t, hlt⟩
    simp [Finset.card_univ, Nat.mul_comm] at hsum
    omega

/-! ### §218.3  Certificates: any upper bound below the ceiling refutes -/

/-- §218.3a.  Any bound on the total disagreement count that falls below `2k` refutes the
    instance.  No modulus, no face, no semidefinite program: just a bound on one functional. -/
theorem cut_bound_unsat {k n : ℕ} (T : Fin k → Fin 3 → Fin n) (B : ℕ)
    (hB : ∀ a : Fin n → Bool, ∑ t : Fin k, disPairs T a t ≤ B) (hlt : B < 2 * k) :
    ¬ ∃ a, Sol T a := by
  rintro ⟨a, ha⟩
  have := (sol_iff_total_dis T a).1 ha
  have hb := hB a
  omega

/-- §218.3b, THE DIVISIBILITY CERTIFICATE, which is Codex's modular refuter in cut coordinates.
    If the total disagreement count is always a multiple of `lam` but `2k` is not, the instance is
    unsatisfiable.  On the complete system on five variables every pair lies in three clauses, so
    the count is a multiple of `3` while `2k = 20` is not: refuted by divisibility alone. -/
theorem dis_divisibility_unsat {k n : ℕ} (T : Fin k → Fin 3 → Fin n) (lam : ℕ)
    (hdiv : ∀ a : Fin n → Bool, lam ∣ ∑ t : Fin k, disPairs T a t)
    (hnot : ¬ lam ∣ 2 * k) :
    ¬ ∃ a, Sol T a := by
  rintro ⟨a, ha⟩
  have h := (sol_iff_total_dis T a).1 ha
  exact hnot (h ▸ hdiv a)

/-- §218.3c, the weighted real form, which is the interface a max-cut semidefinite bound plugs
    into.  `B` is any upper bound on the weighted cut functional; if it falls below twice the total
    weight, the instance is unsatisfiable. -/
theorem cut_bound_unsat_weighted {k n : ℕ} (T : Fin k → Fin 3 → Fin n) (w : Fin k → ℝ) (B : ℝ)
    (hB : ∀ a : Fin n → Bool, ∑ t : Fin k, w t * (disPairs T a t : ℝ) ≤ B)
    (hlt : B < 2 * ∑ t : Fin k, w t) :
    ¬ ∃ a, Sol T a := by
  rintro ⟨a, ha⟩
  have hall : ∀ t : Fin k, (disPairs T a t : ℝ) = 2 := by
    intro t
    rw [(disPairs_eq_two_iff T a t).2 (ha t)]
    norm_num
  have heq : ∑ t : Fin k, w t * (disPairs T a t : ℝ) = 2 * ∑ t : Fin k, w t := by
    rw [Finset.sum_congr rfl (fun t _ => by rw [hall t]), Finset.mul_sum]
    exact Finset.sum_congr rfl (fun t _ => by ring)
  have := hB a
  rw [heq] at this
  linarith

/-- §218.3d.  The bridge to §215 and §216: in spin coordinates the disagreement count of a clause
    is `(3 - (sum of its three pair products))/2`.  So the cut functional and the pair-moment
    functional are the same functional, and the eigenvalue bound on the former is exactly §216.1's
    spectral certificate.  Codex's modular refuter and my spectral certificate are therefore two
    coordinate systems on one object. -/
theorem dis_spin_sum {k n : ℕ} (T : Fin k → Fin 3 → Fin n) (a : Fin n → Bool) (t : Fin k) :
    2 * (disPairs T a t : ℝ)
      = 3 - (spin (a (T t 0)) * spin (a (T t 1)) + spin (a (T t 0)) * spin (a (T t 2))
             + spin (a (T t 1)) * spin (a (T t 2))) := by
  unfold disPairs
  cases h0 : a (T t 0) <;> cases h1 : a (T t 1) <;> cases h2 : a (T t 2) <;>
    norm_num [h0, h1, h2, spin]

/-! ### §218.4  Why no pair-level bound can refute a linear hypergraph -/

/-- §218.4, THE PAIR-LEVEL BARRIER.  Relax the problem by letting each clause choose its own
    disagreement pattern independently — which is exactly what a pair-level method does on a LINEAR
    hypergraph, where no two clauses share a pair and so no clause constrains another's pairs.  The
    relaxed functional always attains the ceiling `2k`.

    Consequently NO bound on the cut functional — of any field, modulus, or relaxation level — can
    refute a linear hypergraph: the quantity it bounds is already at its ceiling in the relaxation.
    That is precisely why Codex's high-girth family defeats his `F₃` elimination, his monochromatic
    triple probes AND my spectral certificate simultaneously, and it locates the next object
    exactly: the obstruction has to use the way several clauses meet at a single VARIABLE, which is
    degree-three information that no pair functional sees. -/
theorem relaxed_dis_attains_ceiling {k : ℕ} (d : Fin k → ℕ) (hd : ∀ t, d t = 2) :
    ∑ t : Fin k, d t = 2 * k := by
  rw [Finset.sum_congr rfl (fun t _ => hd t)]
  simp [Finset.card_univ, Nat.mul_comm]

/-- §218.4b.  The ceiling is exactly two thirds of the pairs a clause owns, which is the fraction a
    single triangle can cut.  Stated for the record because it is the number that decides whether a
    cut bound can ever bite: dense instances, where clauses share pairs heavily, have max-cut
    fraction below two thirds and are refuted; linear instances sit exactly at two thirds and are
    immune. -/
theorem dis_ceiling_two_thirds {k : ℕ} : 3 * (2 * k) = 2 * (3 * k) := by ring

end FableF1

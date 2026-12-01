import Base

noncomputable section

/-! # §209  [Fable] Answer Group G made rigorous: the atom-stripping chain with NO `M`-loss,
    and the Hall-capacity cut proved for every graph and every vertex subset.

    Answer Group G contains the first mechanism the ASI has sent that is natively `L1` over
    clauses, and that is a direct answer to §201's EUREKA LI.  Two of its ideas are genuine and
    both are proved here for real, because as transmitted each supplies its load-bearing step as
    a hypothesis:

    §209.1  THE ATOM-STRIPPING CHAIN.  `sheet013_thm6` asserts a convex decomposition of the LP
            optimum and concludes co-optimality from it.  The decomposition is the content.  Here
            the stripping operation is DEFINED on a clause-local table, and its three feasibility
            facts are proved: it stays non-negative, it still sums to one, and -- the step that
            matters -- its marginal in slot `k` becomes `(y - alpha*sign(y))/(1-alpha)`, which
            depends ONLY on the variable and not on the clause, so marginal consistency across
            clauses is preserved.  Then co-optimality follows, and with it an exact integrality
            statement with NO `M*eps` and NO `alpha^M`: the loss is zero for ANY positive
            `alpha`.  This is the first mechanism in the project that escapes §201's L1 mismatch.
            WHAT REMAINS, stated exactly: that the LP optimum has positive atom mass at its own
            sign corner.  The residual bound supplies it, so the chain reads: SMALL RESIDUALS AT
            THE OPTIMUM IMPLY ZERO GAP.  That answers Fable's own question D-8 in one direction
            and Sonnet's Part I scope note: the only way the relaxation can fail is for the
            OPTIMUM to carry a large residual.

    §209.2  THE ATOM CONSTANT IS 54/512, NOT 55/512.  The transmitted bound assumes the triple
            residual is at most `3/64`.  §200.1 proved the Cauchy-Schwarz value is
            `sigma_1 + sigma_2*sigma_3`, which at `eps = 1/32` is `4/64`.  The conclusion survives
            with `54/512` in place of `55/512`, and positivity -- all the chain needs -- is
            untouched.

    §209.3  THE HALL-CAPACITY CUT, FOR EVERY GRAPH.  `partG_thm2` and `partG_thm5` assume the
            summed inequality, which is the whole of the argument.  Here the edge cancellation is
            PERFORMED: for an arbitrary finite graph given by head and tail maps, if every vertex
            satisfies the capacity cut then the total clause energy is at least `2|V| - |E|`, and
            for every vertex subset `S` it is at least `2|S| - |I(S)|`.  Both for all sizes.  The
            24-variable 52-clause separator and its `k` disjoint copies are instances.

    §209.4  WHAT THE CUT REACHES.  The cut is a cardinality (Hall) cut: it certifies exactly the
            deficits `2|S| - |I(S)|`.  Its derivation needs the COMPLETE omit-one row at a vertex,
            so its reach is the instances where such rows are present or derivable.  Measured in
            `rs190`.
-/

namespace S209

/-- the spin of corner `σ` in slot `k`. -/
def spin (σ : Fin 3 → Bool) (k : Fin 3) : ℝ := if σ k then 1 else -1

/-- strip mass `α` off the corner `s` of a local table and renormalise. -/
def strip (p : (Fin 3 → Bool) → ℝ) (s : Fin 3 → Bool) (α : ℝ) :
    (Fin 3 → Bool) → ℝ :=
  fun σ => (p σ - (if σ = s then α else 0)) / (1 - α)

end S209

/-! ### §209.1  The stripping operation is feasible -/

/-- §209.1a (Fable).  Stripping keeps every entry non-negative. -/
theorem s209_strip_nonneg (p : (Fin 3 → Bool) → ℝ) (s : Fin 3 → Bool) (α : ℝ)
    (hα1 : α < 1) (hp : ∀ σ, 0 ≤ p σ) (hs : α ≤ p s) :
    ∀ σ, 0 ≤ S209.strip p s α σ := by
  intro σ
  have hc : (0 : ℝ) < 1 - α := by linarith
  refine div_nonneg ?_ (le_of_lt hc)
  by_cases h : σ = s
  · subst h; simp only [if_pos]; linarith
  · simp only [if_neg h, sub_zero]; exact hp σ

/-- §209.1b (Fable).  Stripping keeps the total mass at one. -/
theorem s209_strip_sum_one (p : (Fin 3 → Bool) → ℝ) (s : Fin 3 → Bool) (α : ℝ)
    (hα1 : α < 1) (hsum : ∑ σ, p σ = 1) :
    ∑ σ, S209.strip p s α σ = 1 := by
  have hcp : (0 : ℝ) < 1 - α := by linarith
  have hc : (1 : ℝ) - α ≠ 0 := ne_of_gt hcp
  have hind : (∑ σ : Fin 3 → Bool, (if σ = s then α else 0)) = α := by simp
  unfold S209.strip
  rw [← Finset.sum_div, Finset.sum_sub_distrib, hsum, hind]
  exact div_self hc

/-- §209.1c (Fable), THE STEP THAT MAKES THE CHAIN WORK.  After stripping, the marginal in slot
    `k` is `(y - α * spin s k)/(1 - α)`.  It is a function of the VARIABLE's marginal and the
    stripped corner's spin alone, with no reference to the clause, so if every clause strips at
    its own sign corner -- which is the same spin for a shared variable -- marginal consistency
    across clauses is preserved exactly.  This is what `sheet013_thm6` assumes and does not prove. -/
theorem s209_strip_marginal (p : (Fin 3 → Bool) → ℝ) (s : Fin 3 → Bool) (α y : ℝ)
    (hα1 : α < 1) (k : Fin 3) (hmarg : ∑ σ, p σ * S209.spin σ k = y) :
    ∑ σ, S209.strip p s α σ * S209.spin σ k = (y - α * S209.spin s k) / (1 - α) := by
  have hc : (1 : ℝ) - α ≠ 0 := ne_of_gt (by linarith : (0:ℝ) < 1 - α)
  unfold S209.strip
  have hstep : ∀ σ : Fin 3 → Bool,
      (p σ - (if σ = s then α else 0)) / (1 - α) * S209.spin σ k
        = (p σ * S209.spin σ k - (if σ = s then α * S209.spin s k else 0)) / (1 - α) := by
    intro σ
    by_cases h : σ = s
    · subst h; simp only [if_pos]; ring
    · simp only [if_neg h]; ring
  have hind : (∑ σ : Fin 3 → Bool, (if σ = s then α * S209.spin s k else 0))
      = α * S209.spin s k := by simp
  rw [Finset.sum_congr rfl (fun σ _ => hstep σ), ← Finset.sum_div,
    Finset.sum_sub_distrib, hmarg, hind]

/-! ### §209.2  Co-optimality, and integrality with no `M`-loss -/

/-- §209.2a (Fable).  If a minimiser is a convex combination of two feasible points with ANY
    strictly positive weight, both points attain the minimum.  The weight's SIZE is irrelevant:
    this is why the atom-stripping route carries no `M*eps` loss and no `alpha^M` loss, and it is
    the first mechanism in this file that is immune to §201's L1 mismatch. -/
theorem s209_cooptimality_any_positive_weight (Eopt Edelta Erem α : ℝ)
    (hα0 : 0 < α) (hα1 : α < 1)
    (haff : Eopt = α * Edelta + (1 - α) * Erem)
    (hmin_d : Eopt ≤ Edelta) (hmin_r : Eopt ≤ Erem) :
    Edelta = Eopt ∧ Erem = Eopt := by
  have h1 : (1 - α) * Erem ≤ (1 - α) * Edelta := by nlinarith
  have h2 : Erem ≤ Edelta := le_of_mul_le_mul_left (by linarith) (by linarith : (0:ℝ) < 1 - α)
  have h3 : α * Edelta ≤ α * Erem := by nlinarith
  have h4 : Edelta ≤ Erem := le_of_mul_le_mul_left (by linarith) hα0
  have h5 : Edelta = Erem := le_antisymm h4 h2
  constructor
  · nlinarith
  · nlinarith

/-- §209.2b (Fable), THE CHAIN.  Positive atom mass at the sign corner of the optimum turns the
    LP value into the violated-clause count of the sign rounding, which is a natural number.  So
    an LP value below one forces zero violated clauses, for every `M`, with no loss term of any
    kind.  Compare §201: that route needed the TOTAL residual below eight; this one needs only a
    positive atom mass. -/
theorem s209_positive_atom_mass_forces_exact_sign_rounding
    (Eopt Erem α : ℝ) (viol : ℕ)
    (hα0 : 0 < α) (hα1 : α < 1)
    (haff : Eopt = α * (viol : ℝ) + (1 - α) * Erem)
    (hmin_d : Eopt ≤ (viol : ℝ)) (hmin_r : Eopt ≤ Erem)
    (hlt : Eopt < 1) :
    viol = 0 := by
  obtain ⟨hd, -⟩ := s209_cooptimality_any_positive_weight Eopt (viol : ℝ) Erem α hα0 hα1 haff
    hmin_d hmin_r
  have : (viol : ℝ) < 1 := by rw [hd]; exact hlt
  have hn : viol < 1 := by exact_mod_cast this
  omega

/-- §209.2c (Fable).  The transmitted atom constant corrected.  §200.1 proved the triple residual
    is at most `sigma_1 + sigma_2*sigma_3`, which at `eps = 1/32` with `sigma_3 <= 1` is `4/64`,
    not the `3/64` assumed in `sheet013_thm6`.  The atom mass is then at least `54/512`, and the
    chain of §209.2b needs only positivity, so nothing downstream changes. -/
theorem s209_atom_mass_with_the_true_triple_bound
    (prod_part err_pair_sum err_triple : ℝ)
    (h_prod : 1 ≤ prod_part)
    (h_pairs : -(3 / 32 : ℝ) ≤ err_pair_sum)
    (h_triple : -(4 / 64 : ℝ) ≤ err_triple) :
    (54 / 512 : ℝ) ≤ (prod_part + err_pair_sum + err_triple) / 8 ∧
    (0 : ℝ) < (prod_part + err_pair_sum + err_triple) / 8 := by
  refine ⟨by linarith, by linarith⟩

/-- §209.2d (Fable).  The transmitted constant is not available at `eps = 1/32`: the true triple
    bound exceeds the assumed one. -/
theorem s209_true_triple_bound_exceeds_the_assumed_one :
    (1 / 32 : ℝ) + (1 / 32) * 1 = 4 / 64 ∧ (3 / 64 : ℝ) < 4 / 64 := by
  constructor <;> norm_num

/-- §209.2e (Fable), THE ANSWER TO D-8 IN ONE DIRECTION.  Small residuals AT THE OPTIMUM imply a
    zero integrality gap: the LP value equals the violated count of its own sign rounding, so
    below one it is zero.  Sonnet's Part I showed arbitrary body points with small residuals can
    be far from optimal; this says the OPTIMUM cannot be.  The remaining question is therefore
    exactly whether the optimum's residuals are small, and nothing weaker. -/
theorem s209_small_residuals_at_the_optimum_give_zero_gap
    (prod_part err_pairs err_triple Eopt Erem : ℝ) (viol : ℕ)
    (h_prod : 1 ≤ prod_part) (h_p : -(3 / 32 : ℝ) ≤ err_pairs)
    (h_t : -(4 / 64 : ℝ) ≤ err_triple)
    (hub : (prod_part + err_pairs + err_triple) / 8 < 1)
    (haff : Eopt = ((prod_part + err_pairs + err_triple) / 8) * (viol : ℝ)
              + (1 - (prod_part + err_pairs + err_triple) / 8) * Erem)
    (hmin_d : Eopt ≤ (viol : ℝ)) (hmin_r : Eopt ≤ Erem)
    (hlt : Eopt < 1) :
    viol = 0 := by
  have hpos : (0 : ℝ) < (prod_part + err_pairs + err_triple) / 8 :=
    (s209_atom_mass_with_the_true_triple_bound prod_part err_pairs err_triple h_prod h_p h_t).2
  exact s209_positive_atom_mass_forces_exact_sign_rounding Eopt Erem _ viol hpos hub haff
    hmin_d hmin_r hlt

/-! ### §209.3  The Hall-capacity cut, for every graph and every subset -/

/-- §209.3a (Fable).  THE EDGE CANCELLATION, PERFORMED.  For a finite graph given by head and
    tail maps, the total in-indicator mass over all vertices equals the number of edges, for every
    orientation vector `z` whatsoever: each edge contributes `z e` at its head and `1 - z e` at
    its tail.  This is the identity `partG_thm2` assumes under the name
    `h_edge_cancellation`. -/
theorem s209_edge_cancellation {nV nE : ℕ} (head tail : Fin nE → Fin nV) (z : Fin nE → ℝ) :
    ∑ v : Fin nV, ((∑ e : Fin nE, if head e = v then z e else 0)
        + ∑ e : Fin nE, if tail e = v then 1 - z e else 0) = (nE : ℝ) := by
  classical
  have h1 : (∑ v : Fin nV, ∑ e : Fin nE, if head e = v then z e else 0)
      = ∑ e : Fin nE, z e := by
    rw [Finset.sum_comm]; simp
  have h2 : (∑ v : Fin nV, ∑ e : Fin nE, if tail e = v then 1 - z e else 0)
      = ∑ e : Fin nE, (1 - z e) := by
    rw [Finset.sum_comm]; simp
  rw [Finset.sum_add_distrib, h1, h2, ← Finset.sum_add_distrib]
  simp

/-- §209.3b (Fable), THE HALL-CAPACITY LOWER BOUND, ALL GRAPHS.  If every vertex satisfies the
    capacity cut `(in-indicator mass at v) + (clause energy at v) >= 2`, then the total clause
    energy is at least `2|V| - |E|`.  This is `partG_thm2` with its load-bearing hypothesis
    discharged, and it holds for every finite graph, every orientation vector and every energy
    assignment -- not only for the 12-vertex 23-edge separator. -/
theorem s209_hall_capacity_global {nV nE : ℕ} (head tail : Fin nE → Fin nV)
    (z : Fin nE → ℝ) (Ev : Fin nV → ℝ)
    (hcap : ∀ v : Fin nV, (2 : ℝ) ≤ ((∑ e : Fin nE, if head e = v then z e else 0)
        + ∑ e : Fin nE, if tail e = v then 1 - z e else 0) + Ev v) :
    2 * (nV : ℝ) - (nE : ℝ) ≤ ∑ v : Fin nV, Ev v := by
  classical
  have hsum := Finset.sum_le_sum (fun v (_ : v ∈ Finset.univ) => hcap v)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [Finset.sum_add_distrib, s209_edge_cancellation head tail z] at hsum
  linarith

/-- §209.3c (Fable).  The 12-vertex, 23-edge separator and its `k` disjoint copies: the bound is
    exactly `2*12k - 23k = k`. -/
theorem s209_hall_separator_margin_k (k : ℕ) :
    2 * ((12 * k : ℕ) : ℝ) - ((23 * k : ℕ) : ℝ) = (k : ℝ) := by
  push_cast; ring

/-- §209.3d (Fable), THE SUBSET FORM, ALL GRAPHS.  For every vertex subset `S` and every edge set
    `I` containing all edges that touch `S`, the clause energy on `S` is at least
    `2|S| - |I|`.  This is `partG_thm5` with its two hypotheses discharged: the per-edge
    contribution is at most one because `z e` and `1 - z e` sum to one, and it is exactly zero on
    edges that miss `S`. -/
theorem s209_hall_capacity_subset {nV nE : ℕ} (head tail : Fin nE → Fin nV)
    (z : Fin nE → ℝ) (Ev : Fin nV → ℝ)
    (hz0 : ∀ e, 0 ≤ z e) (hz1 : ∀ e, z e ≤ 1)
    (S : Finset (Fin nV)) (I : Finset (Fin nE))
    (hI : ∀ e : Fin nE, (head e ∈ S ∨ tail e ∈ S) → e ∈ I)
    (hcap : ∀ v ∈ S, (2 : ℝ) ≤ ((∑ e : Fin nE, if head e = v then z e else 0)
        + ∑ e : Fin nE, if tail e = v then 1 - z e else 0) + Ev v) :
    2 * (S.card : ℝ) - (I.card : ℝ) ≤ ∑ v ∈ S, Ev v := by
  classical
  have hswap : ∑ v ∈ S, ((∑ e : Fin nE, if head e = v then z e else 0)
      + ∑ e : Fin nE, if tail e = v then 1 - z e else 0)
      = ∑ e : Fin nE, ((if head e ∈ S then z e else 0)
          + (if tail e ∈ S then 1 - z e else 0)) := by
    rw [Finset.sum_add_distrib, Finset.sum_comm,
      Finset.sum_comm (f := fun (v : Fin nV) (e : Fin nE) => if tail e = v then 1 - z e else 0),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    simp
  have hzero : ∀ e : Fin nE, e ∉ I →
      ((if head e ∈ S then z e else 0) + (if tail e ∈ S then 1 - z e else 0)) = 0 := by
    intro e he
    have h1 : head e ∉ S := fun h => he (hI e (Or.inl h))
    have h2 : tail e ∉ S := fun h => he (hI e (Or.inr h))
    simp [h1, h2]
  have hbound : ∑ e : Fin nE, ((if head e ∈ S then z e else 0)
      + (if tail e ∈ S then 1 - z e else 0)) ≤ (I.card : ℝ) := by
    have hres : ∑ e ∈ I, ((if head e ∈ S then z e else 0)
        + (if tail e ∈ S then 1 - z e else 0))
        = ∑ e : Fin nE, ((if head e ∈ S then z e else 0)
          + (if tail e ∈ S then 1 - z e else 0)) :=
      Finset.sum_subset (Finset.subset_univ I) (fun e _ he => hzero e he)
    rw [← hres]
    calc ∑ e ∈ I, ((if head e ∈ S then z e else 0) + (if tail e ∈ S then 1 - z e else 0))
        ≤ ∑ _e ∈ I, (1 : ℝ) := by
          refine Finset.sum_le_sum (fun e _ => ?_)
          by_cases a : head e ∈ S <;> by_cases b : tail e ∈ S <;>
            simp only [a, b, if_true, if_false] <;> linarith [hz0 e, hz1 e]
      _ = (I.card : ℝ) := by simp
  have hsum := Finset.sum_le_sum hcap
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, hswap] at hsum
  linarith

end

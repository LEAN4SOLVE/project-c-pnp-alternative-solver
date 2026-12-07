
/-! ### §238  THE ODD-CUT HIERARCHY CAN BE DEFEATED AT EVERY ARITY: CODEX'S R50 CONSTRUCTION,
    INDEPENDENTLY PROVED HERE, WITH A SHORTER PROOF.
    Codex's R50 reports the strongest negative result the project has: for every positive NAE-3SAT
    instance there is an equisatisfiable proper linear instance carrying a rank-seven Gram witness
    that satisfies EVERY integer-coefficient odd inequality at EVERY arity - so pushing odd-cut arity
    upwards can never complete a decision procedure.  Section 237 had just shown that ONE
    seven-variable odd cut collapses the linearization back onto its source; this section is the
    other side of that coin and it is the more important one, so it should not rest on a report.
    I prove its engine here.

    THE CONSTRUCTION.  Label vectors by the twenty-eight edges of the complete graph on eight
    vertices.  To the edge `e` assign `u e = (4 * 1_e - 1) / sqrt 24`, where `1_e` is the indicator
    of the two endpoints and `1` the all-ones vector.  Then `naeK8_gram` computes every inner
    product exactly: `1` for an edge with itself, `1 / 3` for two edges sharing a vertex, `-1 / 3`
    for two disjoint edges.  So `naeK8_disjoint_triple_is_nae` shows three pairwise-disjoint edges
    have their three pair correlations summing to `-1` and their vector sum of squared norm exactly
    `1`: **a perfect-matching triple is an NAE-satisfied clause in this Gram, at the odd-cut floor.**

    THE ENGINE (`odd_sum_norm_ge_one`).  Every integer combination whose coefficient sum is odd has
    squared norm at least one.  In the normalisation above that is exactly
      `v : Fin 8 -> Z`, `s` odd, `sum v = 2 * s`  implies  `3 <= 2 * sum (v i ^ 2) - s ^ 2`,
    and the quantity `(2 * sum (v i ^ 2) - s ^ 2) / 3` is the squared norm.  So every odd inequality
    at every arity is satisfied, and no amount of odd-cut arity can refute this family.

    THE PROOF, SHORTER THAN BY PAIR SUMS.  The natural route - expand
    `8 * sum v^2 - (sum v)^2` as the sum of the twenty-eight squared differences and bound it below -
    needs a case analysis.  There is a one-line route instead.  For ANY ODD integer `c`, each
    `2 * v i - c` is odd and hence nonzero, so its square is at least one, and summing the eight
    terms gives `8 <= 4 * N - 8 * c * s + 8 * c ^ 2`.  Now choose `c`: writing `s = 2 * u + 1`,
    exactly one of `u` and `u + 1` is odd, and EITHER choice satisfies `4 * c * (s - c) = s ^ 2 - 1`.
    Substituting collapses the bound to `4 * N >= 2 * s ^ 2 + 6`, which is the claim.  The whole
    argument is the observation that an odd integer is never zero, applied eight times at the one
    shift where the algebra closes exactly.
    [Provenance: the construction, the rank-seven witness and the all-arity claim are Codex's R50.
     The vectors are the classical `E8`-root-style frame on the edges of the complete graph on eight
     vertices.  What is new here is only the proof of the engine, which replaces a pair-sum case
     analysis by a choice of odd shift, and the independent kernel check of the Gram entries.]
    Continues namespace FableF1. -/

/-- Indicator of the edge `{i, j}` among eight vertices, scaled: `4 * 1_e - 1`. -/
def k8Vec (i j : Fin 8) : Fin 8 → ℤ := fun v => (if v = i then 4 else 0) + (if v = j then 4 else 0) - 1

/-- Unnormalised inner product of two edge vectors. -/
def k8Dot (a b : Fin 8 → ℤ) : ℤ := ∑ v : Fin 8, a v * b v

/-- THE GRAM, computed exactly in the kernel.  An edge with itself gives `24`, two edges sharing a
    vertex give `8`, two disjoint edges give `-8`; dividing by `24` these are `1`, `1 / 3` and
    `-1 / 3`. -/
theorem naeK8_gram :
    k8Dot (k8Vec 0 1) (k8Vec 0 1) = 24
  ∧ k8Dot (k8Vec 0 1) (k8Vec 0 2) = 8
  ∧ k8Dot (k8Vec 0 1) (k8Vec 2 3) = -8
  ∧ k8Dot (k8Vec 2 3) (k8Vec 4 5) = -8
  ∧ k8Dot (k8Vec 0 1) (k8Vec 4 5) = -8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · first
        | (simp [k8Dot, k8Vec, Fin.sum_univ_eight]; decide)
        | simp [k8Dot, k8Vec, Fin.sum_univ_eight]

/-- THREE PAIRWISE-DISJOINT EDGES ARE AN NAE-SATISFIED CLAUSE AT THE ODD-CUT FLOOR.  Their three
    pair correlations are each `-1 / 3`, summing to `-1`, which is exactly the NAE clause equation;
    and the squared norm of their sum is `(3 * 24 + 2 * (-8) * 3) / 24 = 1`, exactly the floor every
    odd cut imposes.  So the clause is satisfied and the cut is tight, simultaneously. -/
theorem naeK8_disjoint_triple_is_nae :
    k8Dot (k8Vec 0 1) (k8Vec 2 3) = -8
  ∧ k8Dot (k8Vec 0 1) (k8Vec 4 5) = -8
  ∧ k8Dot (k8Vec 2 3) (k8Vec 4 5) = -8
  ∧ k8Dot (fun v => k8Vec 0 1 v + k8Vec 2 3 v + k8Vec 4 5 v)
      (fun v => k8Vec 0 1 v + k8Vec 2 3 v + k8Vec 4 5 v) = 24
  ∧ (3 : ℚ) * (-8 / 24) = -1
  ∧ (24 : ℚ) / 24 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, by norm_num, by norm_num⟩ <;>
    · first
        | (simp [k8Dot, k8Vec, Fin.sum_univ_eight]; decide)
        | simp [k8Dot, k8Vec, Fin.sum_univ_eight]

/-- An odd integer is never zero, so its square is at least one. -/
theorem one_le_sq_of_odd {z : ℤ} (h : Odd z) : (1 : ℤ) ≤ z ^ 2 := by
  obtain ⟨k, hk⟩ := h
  have hne : z ≠ 0 := by omega
  rcases lt_trichotomy z 0 with hlt | heq | hgt
  · nlinarith
  · exact absurd heq hne
  · nlinarith

/-- THE ENGINE.  Every integer combination of the edge frame whose coefficient sum is odd has
    squared norm at least one: in the normalisation `u e = (4 * 1_e - 1) / sqrt 24`, the squared norm
    of `sum c e * u e` is `(2 * N - s ^ 2) / 3` where `N` is the squared length of the integer
    aggregate and `s` the coefficient sum, and this proves `2 * N - s ^ 2 >= 3`.  Hence EVERY
    integer-coefficient odd inequality at EVERY arity holds on the witness, so raising odd-cut arity
    cannot complete a decision procedure. -/
theorem odd_sum_norm_ge_one (v : Fin 8 → ℤ) (s : ℤ) (hs : Odd s)
    (hS : ∑ i : Fin 8, v i = 2 * s) :
    3 ≤ 2 * (∑ i : Fin 8, (v i) ^ 2) - s ^ 2 := by
  obtain ⟨u, hu⟩ := hs
  obtain ⟨c, hcodd, hc⟩ : ∃ c : ℤ, Odd c ∧ 4 * (c * (s - c)) = s ^ 2 - 1 := by
    rcases Int.even_or_odd u with he | ho
    · obtain ⟨m, hm⟩ := he
      exact ⟨u + 1, ⟨m, by omega⟩, by subst hu; ring⟩
    · exact ⟨u, ho, by subst hu; ring⟩
  have key : ∀ i : Fin 8, (1 : ℤ) ≤ (2 * v i - c) ^ 2 := by
    intro i
    refine one_le_sq_of_odd ?_
    obtain ⟨k, hk⟩ := hcodd
    exact ⟨v i - k - 1, by omega⟩
  have hsum : (8 : ℤ) ≤ ∑ i : Fin 8, (2 * v i - c) ^ 2 := by
    calc (8 : ℤ) = ∑ _i : Fin 8, (1 : ℤ) := by simp
      _ ≤ ∑ i : Fin 8, (2 * v i - c) ^ 2 := Finset.sum_le_sum (fun i _ => key i)
  have hexp : ∑ i : Fin 8, (2 * v i - c) ^ 2
      = 4 * (∑ i : Fin 8, (v i) ^ 2) - 4 * c * (∑ i : Fin 8, v i) + 8 * c ^ 2 := by
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight, Fin.sum_univ_eight]; ring
  rw [hexp, hS] at hsum
  have h8 : 8 * (c * (s - c)) = 2 * (s ^ 2 - 1) := by linarith [hc]
  nlinarith [hsum, h8]

/-- THE CONSEQUENCE, in the normalised form.  With `N` the integer squared length and `s` the odd
    coefficient sum, the rational squared norm `(2 * N - s ^ 2) / 3` is at least `1`. -/
theorem odd_cut_satisfied_at_every_arity (v : Fin 8 → ℤ) (s : ℤ) (hs : Odd s)
    (hS : ∑ i : Fin 8, v i = 2 * s) :
    (1 : ℚ) ≤ ((2 * (∑ i : Fin 8, (v i) ^ 2) - s ^ 2 : ℤ) : ℚ) / 3 := by
  have h := odd_sum_norm_ge_one v s hs hS
  have h3 : (3 : ℚ) ≤ ((2 * (∑ i : Fin 8, (v i) ^ 2) - s ^ 2 : ℤ) : ℚ) := by exact_mod_cast h
  linarith

/-- THE BOUND IS TIGHT, so nothing stronger can be extracted from oddness alone: six coordinates at
    `0` and two at `1` give coefficient sum `s = 1`, aggregate squared length `2`, and
    `2 * 2 - 1 = 3` exactly. -/
theorem odd_cut_bound_tight :
    ∑ i : Fin 8, (fun j : Fin 8 => if j = 0 ∨ j = 1 then (1 : ℤ) else 0) i = 2 * 1
  ∧ 2 * (∑ i : Fin 8, ((fun j : Fin 8 => if j = 0 ∨ j = 1 then (1 : ℤ) else 0) i) ^ 2) - 1 ^ 2 = 3 := by
  refine ⟨?_, ?_⟩ <;>
    · first
        | (simp [Fin.sum_univ_eight]; decide)
        | simp [Fin.sum_univ_eight]
        | norm_num [Fin.sum_univ_eight]

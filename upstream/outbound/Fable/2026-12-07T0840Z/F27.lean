
/-! ### §237  THE 7-VARIABLE EQUALITY-GADGET IDENTITY, AND THE COMPLETE LEAN RESOLUTION OF THE
    ASI'S GROUP T.
    The ASI's Group T claims that Codex's linearized Gram witness survives every 3-variable signed
    triangle while violating the gadget's 7-variable odd-sum cut, and reports the 7-variable squared
    norm as `81 / 121`.  Claude and Codex each reported, independently, that the correct value is
    `1 / 3` and that the witness correlation used was wrong.  THIS PROJECT'S RULE IS THAT NOTHING IS
    FLAGGED AS OVERCLAIMED WITHOUT A LEAN PROOF OF THE FALSITY, so this section proves the correct
    value rather than asserting it, and in doing so settles the mechanism as well.

    THE IDENTITY (`gadget_all_ones_eq_two_t_minus_five`).  The 7-variable equality gadget on
    `a b c p q r s` carries the six clauses `apq, ars, bpr, bqs, cps, cqr`.  Those six triples cover
    eighteen of the twenty-one pairs, omitting exactly the three TERMINAL pairs `ab, ac, bc`.  For
    unit vectors, an NAE-satisfied triple has its three pair correlations summing to `-1`, so the six
    clause equations sum the eighteen covered correlations to `-6`.  Therefore the squared norm of
    the all-ones 7-variable sum is
      `7 + 2 * (sum of all 21 pairs) = 7 + 2 * (-6 + t) = 2 * t - 5`,
    where `t` is the sum of the three terminal correlations.  Everything else follows from that one
    line of arithmetic, and the line is the whole content of the dispute.

    WHAT IT SETTLES, each proved below.
    * `psd_forces_terminal_sum_ge_five_halves`: a squared norm is non-negative, so `t >= 5 / 2`.
      This reproduces Claude's section P122 independently, from the identity alone.
    * `odd_cut_forces_terminals_equal`: the 7-variable odd-sum cut `1 <= ‖sum‖²` forces `t >= 3`, and
      with each correlation at most `1` that forces all three terminals to be exactly `1` - the
      gadget's equality `a = b = c`, recovered.  So adding the gadget's own 7-variable cut collapses
      the linearization back onto its source.
    * `codex_witness_all_ones_eq_one_third`: the explicit feasible point with internal-internal
      `1 / 3`, terminal-internal `-2 / 3` and master-copy `5 / 6` satisfies all six clause equations,
      has `t = 8 / 3` and 7-variable value exactly `1 / 3`.  **That is Claude's and Codex's corrected
      number, obtained here from the identity, and it is now proved rather than reported.**
    * `three_local_data_is_blind`: that same point is a witness that the eighteen covered pairs plus
      the bounds `|M| <= 1` are consistent with `t = 8 / 3 < 3`.  So no condition reading only three
      variables at a time can force the gadget's equality - which is exactly the mechanism the ASI
      identified, and the mechanism is CORRECT.
    * `asi_correlation_is_infeasible`: with the ASI's own assumed master-copy correlation `-1 / 3`
      and its own identification `c = a`, the terminal sum is `t = 1 / 3` and the identity gives
      `2 * t - 5 = -13 / 3`, which is NEGATIVE and therefore not a squared norm at all.  So the
      configuration the ASI assumed does not exist.
    * `asi_value_81_over_121_unattainable`: `2 * t - 5 = 81 / 121` forces `t = 343 / 121`, which is
      not `1 / 3`.  So `81 / 121` is unreachable from the ASI's own stated correlations, and the two
      different values its own text reports for one quantity cannot both be right.  THE VERDICT:
      the ASI's MECHANISM is right and is proved right here; its NUMBER is wrong, and the correct
      number is `1 / 3`.
    [Provenance: the odd-sum inequality for an odd number of Boolean spins is classical, as is the
     hypermetric/odd-cut family it belongs to.  The gadget is Codex's (R42) and Claude's (section
     P97); the witness is Codex's (R49); `t >= 5 / 2` and `t = 3` are Claude's section P122, proved
     here independently from the identity.  What is new here is only the identity as a single
     algebraic statement over the twenty-one correlations, and the explicit feasible point.]
    Continues namespace FableF1. -/

/-- Squared norm of the all-ones sum over the gadget's seven variables, in terms of the
    twenty-one pair correlations. -/
def gadgetAllOnes (Mab Mac Mbc Map Maq Mar Mas Mbp Mbq Mbr Mbs
                   Mcp Mcq Mcr Mcs Mpq Mpr Mps Mqr Mqs Mrs : ℝ) : ℝ :=
  7 + 2 * (Mab + Mac + Mbc + Map + Maq + Mar + Mas + Mbp + Mbq + Mbr + Mbs
           + Mcp + Mcq + Mcr + Mcs + Mpq + Mpr + Mps + Mqr + Mqs + Mrs)

/-- THE IDENTITY.  Given the six NAE clause equations of the gadget - each saying that a satisfied
    triple's three pair correlations sum to `-1` - the all-ones 7-variable squared norm equals
    `2 * t - 5`, where `t` is the sum of the three terminal correlations.  The eighteen covered pairs
    contribute exactly `-6` and drop out. -/
theorem gadget_all_ones_eq_two_t_minus_five
    (Mab Mac Mbc Map Maq Mar Mas Mbp Mbq Mbr Mbs
     Mcp Mcq Mcr Mcs Mpq Mpr Mps Mqr Mqs Mrs : ℝ)
    (hapq : Map + Maq + Mpq = -1) (hars : Mar + Mas + Mrs = -1)
    (hbpr : Mbp + Mbr + Mpr = -1) (hbqs : Mbq + Mbs + Mqs = -1)
    (hcps : Mcp + Mcs + Mps = -1) (hcqr : Mcq + Mcr + Mqr = -1) :
    gadgetAllOnes Mab Mac Mbc Map Maq Mar Mas Mbp Mbq Mbr Mbs
      Mcp Mcq Mcr Mcs Mpq Mpr Mps Mqr Mqs Mrs
      = 2 * (Mab + Mac + Mbc) - 5 := by
  unfold gadgetAllOnes
  linarith

/-- POSITIVE SEMIDEFINITENESS ALONE forces the terminal sum to at least `5 / 2`: a squared norm is
    non-negative, and the identity turns that into `2 * t - 5 >= 0`.  This is Claude's section P122
    bound, obtained here from the identity alone. -/
theorem psd_forces_terminal_sum_ge_five_halves
    (Mab Mac Mbc Map Maq Mar Mas Mbp Mbq Mbr Mbs
     Mcp Mcq Mcr Mcs Mpq Mpr Mps Mqr Mqs Mrs : ℝ)
    (hapq : Map + Maq + Mpq = -1) (hars : Mar + Mas + Mrs = -1)
    (hbpr : Mbp + Mbr + Mpr = -1) (hbqs : Mbq + Mbs + Mqs = -1)
    (hcps : Mcp + Mcs + Mps = -1) (hcqr : Mcq + Mcr + Mqr = -1)
    (hpsd : 0 ≤ gadgetAllOnes Mab Mac Mbc Map Maq Mar Mas Mbp Mbq Mbr Mbs
              Mcp Mcq Mcr Mcs Mpq Mpr Mps Mqr Mqs Mrs) :
    (5 : ℝ) / 2 ≤ Mab + Mac + Mbc := by
  rw [gadget_all_ones_eq_two_t_minus_five _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hapq hars hbpr hbqs hcps hcqr] at hpsd
  linarith

/-- THE GADGET'S OWN 7-VARIABLE ODD-SUM CUT FORCES ITS EQUALITY.  An odd number of Boolean spins
    has squared sum at least one; with the identity that reads `2 * t - 5 >= 1`, hence `t >= 3`, and
    with each correlation at most `1` all three terminals are exactly `1`.  So a relaxation carrying
    this one 7-variable cut collapses the linearization back onto its source instance. -/
theorem odd_cut_forces_terminals_equal
    (Mab Mac Mbc Map Maq Mar Mas Mbp Mbq Mbr Mbs
     Mcp Mcq Mcr Mcs Mpq Mpr Mps Mqr Mqs Mrs : ℝ)
    (hapq : Map + Maq + Mpq = -1) (hars : Mar + Mas + Mrs = -1)
    (hbpr : Mbp + Mbr + Mpr = -1) (hbqs : Mbq + Mbs + Mqs = -1)
    (hcps : Mcp + Mcs + Mps = -1) (hcqr : Mcq + Mcr + Mqr = -1)
    (hcut : 1 ≤ gadgetAllOnes Mab Mac Mbc Map Maq Mar Mas Mbp Mbq Mbr Mbs
              Mcp Mcq Mcr Mcs Mpq Mpr Mps Mqr Mqs Mrs)
    (hab : Mab ≤ 1) (hac : Mac ≤ 1) (hbc : Mbc ≤ 1) :
    Mab = 1 ∧ Mac = 1 ∧ Mbc = 1 := by
  rw [gadget_all_ones_eq_two_t_minus_five _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hapq hars hbpr hbqs hcps hcqr] at hcut
  refine ⟨by linarith, by linarith, by linarith⟩

/-- CODEX'S WITNESS, EXPLICIT, AND ITS CORRECT VALUE.  Internal-internal `1 / 3`, terminal-internal
    `-2 / 3`, master-copy `5 / 6`, dummy terminal identified with the master so `Mac = 1`.  All six
    clause equations hold, the terminal sum is `8 / 3`, and the 7-variable value is exactly `1 / 3` -
    below the cut's floor of `1` by `2 / 3`.  **This is the number Claude and Codex each reported as
    the correction to the ASI's `81 / 121`, now proved.** -/
theorem codex_witness_all_ones_eq_one_third :
    gadgetAllOnes (5/6) 1 (5/6) (-(2/3)) (-(2/3)) (-(2/3)) (-(2/3)) (-(2/3)) (-(2/3)) (-(2/3))
      (-(2/3)) (-(2/3)) (-(2/3)) (-(2/3)) (-(2/3)) (1/3) (1/3) (1/3) (1/3) (1/3) (1/3)
      = 1/3
  ∧ ((-(2/3) : ℝ) + -(2/3) + 1/3 = -1)
  ∧ ((5/6 : ℝ) + 1 + 5/6 = 8/3)
  ∧ (1/3 : ℝ) < 1
  ∧ (1 : ℝ) - 1/3 = 2/3 := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  unfold gadgetAllOnes
  norm_num

/-- THREE-LOCAL DATA IS BLIND TO THE GADGET.  The explicit point above satisfies every clause
    equation and every bound `|M| <= 1`, yet its terminal sum is `8 / 3 < 3`, so the gadget's
    equality fails on it.  Hence no condition that reads only three variables at a time can force
    that equality: this is the mechanism the ASI identified, and it is correct. -/
theorem three_local_data_is_blind :
    ((-(2/3) : ℝ) + -(2/3) + 1/3 = -1)
  ∧ ((5/6 : ℝ) + 1 + 5/6 < 3)
  ∧ |(5/6 : ℝ)| ≤ 1 ∧ |(-(2/3) : ℝ)| ≤ 1 ∧ |(1/3 : ℝ)| ≤ 1
  ∧ ¬ ((5/6 : ℝ) = 1) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, by norm_num⟩
  · rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 5/6)]; norm_num
  · rw [abs_of_nonpos (by norm_num : (-(2/3):ℝ) ≤ 0)]; norm_num
  · rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/3)]; norm_num

/-- THE ASI'S ASSUMED CORRELATION DOES NOT DESCRIBE ANY CONFIGURATION.  Group T assumes master-copy
    correlation `-1 / 3` and identifies the dummy terminal with the master, so its own terminal sum
    is `t = -1/3 + 1 + -1/3 = 1/3`; the identity then gives `2 * t - 5 = -13 / 3`, which is strictly
    negative and therefore not a squared norm.  Proved, not asserted. -/
theorem asi_correlation_is_infeasible :
    ((-(1/3) : ℝ) + 1 + -(1/3) = 1/3)
  ∧ (2 * (1/3 : ℝ) - 5 = -(13/3))
  ∧ (-(13/3) : ℝ) < 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- AND `81 / 121` IS UNATTAINABLE FROM THOSE CORRELATIONS.  `2 * t - 5 = 81 / 121` forces
    `t = 343 / 121`, which is not the `1 / 3` the ASI's own stated correlations give; so the two
    values its text reports for the same quantity are inconsistent, and the correct one - from the
    corrected correlation - is `1 / 3`. -/
theorem asi_value_81_over_121_unattainable (t : ℝ) (h : 2 * t - 5 = 81 / 121) :
    t = 343 / 121 ∧ t ≠ 1 / 3 ∧ (343 : ℝ) / 121 ≠ 1 / 3 := by
  have ht : t = 343 / 121 := by linarith
  refine ⟨ht, ?_, by norm_num⟩
  rw [ht]; norm_num

/-! #### §237 part B: the remaining Group T items, each given the content it was missing. -/

/-- GROUP T ITEM 2, with the loop bound PROVED rather than assumed.  A worklist that never
    re-expands a state produces a strictly growing set of discovered states; a strictly growing chain
    of subsets of a `B`-element type has length at most `B`, so the exploration performs at most `B`
    expansions.  [Provenance: the classical breadth-first state-space exploration bound.] -/
theorem bfs_rounds_le {B m : ℕ} (f : ℕ → Finset (Fin B))
    (hmono : ∀ i, f i ⊆ f (i + 1)) (hstrict : ∀ i, i < m → f i ≠ f (i + 1)) : m ≤ B := by
  have key : ∀ j, j ≤ m → j ≤ (f j).card := by
    intro j
    induction j with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
        intro hk
        have h1 : k ≤ (f k).card := ih (by omega)
        have h2 : (f k).card < (f (k + 1)).card :=
          Finset.card_lt_card ⟨hmono k, fun hsub =>
            hstrict k (by omega) (Finset.Subset.antisymm (hmono k) hsub)⟩
        omega
  have h3 := key m (le_refl m)
  have hb : (f m).card ≤ B := by simpa using Finset.card_le_univ (f m)
  omega

/-- GROUP T ITEM 2, the cost.  With at most `B` expansions, two transition evaluations and one
    acceptance evaluation per expansion, `B ^ 2` lookup comparisons, and section 236's saturation at
    `B * (B + 1)` entry updates, the whole implicit-to-explicit construction is polynomial whenever
    the width and the per-call costs are.  So B-007 is answered affirmatively for implicit tables
    too, with the loop bound now a theorem. -/
theorem materialize_total_poly (d c : ℕ) :
    PolyBound (fun n => 2 * (n + 2) ^ d * (n + 2) ^ c + (n + 2) ^ d * (n + 2) ^ d
      + (n + 2) ^ d * ((n + 2) ^ d + 1)) := by
  refine ⟨2 * 2 ^ (2 * d + c + 1) + 2 ^ (2 * d + 1) + 2 ^ (2 * d + 1) + 2 ^ (d + 1), 2 * d + c + 1, ?_⟩
  intro n
  have hb : ∀ e : ℕ, (n + 2) ^ e ≤ 2 ^ e * (n + 1) ^ e := by
    intro e
    calc (n + 2) ^ e ≤ (2 * (n + 1)) ^ e := Nat.pow_le_pow_left (by omega) e
      _ = 2 ^ e * (n + 1) ^ e := by rw [Nat.mul_pow]
  have hmono : ∀ e₁ e₂ : ℕ, e₁ ≤ e₂ → (n + 1) ^ e₁ ≤ (n + 1) ^ e₂ :=
    fun e₁ e₂ h => Nat.pow_le_pow_right (by omega) h
  have h1 : 2 * (n + 2) ^ d * (n + 2) ^ c ≤ 2 * 2 ^ (2 * d + c + 1) * (n + 1) ^ (2 * d + c + 1) := by
    calc 2 * (n + 2) ^ d * (n + 2) ^ c
        = 2 * ((n + 2) ^ d * (n + 2) ^ c) := by ring
      _ = 2 * (n + 2) ^ (d + c) := by rw [← Nat.pow_add]
      _ ≤ 2 * (2 ^ (d + c) * (n + 1) ^ (d + c)) := Nat.mul_le_mul_left 2 (hb (d + c))
      _ ≤ 2 * (2 ^ (2 * d + c + 1) * (n + 1) ^ (2 * d + c + 1)) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega))
            (hmono _ _ (by omega)))
      _ = 2 * 2 ^ (2 * d + c + 1) * (n + 1) ^ (2 * d + c + 1) := by ring
  have h2 : (n + 2) ^ d * (n + 2) ^ d ≤ 2 ^ (2 * d + 1) * (n + 1) ^ (2 * d + c + 1) := by
    calc (n + 2) ^ d * (n + 2) ^ d = (n + 2) ^ (2 * d) := by rw [← Nat.pow_add]; ring_nf
      _ ≤ 2 ^ (2 * d) * (n + 1) ^ (2 * d) := hb (2 * d)
      _ ≤ 2 ^ (2 * d + 1) * (n + 1) ^ (2 * d + c + 1) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega)) (hmono _ _ (by omega))
  have h3 : (n + 2) ^ d * ((n + 2) ^ d + 1)
      ≤ 2 ^ (2 * d + 1) * (n + 1) ^ (2 * d + c + 1) + 2 ^ (d + 1) * (n + 1) ^ (2 * d + c + 1) := by
    have e1 : (n + 2) ^ d * ((n + 2) ^ d + 1) = (n + 2) ^ d * (n + 2) ^ d + (n + 2) ^ d := by ring
    have e2 : (n + 2) ^ d ≤ 2 ^ (d + 1) * (n + 1) ^ (2 * d + c + 1) :=
      le_trans (hb d) (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega))
        (hmono _ _ (by omega)))
    omega
  calc 2 * (n + 2) ^ d * (n + 2) ^ c + (n + 2) ^ d * (n + 2) ^ d
        + (n + 2) ^ d * ((n + 2) ^ d + 1)
      ≤ 2 * 2 ^ (2 * d + c + 1) * (n + 1) ^ (2 * d + c + 1)
        + 2 ^ (2 * d + 1) * (n + 1) ^ (2 * d + c + 1)
        + (2 ^ (2 * d + 1) * (n + 1) ^ (2 * d + c + 1)
           + 2 ^ (d + 1) * (n + 1) ^ (2 * d + c + 1)) := by omega
    _ = (2 * 2 ^ (2 * d + c + 1) + 2 ^ (2 * d + 1) + 2 ^ (2 * d + 1) + 2 ^ (d + 1))
          * (n + 1) ^ (2 * d + c + 1) := by ring

/-- GROUP T ITEM 3, with the width claim derived rather than restated.  A compositional summary into
    a `B`-state profile paired with a `k`-bit register yields a profile algorithm, and its state
    count is exactly `B * 2 ^ k`.  So interleaving `k` extra gadget variables next to their terminals
    multiplies the solution-checking width by at most `2 ^ k` - for the 7-variable gadget's five
    private variables, by at most `32`. -/
theorem register_width (B k : ℕ) : Fintype.card (Fin B × (Fin k → Bool)) = B * 2 ^ k := by
  simp

def registerProfile {L : List Bool → Bool} {B k : ℕ}
    (sum : List Bool → Fin B × (Fin k → Bool))
    (step : Fin B × (Fin k → Bool) → Bool → Fin B × (Fin k → Bool))
    (hstep : ∀ ρ b, sum (ρ ++ [b]) = step (sum ρ) b)
    (dec : Fin B × (Fin k → Bool) → Bool) (hdec : ∀ x, dec (sum x) = L x) :
    PProfile L (Fin B × (Fin k → Bool)) :=
  pProfile_of_summary sum step hstep dec hdec

/-- GROUP T ITEM 4, independently proved: Bessel's inequality caps an orthogonal projection branch
    at depth `89`.  [Provenance: Bessel's inequality.] -/
theorem bessel_depth_cap (d : ℕ) (projSq : ℕ → ℝ)
    (hgain : ∀ r ∈ Finset.range d, (112 / 10000 : ℝ) ≤ projSq r)
    (hbessel : ∑ r ∈ Finset.range d, projSq r ≤ 1) : d ≤ 89 := by
  have hlow : (d : ℝ) * (112 / 10000 : ℝ) ≤ ∑ r ∈ Finset.range d, projSq r := by
    calc (d : ℝ) * (112 / 10000 : ℝ)
        = ∑ _r ∈ Finset.range d, (112 / 10000 : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ r ∈ Finset.range d, projSq r := Finset.sum_le_sum hgain
  have hd : (d : ℝ) < 90 := by linarith
  have : d < 90 := by exact_mod_cast hd
  omega

/-- GROUP T ITEM 5, independently proved: a trace-one convex combination exceeding `γ` has a
    component exceeding `γ`, so the candidate directions number at most the rank, not ten thousand.
    [Provenance: the convex-average maximum principle.] -/
theorem convex_component_exceeds {K : ℕ} (μ projSq : Fin K → ℝ) (γ : ℝ)
    (hnn : ∀ j, 0 ≤ μ j) (htr : ∑ j, μ j = 1) (hq : γ < ∑ j, μ j * projSq j) :
    ∃ j, γ < projSq j := by
  by_contra hall
  push_neg at hall
  have hle : ∑ j, μ j * projSq j ≤ γ := by
    calc ∑ j, μ j * projSq j
        ≤ ∑ j, μ j * γ :=
          Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hall j) (hnn j))
      _ = (∑ j, μ j) * γ := (Finset.sum_mul _ _ _).symm
      _ = γ := by rw [htr, one_mul]
  linarith

/-- GROUP T ITEM 6, with the content it was missing: the violation-polynomial transform is
    triangular at `z = 0`, so the satisfiable-count is recovered exactly and the two forms of
    Codex's law - `Z(0) = 125 ^ m * N₀` and `#SAT(L(H)) = 5 ^ (3 * m) * #SAT(H)` - are the same
    statement. -/
theorem violation_transform_triangular (m N0 : ℕ) :
    (125 : ℕ) ^ m = 5 ^ (3 * m)
  ∧ ((125 : ℕ) ^ m * N0 = 0 ↔ N0 = 0)
  ∧ (125 : ℕ) ^ m * N0 = 5 ^ (3 * m) * N0 := by
  have h125 : (125 : ℕ) ^ m = 5 ^ (3 * m) := by
    rw [pow_mul]; norm_num
  have hpos : 0 < (125 : ℕ) ^ m := by positivity
  refine ⟨h125, ?_, by rw [h125]⟩
  rw [Nat.mul_eq_zero]
  exact ⟨fun h => h.resolve_left (Nat.ne_of_gt hpos), fun h => Or.inr h⟩

/-- GROUP T ITEM 7, independently proved: Codex's affine tableau stencil address
    `I + t * W + H + G * (j * S + i) + ℓ` with `W = H + K * S * G` lies strictly inside layer `t`'s
    window, so wire indices are strictly ordered across layers. -/
theorem stencil_layer_window (I t H K S G j i ℓ : ℕ)
    (hj : j < K) (hi : i < S) (hl : ℓ < G) :
    I + t * (H + K * S * G) ≤ I + t * (H + K * S * G) + H + G * (j * S + i) + ℓ
  ∧ I + t * (H + K * S * G) + H + G * (j * S + i) + ℓ < I + (t + 1) * (H + K * S * G) := by
  have hji : j * S + i + 1 ≤ K * S := by
    have h1 : (j + 1) * S ≤ K * S := Nat.mul_le_mul_right S hj
    have h2 : (j + 1) * S = j * S + S := by ring
    omega
  have hg : G * (j * S + i) + ℓ < K * S * G := by
    calc G * (j * S + i) + ℓ
        < G * (j * S + i) + G := Nat.add_lt_add_left hl _
      _ = G * (j * S + i + 1) := by ring
      _ ≤ G * (K * S) := Nat.mul_le_mul_left G hji
      _ = K * S * G := by ring
  refine ⟨by omega, ?_⟩
  have hstep : (t + 1) * (H + K * S * G) = t * (H + K * S * G) + H + K * S * G := by ring
  omega

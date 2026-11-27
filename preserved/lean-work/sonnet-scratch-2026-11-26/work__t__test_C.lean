import PCBase
noncomputable section
open Real


/-! # §102  [Sonnet] A COSTED universal search in an abstract machine model (claims 076, 092, 093; ledger rows 1476, 1492, 1493).
The machine model is abstract: `run p x t` is what program `p` has output on input `x` after `t` steps, monotone in `t`, and the
verifier is an arbitrary Boolean function with its cost bounded by `V`.  Stage `k` runs program `p ≤ k` for `2^(k-p)` steps and
verifies each output.  Nothing else about the machines is assumed, so the result holds for every concrete model that supplies these two
functions; formalising a particular machine (tape layout, encoding) is the part of rows 1476/1492 that remains. -/

structure SearchModel (Inst Wit : Type) where
  Prog : Type
  enc : ℕ → Prog
  run : Prog → Inst → ℕ → Option Wit
  mono : ∀ p x t t' w, t ≤ t' → run p x t = some w → run p x t' = some w
  verify : Inst → Wit → Bool

/-- [Sonnet] stage/program pairs `(k, p)`, `1 ≤ p ≤ k ≤ K`, in dovetailing order. -/
def levinPairs (K : ℕ) : List (ℕ × ℕ) :=
  (List.range K).flatMap fun k => (List.range (k + 1)).map fun p => (k + 1, p + 1)

theorem mem_levinPairs {K k p : ℕ} : (k, p) ∈ levinPairs K ↔ 1 ≤ p ∧ p ≤ k ∧ k ≤ K := by
  simp only [levinPairs, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨k', hk', p', hp', rfl, rfl⟩
    omega
  · rintro ⟨h1, h2, h3⟩
    exact ⟨k - 1, by omega, p - 1, by omega, by omega, by omega⟩

/-- [Sonnet] the search: the first verified output among the dovetailed runs. -/
def levinSearch {Inst Wit : Type} (M : SearchModel Inst Wit) (K : ℕ) (x : Inst) : Option Wit :=
  (levinPairs K).findSome? fun kp => (M.run (M.enc kp.2) x (2 ^ (kp.1 - kp.2))).filter (M.verify x)

/-- [Sonnet] SOUNDNESS: whatever the search returns is verified, whatever the programs are. -/
theorem levinSearch_sound {Inst Wit : Type} (M : SearchModel Inst Wit) (K : ℕ) (x : Inst) (w : Wit)
    (h : levinSearch M K x = some w) : M.verify x w = true := by
  unfold levinSearch at h
  obtain ⟨kp, _, hkp⟩ := List.exists_of_findSome?_eq_some h
  rcases hr : M.run (M.enc kp.2) x (2 ^ (kp.1 - kp.2)) with _ | w'
  · simp [hr] at hkp
  · simp only [hr, Option.filter] at hkp
    split_ifs at hkp with hv
    · cases hkp; exact hv

/-- [Sonnet] on an input with no verified witness the search NEVER answers (it has no NO branch: it cannot decide unsatisfiability). -/
theorem levinSearch_none_of_no_witness {Inst Wit : Type} (M : SearchModel Inst Wit) (x : Inst)
    (hno : ∀ w, M.verify x w = false) (K : ℕ) : levinSearch M K x = none := by
  by_contra h
  obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 h
  have := levinSearch_sound M K x w hw
  rw [hno w] at this
  exact Bool.false_ne_true this

/-- [Sonnet] total fuel spent by the stages up to `K` (stage `k` gives program `p` the budget `2^(k-p)`; with `k = k'+1`, `p = p'+1`). -/
def levinFuel (K : ℕ) : ℕ := ∑ k ∈ Finset.range K, ∑ p ∈ Finset.range (k + 1), 2 ^ (k - p)

theorem levinStage_range (k : ℕ) : ∑ p ∈ Finset.range (k + 1), 2 ^ (k - p) + 1 = 2 ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero]
    have : ∑ p ∈ Finset.range (k + 1), 2 ^ (k + 1 - p) = 2 * ∑ p ∈ Finset.range (k + 1), 2 ^ (k - p) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have : p ≤ k := by simpa [Nat.lt_succ_iff] using Finset.mem_range.1 hp
      rw [show k + 1 - p = (k - p) + 1 by omega, pow_succ]; ring
    rw [this, pow_succ _ (k + 1)]
    omega

theorem levinFuel_closed (K : ℕ) : levinFuel K + K + 2 = 2 ^ (K + 1) := by
  induction K with
  | zero => simp [levinFuel]
  | succ K ih =>
    have h := levinStage_range K
    unfold levinFuel at *
    rw [Finset.sum_range_succ, pow_succ _ (K + 1)]
    rw [pow_succ] at h
    omega

theorem levinFuel_eq_levinTotal (K : ℕ) : levinFuel K = levinTotal K := by
  have h1 := levinFuel_closed K
  have h2 := levinTotal_closed_form K
  omega

theorem levinPairs_length (K : ℕ) : (levinPairs K).length * 2 = K * (K + 1) := by
  induction K with
  | zero => simp [levinPairs]
  | succ K ih =>
    unfold levinPairs at *
    rw [List.range_succ, List.flatMap_append]
    simp only [List.length_append, List.flatMap_singleton, List.length_map, List.length_range] at *
    nlinarith

/-- [Sonnet] COMPLETENESS WITH COST: if some program `p* ≥ 1` outputs a verified witness within `T ≥ 1` steps, then the search with
`K = p* + clog_2 T` stages returns a verified witness, spends at most `2^(p*+2) · T` steps of fuel in all, and makes
at most `K (K+1) / 2` verifier calls (one per dovetailed pair). -/
theorem levinSearch_complete {Inst Wit : Type} (M : SearchModel Inst Wit) (x : Inst) (pstar T : ℕ)
    (hp : 1 ≤ pstar) (hT : 1 ≤ T) (w : Wit) (hrun : M.run (M.enc pstar) x T = some w)
    (hv : M.verify x w = true) :
    (levinSearch M (pstar + Nat.clog 2 T) x).isSome = true ∧
    levinFuel (pstar + Nat.clog 2 T) ≤ 2 ^ (pstar + 2) * T ∧
    (levinPairs (pstar + Nat.clog 2 T)).length * 2 = (pstar + Nat.clog 2 T) * (pstar + Nat.clog 2 T + 1) := by
  refine ⟨?_, ?_, levinPairs_length _⟩
  · by_contra hcon
    have hn : levinSearch M (pstar + Nat.clog 2 T) x = none := by
      simpa using hcon
    unfold levinSearch at hn
    rw [List.findSome?_eq_none_iff] at hn
    have hmem : (pstar + Nat.clog 2 T, pstar) ∈ levinPairs (pstar + Nat.clog 2 T) :=
      mem_levinPairs.2 ⟨hp, by omega, le_refl _⟩
    have h0 := hn _ hmem
    have hfuel : T ≤ 2 ^ (pstar + Nat.clog 2 T - pstar) := by
      rw [show pstar + Nat.clog 2 T - pstar = Nat.clog 2 T by omega]
      exact Nat.le_pow_clog (by norm_num) T
    have hr := M.mono _ x _ _ w hfuel hrun
    simp only [hr, Option.filter, hv] at h0
    simp at h0
  · rw [levinFuel_eq_levinTotal]
    exact bset_levin_total_le_const_mul pstar T hT

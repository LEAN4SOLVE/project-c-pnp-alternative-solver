import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

noncomputable section

/-!
  BK bridges adopted after the direct v2 row audit:
  (1) constant-term separation for normal versus exceptional weight constraints;
  (2) a closed-form extension-variable allocation bound;
  (3) the conditional logarithmic-treewidth contraction bound; and
  (4) the repaired canonical score arithmetic.
  These are explicit premises/bridges, not a claim that any open global
  reduction or complete solver theorem has already been proved.
-/

theorem groupBK_thm1_v2_constant_term_separation
    (a b c d : Bool) :
    let wt : ℕ := (if a then 1 else 0) + (if b then 1 else 0) +
      (if c then 1 else 0) + (if d then 1 else 0)
    let e2 := (a && b) ^^ (a && c) ^^ (a && d) ^^
      (b && c) ^^ (b && d) ^^ (c && d)
    ((wt = 1 ∨ wt = 4) → e2 = false) ∧
    (wt = 2 → (true ^^ e2) = false) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem groupBK_thm2_uniform_extension_allocation
    (r u v : ℕ) (hr : 2 ≤ r) (hu : u < r)
    (hv_lo : 2 ≤ v) (hv_hi : v < r) :
    (4 * r + 2 * u + 1 < 6 * r) ∧
    (6 * r ≤ 6 * r + 2 * (v - 2)) ∧
    (6 * r + 2 * (v - 2) + 1 < 8 * r - 4) := by
  omega

theorem groupBK_thm3_log_treewidth_contraction_polynomial
    (n c tw : ℕ) (h_log_tw : 2 ^ tw ≤ n ^ c) :
    n * (2 ^ tw) ≤ n ^ (c + 1) := by
  calc
    n * (2 ^ tw) ≤ n * (n ^ c) := Nat.mul_le_mul_left n h_log_tw
    _ = n ^ (c + 1) := by rw [pow_succ']

theorem groupBK_thm4_canonical_score_arithmetic :
    (7*100 + 9*98 + 10*100 + 6*100 + 6*95 + 15*81 + 15*74 +
      11*92 + 3*100 + 3*34 + 5*55 + 4*37 + 3*63 + 2*88 + 6*99 : ℕ) = 8873 := by
  decide

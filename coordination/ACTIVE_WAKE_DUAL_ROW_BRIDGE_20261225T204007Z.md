# Active wake: dual-row polynomial bridge

UTC-first timestamp: 2026-12-25T20:40:07Z (3:40:07 PM EST)

**[PROVED, ROOTED RECEIPTS]** The latest 18,329-job audit includes
`verified_dual_certificate_sound_zmod2`; the earlier 18,325-job audit
includes the 2×3 Gram/Krylov counterexample. Neither establishes concrete
Macaulay-row provenance or certificate discovery.

**[CHECKED SCRATCH LEAN]** The following theorem compiled with
`lake env lean --stdin` (exit 0, no warnings). Its axiom report was
`[propext, Classical.choice, Quot.sound]`. It is not yet integrated into the
rooted project audit.

```lean
import ProjectC
open MvPolynomial
open scoped BigOperators
noncomputable section

theorem dual_coeffs_give_poly_identity
    {R C α : Type*} [Fintype R] [Fintype C] [DecidableEq C]
    (M : R → C → ZMod 2) (y : R → ZMod 2)
    (basis : C → MvPolynomial α (ZMod 2)) (c₀ : C)
    (hdual : ∀ c : C, ∑ r : R, M r c * y r = if c = c₀ then 1 else 0)
    (hone : basis c₀ = 1) :
    (∑ r : R, MvPolynomial.C (y r) *
      (∑ c : C, MvPolynomial.C (M r c) * basis c)) = 1 := by
  calc
    (∑ r : R, MvPolynomial.C (y r) *
      (∑ c : C, MvPolynomial.C (M r c) * basis c)) =
        ∑ c : C, ∑ r : R,
          MvPolynomial.C (y r) * (MvPolynomial.C (M r c) * basis c) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
    _ = ∑ c : C, MvPolynomial.C (∑ r : R, M r c * y r) * basis c := by
      apply Finset.sum_congr rfl
      intro c hc
      rw [map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r hr
      simp [mul_comm, mul_left_comm]
    _ = ∑ c : C, MvPolynomial.C (if c = c₀ then 1 else 0) * basis c := by
      simp_rw [hdual]
    _ = 1 := by simp [hone]
```

**[MEASURED RUST]** Without editing source, an in-memory wrapper imported the
current `rust/bw_solver_fano_n14.rs` body. The 2×3 regression returned
`direct=[1,0] direct_verified=true scalar_solve=false retry32=false` and
rejected a one-bit corruption. A second wrapper evaluated every generated
Fano degree-5 Macaulay row on all 128 Boolean assignments against an
independent shifted-NAE evaluator:
`fano_d5_rows=448 assignments=128 checks=57344 mismatches=0`.

**[OPEN — NEXT BRIDGE]** Relate each concrete squarefree matrix row to its
shifted generator *modulo Boolean axioms*, with its degree bound, then apply
`dual_coeffs_give_poly_identity` to build a GF(2) bounded Macaulay witness.
The finite Rust guard supports this seam but does not prove it for arbitrary
instances. Keep the direct sparse certificate path as ground truth until a
faithful Wiedemann reconstruction is proved and independently verified.

## Follow-up — 2026-12-25T20:41:29Z (3:41:29 PM EST)

**[MEASURED RUST]** The same independent exhaustive row-evaluation guard
also passed the AG(2,3) degree-5 matrix: `rows=1560`, `assignments=512`,
`checks=798720`, `mismatches=0`. Fano remained `448 × 128 = 57344`
checks with zero mismatches. This checks two concrete matrices, not a
universal row-provenance theorem.

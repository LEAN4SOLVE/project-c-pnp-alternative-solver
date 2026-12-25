import ProjectC

noncomputable section

/-! A kernel-checked 2-by-3 counterexample to the current scalar Krylov
embedding.  The rectangular matrix has a valid dual certificate, but
`A b = 0` for `A = M Mᵀ` and `b = M e₀`, so no number of scalar projections of
that Krylov sequence can recover the certificate. -/

abbrev R2 := ZMod 2

def wiedemannM : Matrix (Fin 2) (Fin 3) R2 := fun i j =>
  if i.val = 0 then (if j.val = 0 then 1 else 0) else 1

def wiedemannE0 : Fin 3 → R2 := fun j => if j.val = 0 then 1 else 0

def wiedemannY : Fin 2 → R2 := fun i => if i.val = 0 then 1 else 0

def wiedemannMv (M : Matrix (Fin 2) (Fin 3) R2) (x : Fin 3 → R2) : Fin 2 → R2 :=
  fun i => ∑ j : Fin 3, M i j * x j

def wiedemannA : Matrix (Fin 2) (Fin 2) R2 := fun i k =>
  ∑ j : Fin 3, wiedemannM i j * wiedemannM k j

def wiedemannOp (x : Fin 2 → R2) : Fin 2 → R2 :=
  fun i => ∑ k : Fin 2, wiedemannA i k * x k

theorem wiedemann_counterexample_dual_certificate :
    ∀ j : Fin 3,
      (∑ i : Fin 2, wiedemannM i j * wiedemannY i) = wiedemannE0 j := by
  intro j
  fin_cases j <;> decide

theorem wiedemann_counterexample_krylov_seed_values :
    wiedemannMv wiedemannM wiedemannE0 0 = 1 ∧
    wiedemannMv wiedemannM wiedemannE0 1 = 1 := by
  decide

theorem wiedemann_counterexample_Ab_zero :
    ∀ i : Fin 2,
      wiedemannOp (wiedemannMv wiedemannM wiedemannE0) i = 0 := by
  intro i
  fin_cases i <;> decide

theorem wiedemann_counterexample_scalar_span_misses_certificate :
    ∀ c : R2,
      (fun i : Fin 2 => c * wiedemannMv wiedemannM wiedemannE0 i) ≠ wiedemannY := by
  intro c
  fin_cases c <;> decide

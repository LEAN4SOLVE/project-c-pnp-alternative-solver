import ProjectC

/-! # §86 [GPT Astra] Reconstruction of the prescribed-start checker obstruction

The interrupted proof source is unavailable. This section formalizes the two-block
construction in tools/replay_balanced_checker.py. Each block has its own six
coordinates. Step sizes and global normalization scalars may change at every epoch.
-/

noncomputable section

def recoveryCheckerBlock : Formula3 6 8 := ![
  (![0, 2, 4], ![false, false, false]),
  (![0, 2, 5], ![true, true, false]),
  (![0, 3, 4], ![true, false, true]),
  (![0, 3, 5], ![false, true, true]),
  (![1, 2, 4], ![false, true, true]),
  (![1, 2, 5], ![true, false, true]),
  (![1, 3, 4], ![true, true, false]),
  (![1, 3, 5], ![false, false, false])
]

theorem recoveryChecker_geometry :
    recoveryCheckerBlock.Distinct ∧ recoveryCheckerBlock.satBy (fun _ => true) ∧
    (∀ m n : Fin 8, Finset.univ.image (recoveryCheckerBlock m).1 =
      Finset.univ.image (recoveryCheckerBlock n).1 → m = n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m; revert m; decide +kernel
  · decide +kernel
  · decide +kernel

theorem recoveryChecker_balanced : recoveryCheckerBlock.toSystem.Balanced := by
  intro i
  fin_cases i <;> norm_num [Formula3.toSystem, recoveryCheckerBlock, Fin.sum_univ_succ]

structure RecoveryCheckerState where
  spin : Fin 2 → Fin 6 → ℝ
  memory : Fin 2 → Fin 8 → ℝ

def recoveryCheckerNext (h : ℝ) (remember weight : ℝ → ℝ → ℝ)
    (z : RecoveryCheckerState) : RecoveryCheckerState :=
  let S := recoveryCheckerBlock.toSystem
  let C := fun b m => S.clauseEnergy (z.spin b) m
  let a := fun b m => remember (C b m) (z.memory b m)
  { spin := fun b => S.flowStep h (fun m => weight (C b m) (a b m)) (z.spin b),
    memory := a }

theorem recoveryChecker_block_step (h : ℝ) (remember weight : ℝ → ℝ → ℝ)
    (z : RecoveryCheckerState) (b : Fin 2) (α : ℝ)
    (hx : z.spin b = fun _ => 0) (ha : z.memory b = fun _ => α) :
    (recoveryCheckerNext h remember weight z).spin b = (fun _ => 0) ∧
    (recoveryCheckerNext h remember weight z).memory b = fun _ => remember (1/8) α := by
  let S := recoveryCheckerBlock.toSystem
  have hC (m : Fin 8) : S.clauseEnergy (z.spin b) m = 1/8 := by
    rw [hx]
    norm_num [ClauseSystem.clauseEnergy, Fin.prod_univ_three, literalDefect]
  have hw : (fun m => weight (S.clauseEnergy (z.spin b) m)
      (remember (S.clauseEnergy (z.spin b) m) (z.memory b m))) =
      fun _ => weight (1/8) (remember (1/8) α) := by
    funext m
    rw [hC, ha]
  constructor
  · change S.flowStep h _ (z.spin b) = _
    rw [hw, hx]
    funext i
    change clampBox (0 + h * S.force _ (fun _ => 0) i) = 0
    rw [force_at_origin_of_balanced S recoveryChecker_balanced]
    norm_num [clampBox]
  · funext m
    change remember (S.clauseEnergy (z.spin b) m) (z.memory b m) = _
    rw [hC, ha]

def recoveryCheckerRun (h : ℕ → ℝ) (remember weight : ℕ → ℝ → ℝ → ℝ)
    (z : RecoveryCheckerState) : ℕ → RecoveryCheckerState
  | 0 => z
  | t+1 => recoveryCheckerNext (h t) (remember t) (weight t)
      (recoveryCheckerRun h remember weight z t)

def recoveryCheckerEnergy (z : RecoveryCheckerState) : ℝ :=
  ∑ b : Fin 2, recoveryCheckerBlock.toSystem.totalEnergy (z.spin b)

/-- Arbitrary shared rules preserve a zero-spin, equal-memory block for all epochs. -/
theorem recoveryChecker_invariant (h : ℕ → ℝ) (remember weight : ℕ → ℝ → ℝ → ℝ)
    (z : RecoveryCheckerState) (b : Fin 2) (hx : z.spin b = fun _ => 0)
    (ha : ∃ α, z.memory b = fun _ => α) (t : ℕ) :
    (recoveryCheckerRun h remember weight z t).spin b = (fun _ => 0) ∧
    ∃ α, (recoveryCheckerRun h remember weight z t).memory b = fun _ => α := by
  induction t with
  | zero => exact ⟨hx, ha⟩
  | succ t ih =>
    obtain ⟨h0, α, hm⟩ := ih
    obtain ⟨h1, h2⟩ := recoveryChecker_block_step (h t) (remember t) (weight t) _ b α h0 hm
    exact ⟨h1, _, h2⟩

def recoveryCheckerStart (active : Fin 2) (coord : Fin 6) (kick : ℝ) : RecoveryCheckerState :=
  { spin := fun b i => if b = active ∧ i = coord then kick else 0,
    memory := fun _ _ => 1 }

/-- Includes the origin and all 24 signed basis starts, at every epoch. -/
theorem recoveryChecker_basis_never_hits (h : ℕ → ℝ) (remember weight : ℕ → ℝ → ℝ → ℝ)
    (active : Fin 2) (coord : Fin 6) (kick : ℝ) (hk : InBox kick) (t : ℕ) :
    1 ≤ recoveryCheckerEnergy (recoveryCheckerRun h remember weight
      (recoveryCheckerStart active coord kick) t) := by
  let z := recoveryCheckerStart active coord kick
  let other : Fin 2 := if active = 0 then 1 else 0
  have hn : other ≠ active := by fin_cases active <;> decide
  have hzero : z.spin other = fun _ => 0 := by
    funext i
    simp [z, recoveryCheckerStart, hn]
  let run := recoveryCheckerRun h remember weight z
  have hz : (run t).spin other = fun _ => 0 :=
    (recoveryChecker_invariant h remember weight z other hzero ⟨1, rfl⟩ t).1
  have hbox (b : Fin 2) (i : Fin 6) : InBox ((run t).spin b i) := by
    cases t with
    | zero =>
      change InBox (if b = active ∧ i = coord then kick else 0)
      split
      · exact hk
      · norm_num [InBox]
    | succ t => exact ClauseSystem.flowStep_inBox _ _ _ _ _
  let S := recoveryCheckerBlock.toSystem
  have hE : S.totalEnergy ((run t).spin other) = 1 := by
    rw [hz, totalEnergy_origin]
    norm_num
  change 1 ≤ ∑ b : Fin 2, S.totalEnergy ((run t).spin b)
  rw [← hE]
  apply Finset.single_le_sum (f := fun b => S.totalEnergy ((run t).spin b))
  · intro b _
    exact Finset.sum_nonneg fun m _ =>
      S.clauseEnergy_nonneg_of_inBox recoveryCheckerBlock.toSystem_wellFormed (hbox b) m
  · exact Finset.mem_univ _

/-- Any proposed strictly positive lower bound on the average signed drop
fails at a finite epoch. The net drop equals the telescoping sum of signed drops. -/
theorem recoveryChecker_no_signed_average (h : ℕ → ℝ) (remember weight : ℕ → ℝ → ℝ → ℝ)
    (active : Fin 2) (coord : Fin 6) (kick : ℝ) (hk : InBox kick) (d : ℝ) (hd : 0 < d) :
    let z := recoveryCheckerStart active coord kick
    ∃ T : ℕ, recoveryCheckerEnergy z -
      recoveryCheckerEnergy (recoveryCheckerRun h remember weight z T) < (T:ℝ) * d := by
  dsimp only
  let z := recoveryCheckerStart active coord kick
  obtain ⟨T, hT⟩ := exists_nat_gt ((recoveryCheckerEnergy z - 1) / d)
  refine ⟨T, ?_⟩
  have ht := (div_lt_iff₀ hd).mp hT
  have he := recoveryChecker_basis_never_hits h remember weight active coord kick hk T
  change 1 ≤ recoveryCheckerEnergy (recoveryCheckerRun h remember weight z T) at he
  change recoveryCheckerEnergy z - recoveryCheckerEnergy (recoveryCheckerRun h remember weight z T) < _
  linarith

inductive RecoveryCheckerMode where
  | energy
  | gibbs
  | cappedMemory

def recoveryCheckerMemoryRule (mode : RecoveryCheckerMode) (h γ δ cap : ℝ)
    (c a : ℝ) : ℝ :=
  match mode with
  | .cappedMemory => min cap ((1 - h * γ * δ) * a + h * γ * (c + δ))
  | _ => a

def recoveryCheckerWeightRule (mode : RecoveryCheckerMode) (base peak partition : ℝ)
    (c updatedMemory : ℝ) : ℝ :=
  match mode with
  | .energy => 1
  | .gibbs => base ^ (c - peak) / partition
  | .cappedMemory => updatedMemory * (16 / partition)

/-- Taking the peak and partition of the real trajectory specializes these
sequences to the replay. The obstruction holds for every choice of the shared
scalars, including adaptive choices evaluated along that trajectory. -/
theorem recoveryChecker_all_three_modes (mode : RecoveryCheckerMode)
    (h γ δ cap base peak partition : ℕ → ℝ) (active : Fin 2) (coord : Fin 6)
    (kick : ℝ) (hk : InBox kick) (t : ℕ) :
    1 ≤ recoveryCheckerEnergy (recoveryCheckerRun h
      (fun k => recoveryCheckerMemoryRule mode (h k) (γ k) (δ k) (cap k))
      (fun k => recoveryCheckerWeightRule mode (base k) (peak k) (partition k))
      (recoveryCheckerStart active coord kick) t) :=
  recoveryChecker_basis_never_hits h _ _ active coord kick hk t

end

#audit_axioms

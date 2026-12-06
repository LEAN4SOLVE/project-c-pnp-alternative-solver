
/-! ### §230  INFORMATION-PROCESSING CONSTRUCTS: THE DICHOTOMY IS MODEL-INDEPENDENT.
    Jon's redirection, formalised.  The point is not to show that a Turing machine AS IT STANDS runs
    inside a polynomial bound.  It is to ask the question about the IDEAL constructible
    information-processing device, and to show that the answer cannot depend on which device we pick,
    so long as classical bitwise computing can run it within a polynomial factor.  Then either every
    such construct decides the hard projections cheaply - which carries down to Turing machines, so
    P = NP - or none can, which carries down the other way, so no construct whatsoever succeeds and
    the impossibility is absolute rather than an artefact of the tape.
    THE OBJECT.  An `IPC` is a deterministic transition system with a cost charged at each
    configuration, an input encoding and an output decoding.  A run is charged its total VOLUME, the
    sum of the costs of the configurations it passes through, which is the right measure because a
    device may perform few conceptual operations while building an enormous information structure,
    and volume sees that while a step count does not.  `PolyClass C` is the set of languages `C`
    decides within a polynomial volume bound.
    THE ALGEBRA.  `SimulatesWithin D C q` says that whatever `C` decides within volume `f`, `D`
    decides within `q` composed with `f`.  This is the interface, not a claim: establishing it for a
    concrete pair is the mathematical work, and Codex's stream-engine-versus-Turing-machine
    equivalence is exactly one such establishment.  §230 proves what follows from the interface:
    simulation is reflexive and transitive, polynomial overheads compose, and therefore polynomial
    power is a SIMULATION INVARIANT.
    THE FOUR CONSEQUENCES, which are the whole point.
    (1) `no_strictly_better_than_classical`: a construct that classical bitwise computing can run
        within a polynomial factor is never strictly stronger than classical bitwise computing.  So
        there is no classically runnable device above the class, and "find a better construct" can
        only ever change how hard the question is to see, never its answer.
    (2) `dichotomy_model_independent`: if two constructs simulate each other polynomially, every
        language is in the polynomial class of one exactly when it is in the other's.
    (3) `lower_bound_descends`: an impossibility proved in the RICHER construct descends to the
        classical one.  This is the direction worth attacking, because a lower bound is easier to see
        in a device with clean primitives than on a tape, and it transfers for free.
    (4) `ideal_construct_collapses`: if one construct dominates a whole family and is itself
        classically runnable, the polynomial power of the ENTIRE family sits inside the classical
        one.  So "build the ideal information-processing construct and make the hard projections
        cheap in it" and "P = NP" are the same task, and an impossibility for the ideal construct is
        an impossibility for every member of the family, Turing machines included.
    `trivialIPC` is carried only to witness that the framework is inhabited and the definitions are
    not vacuous.  Continues namespace FableF1. -/

/-- §230.1  An information-processing construct: deterministic steps, a cost at each configuration,
    an input encoding, an output decoding. -/
structure IPC where
  Cfg  : Type
  step : Cfg → Option Cfg
  cost : Cfg → ℕ
  enc  : List Bool → Cfg
  dec  : Cfg → Option Bool

/-- §230.2  Run for at most `b` steps; return the answer if one is reached and the VOLUME charged. -/
def IPC.runFor (C : IPC) : ℕ → C.Cfg → Option Bool × ℕ
  | 0,     c => (C.dec c, C.cost c)
  | (b+1), c =>
      match C.dec c with
      | some v => (some v, C.cost c)
      | none   =>
        match C.step c with
        | none    => (none, C.cost c)
        | some c' => let r := C.runFor b c'; (r.1, C.cost c + r.2)

def IPC.answer (C : IPC) (b : ℕ) (x : List Bool) : Option Bool := (C.runFor b (C.enc x)).1
def IPC.volume (C : IPC) (b : ℕ) (x : List Bool) : ℕ := (C.runFor b (C.enc x)).2

/-- §230.3  Polynomially bounded, written with `(n+1)^d` so that composition is clean. -/
def PolyBound (f : ℕ → ℕ) : Prop := ∃ c d : ℕ, ∀ n, f n ≤ c * (n + 1) ^ d

theorem polyBound_const (k : ℕ) : PolyBound (fun _ => k) := ⟨k, 0, by intro n; simp⟩

theorem polyBound_id : PolyBound (fun n => n) := ⟨1, 1, by intro n; simp⟩

theorem polyBound_of_le {f g : ℕ → ℕ} (h : ∀ n, f n ≤ g n) (hg : PolyBound g) : PolyBound f := by
  obtain ⟨c, d, hc⟩ := hg
  exact ⟨c, d, fun n => le_trans (h n) (hc n)⟩

/-- §230.3a  Polynomial overheads COMPOSE.  This is what makes polynomial power an invariant. -/
theorem polyBound_comp {f g : ℕ → ℕ} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (g ∘ f) := by
  obtain ⟨c1, d1, h1⟩ := hf
  obtain ⟨c2, d2, h2⟩ := hg
  refine ⟨c2 * (c1 + 1) ^ d2, d1 * d2, fun n => ?_⟩
  have hstep : g (f n) ≤ c2 * (f n + 1) ^ d2 := h2 (f n)
  have hpow : (f n + 1) ^ d2 ≤ ((c1 + 1) * (n + 1) ^ d1) ^ d2 := by
    apply Nat.pow_le_pow_left
    have hone : 1 ≤ (n + 1) ^ d1 := Nat.one_le_pow _ _ (Nat.succ_pos n)
    calc f n + 1 ≤ c1 * (n + 1) ^ d1 + 1 := by exact Nat.add_le_add_right (h1 n) 1
      _ ≤ c1 * (n + 1) ^ d1 + (n + 1) ^ d1 := by exact Nat.add_le_add_left hone _
      _ = (c1 + 1) * (n + 1) ^ d1 := by ring
  calc g (f n) ≤ c2 * (f n + 1) ^ d2 := hstep
    _ ≤ c2 * ((c1 + 1) * (n + 1) ^ d1) ^ d2 := Nat.mul_le_mul_left _ hpow
    _ = c2 * (c1 + 1) ^ d2 * (n + 1) ^ (d1 * d2) := by
        rw [Nat.mul_pow, ← pow_mul]; ring

/-- §230.4  `C` decides `L` inside the volume bound `f`. -/
def DecidesWithin (C : IPC) (L : List Bool → Bool) (f : ℕ → ℕ) : Prop :=
  ∀ x : List Bool, C.answer (f x.length) x = some (L x) ∧ C.volume (f x.length) x ≤ f x.length

/-- §230.5  The languages `C` decides in polynomial volume. -/
def PolyClass (C : IPC) : Set (List Bool → Bool) :=
  { L | ∃ f, PolyBound f ∧ DecidesWithin C L f }

/-- §230.6  `D` poly-simulates `C` with overhead `q`.  THE INTERFACE, not a claim: establishing it
    for a concrete pair is the work. -/
def SimulatesWithin (D C : IPC) (q : ℕ → ℕ) : Prop :=
  ∀ (L : List Bool → Bool) (f : ℕ → ℕ), DecidesWithin C L f → DecidesWithin D L (q ∘ f)

theorem sim_refl (C : IPC) : SimulatesWithin C C (fun n => n) := by
  intro L f h; exact h

theorem sim_trans {E D C : IPC} {q r : ℕ → ℕ}
    (h1 : SimulatesWithin E D q) (h2 : SimulatesWithin D C r) :
    SimulatesWithin E C (q ∘ r) := by
  intro L f hf
  have := h1 L (r ∘ f) (h2 L f hf)
  simpa [Function.comp_assoc] using this

/-- §230.7  POLYNOMIAL POWER IS A SIMULATION INVARIANT. -/
theorem polyClass_mono {D C : IPC} {q : ℕ → ℕ} (hq : PolyBound q)
    (h : SimulatesWithin D C q) : PolyClass C ⊆ PolyClass D := by
  rintro L ⟨f, hf, hd⟩
  exact ⟨q ∘ f, polyBound_comp hf hq, h L f hd⟩

theorem polyClass_eq_of_mutual {C D : IPC} {q r : ℕ → ℕ}
    (hq : PolyBound q) (hr : PolyBound r)
    (h1 : SimulatesWithin D C q) (h2 : SimulatesWithin C D r) : PolyClass C = PolyClass D :=
  Set.Subset.antisymm (polyClass_mono hq h1) (polyClass_mono hr h2)

/-- §230.8  (1) NO CLASSICALLY RUNNABLE CONSTRUCT IS STRICTLY STRONGER than classical bitwise
    computing.  Picking a better device cannot change the answer, only how hard it is to see. -/
theorem no_strictly_better_than_classical {Bit C : IPC} {q : ℕ → ℕ} (hq : PolyBound q)
    (hrun : SimulatesWithin Bit C q) : PolyClass C ⊆ PolyClass Bit :=
  polyClass_mono hq hrun

/-- §230.9  (2) THE DICHOTOMY IS MODEL-INDEPENDENT. -/
theorem dichotomy_model_independent {Bit C : IPC} {q r : ℕ → ℕ}
    (hq : PolyBound q) (hr : PolyBound r)
    (hrun : SimulatesWithin Bit C q) (hemb : SimulatesWithin C Bit r)
    (L : List Bool → Bool) : L ∈ PolyClass C ↔ L ∈ PolyClass Bit :=
  ⟨fun h => polyClass_mono hq hrun h, fun h => polyClass_mono hr hemb h⟩

/-- §230.10  (3) AN IMPOSSIBILITY PROVED IN THE RICHER CONSTRUCT DESCENDS TO THE CLASSICAL ONE.
    This is the direction worth attacking: a lower bound is easier to see in a device with clean
    primitives than on a tape, and it transfers for free. -/
theorem lower_bound_descends {Bit C : IPC} {r : ℕ → ℕ} (hr : PolyBound r)
    (hemb : SimulatesWithin C Bit r) (L : List Bool → Bool) (h : L ∉ PolyClass C) :
    L ∉ PolyClass Bit := fun hc => h (polyClass_mono hr hemb hc)

/-- §230.11  And an upper bound descends the other way, when the construct is classically runnable. -/
theorem upper_bound_descends {Bit C : IPC} {q : ℕ → ℕ} (hq : PolyBound q)
    (hrun : SimulatesWithin Bit C q) (L : List Bool → Bool) (h : L ∈ PolyClass C) :
    L ∈ PolyClass Bit := polyClass_mono hq hrun h

/-- §230.12  `C` dominates a family when it poly-simulates every member. -/
def Dominates (C : IPC) (F : Set IPC) : Prop :=
  ∀ D ∈ F, ∃ q, PolyBound q ∧ SimulatesWithin C D q

/-- §230.13  (4) THE IDEAL-CONSTRUCT COLLAPSE.  If one construct dominates a whole family and is
    itself classically runnable, the polynomial power of the ENTIRE family lies inside the classical
    one.  So building the ideal information-processing construct and making the hard projections
    cheap in it IS the task, and an impossibility for the ideal construct is an impossibility for
    every member of the family, Turing machines included. -/
theorem ideal_construct_collapses {Bit C : IPC} {F : Set IPC} {q : ℕ → ℕ} (hq : PolyBound q)
    (hdom : Dominates C F) (hrun : SimulatesWithin Bit C q) :
    ∀ D ∈ F, PolyClass D ⊆ PolyClass Bit := by
  intro D hD L hL
  obtain ⟨r, hr, hsim⟩ := hdom D hD
  exact polyClass_mono hq hrun (polyClass_mono hr hsim hL)

/-- §230.14  THE TRANSFER OF THE WHOLE PROGRAMME.  If some classically runnable construct decides
    every member of a family of languages in polynomial volume, classical bitwise computing does
    too.  Instantiated at the bounded existential projections of polynomial verifiers, this says
    exactly that the ideal-construct route and `P = NP` are one task. -/
theorem family_transfer {Bit C : IPC} {q : ℕ → ℕ} (hq : PolyBound q)
    (hrun : SimulatesWithin Bit C q) (S : Set (List Bool → Bool)) (h : S ⊆ PolyClass C) :
    S ⊆ PolyClass Bit := fun _ hL => polyClass_mono hq hrun (h hL)

/-- §230.15  The framework is inhabited: a construct that answers at once, with volume one. -/
def trivialIPC : IPC :=
  { Cfg := Unit, step := fun _ => none, cost := fun _ => 1,
    enc := fun _ => (), dec := fun _ => some false }

theorem trivialIPC_decides : DecidesWithin trivialIPC (fun _ => false) (fun _ => 1) := by
  intro x
  constructor <;> simp [IPC.answer, IPC.volume, IPC.runFor, trivialIPC]

theorem polyClass_nonempty : (fun _ => false) ∈ PolyClass trivialIPC :=
  ⟨fun _ => 1, polyBound_const 1, trivialIPC_decides⟩

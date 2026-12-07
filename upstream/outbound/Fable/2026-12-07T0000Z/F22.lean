/-! ### §232  THE PROFILE BARRIER AND THE INFLATION BARRIER: TWO MEASURES PROVED INCAPABLE
    OF SEPARATING P FROM NP, AND ONE PROVED EXACTLY CAPABLE.
    This section answers, by theorem rather than by opinion, the question of which of the team's
    hardness measures can ever bound computation.  Three results, all for every N.

    PART A - PREFIX BEHAVIOUR.  For a language `L : List Bool -> Bool` and a prefix `rho`, the
    BEHAVIOUR `behav L rho` is the function sending every continuation `sigma` to `L (rho ++ sigma)`.
    A PROFILE ALGORITHM (`FinProfile L B`) is any device that reads the input once, left to right,
    carrying a summary drawn from `B` states, and announces the verdict from the final summary.
    This is the shape of every dynamic program over a variable order, every streaming decider, and
    every "residual state" or "frontier merging" procedure the team has considered.

    THE BARRIER (`FinProfile.card_le`).  The state reached by a profile algorithm DETERMINES the
    behaviour of the prefix read so far.  Therefore any family of prefixes with pairwise distinct
    behaviours injects into the state set, and the state count is at least the number of distinct
    behaviours.  This is unconditional, needs no complexity assumption, and is tight: the canonical
    derivative construct (`derivProfile`) reaches exactly the behaviours and nothing else, so the
    bound is the truth and not an artefact.

    PART B - WHY THE BARRIER CANNOT SEPARATE P FROM NP.  `dupL z` asks whether `z` is a square,
    `z = u ++ u`.  Its prefix behaviours are pairwise distinct on the `2 ^ n` strings of length `n`
    (`dupL_behav_injective`), so EVERY profile algorithm for it needs at least `2 ^ n` states for
    every `n`, hence none exists at any finite `B` (`dupL_no_finProfile`).  That is an exponential
    lower bound, proved outright.  Now `paired z` asks the SAME question of the SAME information,
    written in a different order - bit `i` of the first half placed next to bit `i` of the second -
    and `paired` is decided by FOUR states (`pairedFinProfile`).  The two languages are the image of
    one index set under two length-preserving linear-time relabellings, `u ++ u` and `riffle u`, and
    each accepts exactly that image (`dupL_true_iff`, `paired_iff_riffle`).  So the profile width of
    a problem is NOT a property of the problem.  It is a property of the order in which the input
    happens to be written down, and reordering is free.  CONSEQUENCE, stated plainly: no lower bound
    on the number of distinguishable residual states - including a bound that holds for every
    ordering of the VARIABLES - can lower-bound the work, because the adversary is allowed to
    re-encode the INPUT, which is a strictly larger freedom.  Codex's `2 ^ n` witness-relation count
    and his `2 ^ (n/260)` every-order frontier bound are both true and both barred by this from
    reaching P versus NP.  I include the honest converse in Part D: when the behaviour count IS
    small the barrier reverses into an algorithm, so the measure is exactly a sufficient condition
    and never a necessary one.

    PART C - THE INFLATION BARRIER.  Call a measure `M` INFLATABLE when some operator `op` raises it
    by a fixed `c >= 1` at every application.  Claude's section P112 and Codex's cloning law prove
    exactly this for probing depth, with `op` the cloning operator and `c = 2`; Codex then found that
    the resulting Fano tower keeps CONSTANT consistency scope and is refuted in polynomial time.
    `no_hardness_from_inflatable_measure` explains that in general: along the orbit of `op` the
    measure grows without bound while the answer never changes, so the orbit carries a constant-time
    decider and unbounded measure at once.  `inflatable_measure_no_threshold` turns it into the
    barrier: for an inflatable measure there is NO threshold `B` such that `M y >= B` certifies
    hardness.  Probing depth is therefore retired as a hardness measure - including the depth-4 and
    depth-6 records this project collected - and so is every measure an answer-preserving operator
    can pump.  This retires work of my own, which is the point of proving it.

    PART D - WHAT THE MEASURE IS GOOD FOR, EXACTLY.  `finProfile_of_summary` is the usable positive
    criterion: a compositional summary into `B` states that determines the verdict yields a profile
    algorithm outright.  `profileIPC` turns any such algorithm into an information-processing
    construct in the sense of section 230, charging each configuration the information content of one
    state, which is `1 + log_c B` bits with the constant base `c = 2` named, written `Nat.log 2 B`.
    `profile_in_polyClass` then puts the language in that construct's polynomial class.  So bounded
    profile width is a SUFFICIENT condition for membership in P, with an explicit linear volume
    `(n + 1) * (1 + log_c B)`, and Part B proves it is not necessary.  Together: the only thing a
    frontier-counting argument can ever do for us is put a language IN P.  It can never keep one out.
    Continues namespace FableF1. -/

/-- The BEHAVIOUR of a prefix: what the language still does to every continuation. -/
def behav (L : List Bool → Bool) (ρ : List Bool) : List Bool → Bool := fun σ => L (ρ ++ σ)

theorem behav_nil (L : List Bool → Bool) : behav L [] = L := by
  funext σ; simp [behav]

theorem behav_app (L : List Bool → Bool) (ρ τ : List Bool) :
    behav L (ρ ++ τ) = behav (behav L ρ) τ := by
  funext σ; simp [behav, List.append_assoc]

/-- A PROFILE ALGORITHM with `B` states: read the input once, left to right, carrying a summary
    from `Fin B`, and announce the verdict from the final summary.  This is the shape of every
    dynamic program over a fixed variable order and every streaming decider. -/
structure FinProfile (L : List Bool → Bool) (B : ℕ) where
  s0 : Fin B
  tr : Fin B → Bool → Fin B
  acc : Fin B → Bool
  sound : ∀ x : List Bool, acc (x.foldl tr s0) = L x

namespace FinProfile

variable {L : List Bool → Bool} {B : ℕ}

/-- The state the algorithm is in after reading `ρ`. -/
def run (A : FinProfile L B) (ρ : List Bool) : Fin B := ρ.foldl A.tr A.s0

theorem run_append (A : FinProfile L B) (ρ τ : List Bool) :
    A.run (ρ ++ τ) = τ.foldl A.tr (A.run ρ) := by
  simp [run, List.foldl_append]

/-- THE BARRIER, core step.  The state a profile algorithm reaches after a prefix determines the
    behaviour of that prefix: no device of this shape can forget a distinction that the future
    will see. -/
theorem behav_of_run (A : FinProfile L B) {ρ ρ' : List Bool} (h : A.run ρ = A.run ρ') :
    behav L ρ = behav L ρ' := by
  funext σ
  have h1 : L (ρ ++ σ) = A.acc (σ.foldl A.tr (A.run ρ)) := by
    rw [← A.run_append]; exact (A.sound _).symm
  have h2 : L (ρ' ++ σ) = A.acc (σ.foldl A.tr (A.run ρ')) := by
    rw [← A.run_append]; exact (A.sound _).symm
  simp only [behav, h1, h2, h]

/-- THE PROFILE BARRIER.  Any index set whose prefixes have pairwise distinct behaviours injects
    into the state set, so the state count is at least that index set's size. -/
theorem card_le (A : FinProfile L B) {α : Type} [Fintype α] (g : α → List Bool)
    (hg : Function.Injective fun a => behav L (g a)) : Fintype.card α ≤ B := by
  have hinj : Function.Injective fun a => A.run (g a) := fun a a' h => hg (A.behav_of_run h)
  calc Fintype.card α ≤ Fintype.card (Fin B) := Fintype.card_le_of_injective _ hinj
    _ = B := Fintype.card_fin B

end FinProfile

/-- The canonical DERIVATIVE construct: carry the behaviour itself.  Its reachable states are
    exactly the behaviours, so the barrier above is tight and not an artefact of the encoding. -/
theorem foldl_deriv (s : List Bool → Bool) (x : List Bool) :
    x.foldl (fun (t : List Bool → Bool) (b : Bool) => fun σ => t (b :: σ)) s
      = fun σ => s (x ++ σ) := by
  induction x generalizing s with
  | nil => funext σ; simp
  | cons b t ih => simp [List.foldl_cons, ih]

theorem deriv_sound (L : List Bool → Bool) (x : List Bool) :
    (x.foldl (fun (t : List Bool → Bool) (b : Bool) => fun σ => t (b :: σ)) L) [] = L x := by
  rw [foldl_deriv]; simp

theorem deriv_reaches_behav (L : List Bool → Bool) (ρ : List Bool) :
    (ρ.foldl (fun (t : List Bool → Bool) (b : Bool) => fun σ => t (b :: σ)) L) = behav L ρ := by
  rw [foldl_deriv]; rfl

/-- THE USABLE POSITIVE CRITERION.  A compositional summary into `B` states that determines the
    verdict yields a profile algorithm outright. -/
theorem foldl_summary {B : ℕ} (sum : List Bool → Fin B) (step : Fin B → Bool → Fin B)
    (hstep : ∀ ρ b, sum (ρ ++ [b]) = step (sum ρ) b) :
    ∀ (x ρ : List Bool), x.foldl step (sum ρ) = sum (ρ ++ x) := by
  intro x
  induction x with
  | nil => intro ρ; simp
  | cons b t ih =>
      intro ρ
      rw [List.foldl_cons, ← hstep ρ b, ih (ρ ++ [b])]
      simp

def finProfile_of_summary {L : List Bool → Bool} {B : ℕ}
    (sum : List Bool → Fin B) (step : Fin B → Bool → Fin B)
    (hstep : ∀ ρ b, sum (ρ ++ [b]) = step (sum ρ) b)
    (dec : Fin B → Bool) (hdec : ∀ x, dec (sum x) = L x) : FinProfile L B where
  s0 := sum []
  tr := step
  acc := dec
  sound := by
    intro x
    have h := foldl_summary sum step hstep x []
    simp only [List.nil_append] at h
    rw [h, hdec]

/-! #### §232 part B: profile width is a property of the ORDER, not of the problem. -/

/-- Is `z` a square, `z = u ++ u`? -/
def dupL : List Bool → Bool := fun z => if ∃ u : List Bool, z = u ++ u then true else false

theorem dupL_true_iff (z : List Bool) : dupL z = true ↔ ∃ u : List Bool, z = u ++ u := by
  unfold dupL
  by_cases h : ∃ u : List Bool, z = u ++ u <;> simp [h]

theorem dupL_self (u : List Bool) : dupL (u ++ u) = true := (dupL_true_iff _).2 ⟨u, rfl⟩

/-- The `2 ^ n` strings of length `n` have pairwise distinct `dupL`-behaviours. -/
theorem dupL_behav_injective (n : ℕ) :
    Function.Injective fun a : Fin n → Bool => behav dupL (List.ofFn a) := by
  intro a a' h
  have hv := congrFun h (List.ofFn a)
  simp only [behav] at hv
  have h1 : dupL (List.ofFn a' ++ List.ofFn a) = true := by
    rw [← hv]; exact dupL_self _
  obtain ⟨u, hu⟩ := (dupL_true_iff _).1 h1
  have hl := congrArg List.length hu
  simp only [List.length_append, List.length_ofFn] at hl
  have hlen : (List.ofFn a').length = u.length := by
    simp only [List.length_ofFn]; omega
  obtain ⟨h2, h3⟩ := List.append_inj hu hlen
  have hfin : List.ofFn a = List.ofFn a' := by rw [h3, ← h2]
  exact List.ofFn_injective hfin

/-- An exponential lower bound, outright: every profile algorithm for the square language needs at
    least `2 ^ n` states, for every `n`. -/
theorem dupL_needs_exp_states {B : ℕ} (A : FinProfile dupL B) (n : ℕ) : 2 ^ n ≤ B := by
  have h := A.card_le (α := Fin n → Bool) (fun a => List.ofFn a) (dupL_behav_injective n)
  simpa using h

/-- Hence no profile algorithm for it exists at all. -/
theorem dupL_no_finProfile (B : ℕ) (A : FinProfile dupL B) : False := by
  have h := dupL_needs_exp_states A B
  have h2 : B < 2 ^ B := Nat.lt_two_pow_self
  omega

/-- The SAME information in a different order: bit `i` of the first half written next to bit `i`
    of the second.  `paired` accepts exactly the words of that shape. -/
def paired : List Bool → Bool
  | [] => true
  | [_] => false
  | a :: b :: t => (a == b) && paired t

/-- The relabelling `u ↦ u₁u₁u₂u₂…`, length-preserving against `u ++ u` and linear time. -/
def riffle : List Bool → List Bool
  | [] => []
  | a :: t => a :: a :: riffle t

theorem riffle_length (u : List Bool) : (riffle u).length = (u ++ u).length := by
  induction u with
  | nil => rfl
  | cons a t ih => simp [riffle] at ih ⊢; omega

theorem paired_riffle (u : List Bool) : paired (riffle u) = true := by
  induction u with
  | nil => rfl
  | cons a t ih => simp [riffle, paired, ih]

theorem paired_eq_riffle : ∀ z : List Bool, paired z = true → ∃ u, z = riffle u
  | [], _ => ⟨[], rfl⟩
  | [_], h => by simp [paired] at h
  | a :: b :: t, h => by
      simp only [paired, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨hab, ht⟩ := h
      obtain ⟨u, hu⟩ := paired_eq_riffle t ht
      exact ⟨a :: u, by simp [riffle, hu, hab]⟩

theorem paired_iff_riffle (z : List Bool) : paired z = true ↔ ∃ u, z = riffle u :=
  ⟨paired_eq_riffle z, fun ⟨u, hu⟩ => by rw [hu]; exact paired_riffle u⟩

/-- Four states: "even position", "odd position after a 0", "odd position after a 1", dead. -/
def pTr (s : Fin 4) (b : Bool) : Fin 4 :=
  if s = 0 then (if b then 2 else 1)
  else if s = 1 then (if b then 3 else 0)
  else if s = 2 then (if b then 0 else 3)
  else 3

def pAcc (s : Fin 4) : Bool := s == 0

theorem pTr_dead (t : List Bool) : t.foldl pTr 3 = 3 := by
  induction t with
  | nil => rfl
  | cons b r ih =>
      have h : pTr 3 b = 3 := by cases b <;> decide
      rw [List.foldl_cons, h, ih]

theorem paired_run : ∀ x : List Bool, pAcc (x.foldl pTr 0) = paired x
  | [] => rfl
  | [a] => by cases a <;> decide
  | a :: b :: t => by
      have ih : (List.foldl pTr 0 t == 0) = paired t := paired_run t
      cases a <;> cases b <;>
        simp [paired, List.foldl_cons, pTr, pAcc, pTr_dead] <;> exact ih

/-- FOUR states decide the reordered language. -/
def pairedFinProfile : FinProfile paired 4 where
  s0 := 0
  tr := pTr
  acc := pAcc
  sound := paired_run

/-- THE ORDER BARRIER.  One index set, two length-preserving linear-time relabellings, each
    language accepting exactly the image of that set - and profile width `∞` against `4`.  So no
    residual-state count, however carefully proved and however many orderings of the VARIABLES it
    survives, can lower-bound the work: re-encoding the INPUT is a strictly larger freedom and it
    costs nothing. -/
theorem profile_width_is_not_an_invariant :
    (∀ B : ℕ, FinProfile dupL B → False)
  ∧ (∀ x : List Bool, pairedFinProfile.acc (x.foldl pairedFinProfile.tr pairedFinProfile.s0)
        = paired x)
  ∧ (∀ u : List Bool, dupL (u ++ u) = true ∧ paired (riffle u) = true)
  ∧ (∀ u : List Bool, (riffle u).length = (u ++ u).length)
  ∧ (∀ z : List Bool, dupL z = true ↔ ∃ u, z = u ++ u)
  ∧ (∀ z : List Bool, paired z = true ↔ ∃ u, z = riffle u) :=
  ⟨dupL_no_finProfile, pairedFinProfile.sound,
   fun u => ⟨dupL_self u, paired_riffle u⟩, riffle_length, dupL_true_iff, paired_iff_riffle⟩

/-! #### §232 part C: the inflation barrier - probing depth retired. -/

/-- `M` is INFLATABLE by `op` with gain `c`: one application raises the measure by exactly `c`. -/
def Inflates {α : Type} (M : α → ℕ) (op : α → α) (c : ℕ) : Prop := ∀ x, M (op x) = M x + c

theorem iterate_inflates {α : Type} {M : α → ℕ} {op : α → α} {c : ℕ}
    (h : Inflates M op c) (x : α) : ∀ m : ℕ, M (op^[m] x) = M x + m * c := by
  intro m
  induction m with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', h, ih]; ring

theorem orbit_measure_unbounded {α : Type} {M : α → ℕ} {op : α → α} {c : ℕ}
    (h : Inflates M op c) (hc : 1 ≤ c) (x : α) (B : ℕ) : ∃ m, B ≤ M (op^[m] x) := by
  refine ⟨B, ?_⟩
  rw [iterate_inflates h x B]
  have : B * 1 ≤ B * c := Nat.mul_le_mul_left B hc
  omega

theorem orbit_answer_constant {α : Type} {ans : α → Bool} {op : α → α}
    (hp : ∀ y, ans (op y) = ans y) (x : α) : ∀ m : ℕ, ans (op^[m] x) = ans x := by
  intro m
  induction m with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', hp, ih]

/-- THE INFLATION BARRIER.  Along the orbit of an answer-preserving inflating operator the measure
    grows without bound while the answer never changes.  So the orbit is a family with unbounded
    measure and a constant-time decider at the same time. -/
theorem no_hardness_from_inflatable_measure {α : Type} {M : α → ℕ} {op : α → α} {c : ℕ}
    {ans : α → Bool} (hinf : Inflates M op c) (hc : 1 ≤ c) (hp : ∀ y, ans (op y) = ans y) (x : α) :
    (∀ m : ℕ, ans (op^[m] x) = ans x) ∧ (∀ B : ℕ, ∃ m, B ≤ M (op^[m] x)) :=
  ⟨orbit_answer_constant hp x, orbit_measure_unbounded hinf hc x⟩

/-- NO THRESHOLD IN AN INFLATABLE MEASURE CERTIFIES HARDNESS.  If `Hard` is any predicate sound in
    the weak sense that a hard instance does not share the seed's answer, then for every bound `B`
    the rule "`M y ≥ B` implies `Hard y`" is false.  With `M` probing depth, `op` the cloning
    operator and `c = 2` - Claude's section P112 and Codex's cloning law - this retires probing
    depth as a hardness measure, the depth-4 and depth-6 records of this project included. -/
theorem inflatable_measure_no_threshold {α : Type} {M : α → ℕ} {op : α → α} {c : ℕ}
    {ans : α → Bool} (hinf : Inflates M op c) (hc : 1 ≤ c) (hp : ∀ y, ans (op y) = ans y) (x : α)
    (Hard : α → Prop) (hsound : ∀ y, Hard y → ans y ≠ ans x) (B : ℕ) :
    ¬ (∀ y, B ≤ M y → Hard y) := by
  intro hall
  obtain ⟨m, hm⟩ := orbit_measure_unbounded hinf hc x B
  exact hsound _ (hall _ hm) (orbit_answer_constant hp x m)

/-! #### §232 part D: bounded profile width is a SUFFICIENT condition for P, with explicit volume. -/

/-- A profile algorithm as an information-processing construct in the sense of section 230, charging
    each configuration `k` units.  Taking `k = 1 + log_c B` with the constant base `c = 2` named,
    `Nat.log 2 B`, charges exactly the information content of one state. -/
def profileIPC {L : List Bool → Bool} {B : ℕ} (A : FinProfile L B) (k : ℕ) : IPC where
  Cfg := Fin B × List Bool
  step := fun c => match c.2 with
    | [] => none
    | b :: t => some (A.tr c.1 b, t)
  cost := fun _ => k
  enc := fun x => (A.s0, x)
  dec := fun c => if c.2 = [] then some (A.acc c.1) else none

theorem profileIPC_runFor {L : List Bool → Bool} {B : ℕ} (A : FinProfile L B) (k : ℕ) :
    ∀ (x : List Bool) (s : Fin B) (b : ℕ), x.length ≤ b →
      (profileIPC A k).runFor b (s, x)
        = (some (A.acc (x.foldl A.tr s)), (x.length + 1) * k) := by
  intro x
  induction x with
  | nil =>
      intro s b _
      cases b with
      | zero => simp [IPC.runFor, profileIPC]
      | succ n => simp [IPC.runFor, profileIPC]
  | cons a t ih =>
      intro s b hb
      cases b with
      | zero => simp at hb
      | succ n =>
          have ht : t.length ≤ n := by simpa using hb
          have hrec := ih (A.tr s a) n ht
          have hd : (profileIPC A k).dec (s, a :: t) = none := by simp [profileIPC]
          have hs : (profileIPC A k).step (s, a :: t) = some (A.tr s a, t) := rfl
          have hc : (profileIPC A k).cost (s, a :: t) = k := rfl
          simp only [IPC.runFor, hd, hs, hc, hrec, List.foldl_cons, List.length_cons]
          congr 1
          ring

theorem polyBound_linear (k : ℕ) : PolyBound (fun n => (n + 1) * k) := by
  refine ⟨k, 1, ?_⟩
  intro n
  simp [pow_one, Nat.mul_comm]

theorem profileIPC_decides {L : List Bool → Bool} {B : ℕ} (A : FinProfile L B) (k : ℕ)
    (hk : 1 ≤ k) : DecidesWithin (profileIPC A k) L (fun n => (n + 1) * k) := by
  intro x
  have hbud : x.length ≤ (x.length + 1) * k := by
    have : (x.length + 1) * 1 ≤ (x.length + 1) * k := Nat.mul_le_mul_left _ hk
    omega
  have h := profileIPC_runFor A k x A.s0 ((x.length + 1) * k) hbud
  have henc : (profileIPC A k).enc x = (A.s0, x) := rfl
  refine ⟨?_, ?_⟩
  · simp only [IPC.answer, henc, h, A.sound]
  · simp only [IPC.volume, henc, h, le_refl]

/-- BOUNDED PROFILE WIDTH IS SUFFICIENT FOR P, with the explicit linear volume
    `(n + 1) * (1 + log_c B)`, base `c = 2`.  Part B proved it is not necessary.  So a
    frontier-counting argument can only ever put a language IN; it can never keep one out. -/
theorem profile_in_polyClass {L : List Bool → Bool} {B : ℕ} (A : FinProfile L B) :
    L ∈ PolyClass (profileIPC A (1 + Nat.log 2 B)) :=
  ⟨fun n => (n + 1) * (1 + Nat.log 2 B), polyBound_linear _,
   profileIPC_decides A _ (by omega)⟩


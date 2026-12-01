import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Recover all low-order product marginals with at most d minority flips when
the sum of minority probabilities is at most one. No independence assumption
is imposed on the constructed sparse distribution. -/
namespace SparseRounding
abbrev Outcome := List (ℝ × Bool)
abbrev Pattern := List (ℝ × Option Bool)

def remainder : List ℝ → Nat → ℝ
  | [], _ => 1
  | _ :: _, 0 => 1
  | p :: ps, d+1 => remainder ps (d+1) - p * remainder ps d

theorem remainder_zero (ps : List ℝ) : remainder ps 0 = 1 := by cases ps <;> rfl

private theorem nonneg_sum (l : List ℝ) (h : ∀ p ∈ l, 0 ≤ p) : 0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    exact add_nonneg (h a (by simp)) (ih (fun p hp => h p (by simp [hp])))

theorem remainder_bounds (ps : List ℝ) (hn : ∀ p ∈ ps, 0 ≤ p) (hs : ps.sum ≤ 1) :
    ∀ d, 1 - ps.sum ≤ remainder ps d ∧ remainder ps d ≤ 1 := by
  induction ps with
  | nil => intro d; simp [remainder]
  | cons p ps ih =>
    have hp : 0 ≤ p := hn p (by simp)
    have ht : ∀ q ∈ ps, 0 ≤ q := fun q h => hn q (by simp [h])
    have ht0 := nonneg_sum ps ht
    simp only [List.sum_cons] at hs ⊢
    have all := ih ht (by linarith)
    intro d
    cases d with
    | zero => simp [remainder]; linarith
    | succ d =>
      have h := all d; have h' := all (d+1)
      have h0 : 0 ≤ remainder ps d := by linarith
      have h1 := mul_le_mul_of_nonneg_left h.2 hp
      have h2 := mul_nonneg hp h0
      simp only [remainder]
      constructor <;> linarith

def ones : Outcome → Nat
  | [] => 0
  | (_,true)::w => ones w + 1
  | (_,false)::w => ones w

def selected : Outcome → ℝ
  | [] => 1
  | (p,true)::w => p * selected w
  | (_,false)::w => selected w

def omitted : Outcome → List ℝ
  | [] => []
  | (_,true)::w => omitted w
  | (p,false)::w => p :: omitted w

def weight (d : Nat) (w : Outcome) : ℝ :=
  if ones w ≤ d then selected w * remainder (omitted w) (d - ones w) else 0

theorem supported (d : Nat) (w : Outcome) (h : d < ones w) : weight d w = 0 := by
  simp [weight, Nat.not_le_of_gt h]

theorem weight_nonneg (d : Nat) (w : Outcome)
    (hn : ∀ pair ∈ w, 0 ≤ pair.1) (hs : (w.map Prod.fst).sum ≤ 1) :
    0 ≤ weight d w := by
  have subset : ∀ (u : Outcome), (∀ pair ∈ u, 0 ≤ pair.1) →
      0 ≤ selected u ∧ (∀ q ∈ omitted u, 0 ≤ q) ∧
      (omitted u).sum ≤ (u.map Prod.fst).sum := by
    intro u
    induction u with
    | nil => simp [selected, omitted]
    | cons pair tail ih =>
      rcases pair with ⟨p,b⟩
      intro h
      have hp : 0 ≤ p := h (p,b) (by simp)
      obtain ⟨se, om, total⟩ := ih (fun v hv => h v (by simp [hv]))
      cases b with
      | false =>
        simp only [selected,omitted,List.map_cons,List.sum_cons]
        exact ⟨se, fun q hq => (List.mem_cons.mp hq).elim (fun e => e ▸ hp) (om q), by linarith⟩
      | true =>
        simp only [selected,omitted,List.map_cons,List.sum_cons]
        exact ⟨mul_nonneg hp se, om, by linarith⟩
  obtain ⟨se,om,total⟩ := subset w hn
  have h := remainder_bounds (omitted w) om (total.trans hs) (d-ones w)
  unfold weight
  split
  · exact mul_nonneg se (by linarith)
  · exact le_rfl

theorem on (p : ℝ) (d : Nat) (w : Outcome) :
    weight (d+1) ((p,true)::w) = p * weight d w := by
  by_cases h : ones w ≤ d
  · simp [weight,ones,selected,omitted,h,mul_assoc]
  · simp [weight,ones,h]

theorem off (p : ℝ) (d : Nat) (w : Outcome) :
    weight (d+1) ((p,false)::w) = weight (d+1) w - p * weight d w := by
  by_cases h : ones w ≤ d
  · have h' : ones w ≤ d+1 := by omega
    have e : d+1-ones w = (d-ones w)+1 := by omega
    simp [weight,ones,selected,omitted,h,h',e,remainder]
    ring
  · by_cases h' : ones w ≤ d+1
    · have e : d+1-ones w = 0 := by omega
      simp [weight,ones,selected,omitted,h,h',e,remainder_zero]
    · simp [weight,ones,h,h']

theorem marginal (p : ℝ) (d : Nat) (w : Outcome) :
    weight d ((p,false)::w) + weight d ((p,true)::w) = weight d w := by
  cases d with
  | zero =>
    by_cases h : ones w=0 <;> simp [weight,ones,selected,omitted,h,remainder_zero]
  | succ d => rw [on,off]; ring

def choices : Pattern → List Outcome
  | [] => [[]]
  | (p, some b) :: t => (choices t).map (fun w => (p,b)::w)
  | (p, none) :: t => (choices t).map (fun w => (p,false)::w) ++
                       (choices t).map (fun w => (p,true)::w)

def arity : Pattern → Nat
  | [] => 0
  | (_,some _)::t => arity t + 1
  | (_,none)::t => arity t

def productProb : Pattern → ℝ
  | [] => 1
  | (p,some true)::t => p * productProb t
  | (p,some false)::t => (1-p) * productProb t
  | (_,none)::t => productProb t

private theorem add_sum (l : List Outcome) (f g : Outcome → ℝ) :
    (l.map (fun w => f w + g w)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons w l ih => simp only [List.map_cons,List.sum_cons,ih]; ring

private theorem scaled (l : List Outcome) (p : ℝ) (f : Outcome → ℝ) :
    (l.map (fun w => p * f w)).sum = p * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons w l ih => simp only [List.map_cons,List.sum_cons,ih]; ring

/-- Every pattern on at most d positions has exactly its product probability.
    In particular the empty specification has mass one. -/
theorem pattern_exact (t : Pattern) :
    ∀ d, arity t ≤ d → ((choices t).map (weight d)).sum = productProb t := by
  induction t with
  | nil => intro d _; simp [choices,weight,ones,selected,omitted,remainder,productProb]
  | cons pair t ih =>
    rcases pair with ⟨p,q⟩
    intro d hd
    cases q with
    | none =>
      simp only [choices,List.map_append,List.sum_append,List.map_map,Function.comp_def,productProb]
      rw [← add_sum]
      simpa only [marginal] using (show
        ((choices t).map (fun w => weight d ((p,false)::w) + weight d ((p,true)::w))).sum = productProb t by
          simpa only [marginal] using ih d hd)
    | some b =>
      cases d with
      | zero => simp [arity] at hd
      | succ d =>
        have ht : arity t ≤ d := by simpa [arity] using hd
        have small := ih d ht
        have large := ih (d+1) (by omega)
        cases b with
        | true =>
          simp only [choices,List.map_map,Function.comp_def,on,scaled,small,productProb]
        | false =>
          simp only [choices,List.map_map,Function.comp_def,off,productProb]
          have eq (w : Outcome) : weight (d+1) w - p * weight d w =
              weight (d+1) w + (-p) * weight d w := by ring
          simp_rw [eq]
          rw [add_sum,scaled,small,large]
          ring

def unrestricted (t : Pattern) : Pattern := t.map (fun i => (i.1, none))

def hits : Pattern → Outcome → Bool
  | [], [] => true
  | (_,none)::t, (_,_)::w => hits t w
  | (_,some b)::t, (_,c)::w => (b == c) && hits t w
  | _,_ => false

private theorem filter_prefix {A B : Type} (l : List A) (f : A → B) (test : B → Bool) :
    (l.map f).filter test = (l.filter (fun a => test (f a))).map f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : test (f a) <;> simp [h, ih]

theorem pattern_filter (t : Pattern) :
    (choices (unrestricted t)).filter (hits t) = choices t := by
  induction t with
  | nil => rfl
  | cons pair t ih =>
    rcases pair with ⟨p,q⟩
    cases q with
    | none =>
      simp only [unrestricted, List.map_cons, choices, List.filter_append, filter_prefix, hits]
      change ((choices (unrestricted t)).filter (hits t)).map _ ++
        ((choices (unrestricted t)).filter (hits t)).map _ = _
      rw [ih]
    | some b =>
      cases b <;>
        simp only [unrestricted] at ih <;>
        simp [unrestricted, choices, List.filter_append, filter_prefix, hits, ih]

private theorem indicator_sum (l : List Outcome) (test : Outcome → Bool) (f : Outcome → ℝ) :
    (l.map (fun w => if test w then f w else 0)).sum = ((l.filter test).map f).sum := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    cases h : test w <;> simp [h,ih]

theorem common_marginal (univ : Pattern) (t : Pattern) (d : Nat)
    (hs : unrestricted t = univ) (ha : arity t ≤ d) :
    ((choices univ).map (fun w => if hits t w then weight d w else 0)).sum = productProb t := by
  rw [indicator_sum, ← hs, pattern_filter, pattern_exact _ _ ha]

/-- The number of forbidden patterns hit by the outcome, expressed in ℝ. -/
def cost (clauses : List Pattern) (w : Outcome) : ℝ :=
  ((clauses.filter (fun t => hits t w)).length : ℝ)

theorem energy_exact (univ : Pattern) (d : Nat) (clauses : List Pattern)
    (scopes : ∀ t ∈ clauses, unrestricted t = univ ∧ arity t ≤ d) :
    ((choices univ).map (fun w => weight d w * cost clauses w)).sum =
    (clauses.map productProb).sum := by
  induction clauses with
  | nil => simp [cost]
  | cons t ts ih =>
    have e (w : Outcome) : weight d w * cost (t::ts) w =
        (if hits t w then weight d w else 0) + weight d w * cost ts w := by
      cases h : hits t w
      · simp [cost,h]
      · simp [cost,h]; ring
    simp_rw [e]
    rw [add_sum,common_marginal univ t d (scopes t (by simp)).1 (scopes t (by simp)).2,
      ih (fun t h => scopes t (by simp [h]))]
    rfl

private theorem sum_mono (l : List Outcome) (f g : Outcome → ℝ) (h : ∀ w ∈ l, f w ≤ g w) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons w l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (h w (by simp)) (ih fun u hu => h u (by simp [hu]))

theorem no_violation {univ : Pattern} (d : Nat) (clauses : List Pattern)
    (scopes : ∀ t ∈ clauses, unrestricted t = univ ∧ arity t ≤ d)
    (norm : ((choices univ).map (weight d)).sum = 1)
    (nonneg : ∀ w ∈ choices univ, 0 ≤ weight d w)
    (low : (clauses.map productProb).sum < 1) :
    ∃ w ∈ choices univ, ones w ≤ d ∧ ∀ t ∈ clauses, hits t w = false := by
  by_contra! fail
  have bound (w : Outcome) (hw : w ∈ choices univ) : weight d w ≤ weight d w * cost clauses w := by
    by_cases h : ones w ≤ d
    · obtain ⟨t,ht,hm⟩ := fail w hw h
      have member : t ∈ clauses.filter (fun t => hits t w) := List.mem_filter.mpr ⟨ht,by simpa using hm⟩
      have pos := List.length_pos_of_mem member
      have one : 1 ≤ cost clauses w := by
        unfold cost
        exact_mod_cast pos
      nlinarith [mul_nonneg (nonneg w hw) (sub_nonneg.mpr one)]
    · simp [supported d w (by omega : d < ones w)]
  have clash := sum_mono (choices univ) (weight d) (fun w => weight d w * cost clauses w) bound
  rw [norm,energy_exact univ d clauses scopes] at clash
  linarith


def blank (ps : List ℝ) : Pattern := ps.map (fun p => (p,none))

theorem blank_data (ps : List ℝ) :
    arity (blank ps) = 0 ∧ productProb (blank ps) = 1 ∧ (blank ps).map Prod.fst = ps := by
  induction ps with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons p ps ih =>
    obtain ⟨a,b,c⟩ := ih
    change arity (blank ps) = 0 ∧ productProb (blank ps) = 1 ∧ p::(blank ps).map Prod.fst = p::ps
    exact ⟨a,b,congrArg (List.cons p) c⟩

theorem outcomes_data (t : Pattern) (w : Outcome) (hw : w ∈ choices t) :
    w.map Prod.fst = t.map Prod.fst := by
  induction t generalizing w with
  | nil =>
    simp [choices] at hw
    simp [hw]
  | cons pair t ih =>
    rcases pair with ⟨p,b⟩
    cases b with
    | some b =>
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
      exact congrArg (List.cons p) (ih v hv)
    | none =>
      change w ∈ (choices t).map (fun v => (p,false)::v) ++
        (choices t).map (fun v => (p,true)::v) at hw
      rcases List.mem_append.mp hw with h|h <;>
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h <;>
        exact congrArg (List.cons p) (ih v hv)

/-- An energy below one for forbidden patterns of width at most d admits a
    solution within d flips of the reference corner if the minority budget is ≤1.
    Each pattern uses one entry per variable and a required bit on its scope. -/
theorem sparse_decode (ps : List ℝ) (d : Nat) (clauses : List Pattern)
    (hp : ∀ p ∈ ps, 0 ≤ p) (budget : ps.sum ≤ 1)
    (scopes : ∀ t ∈ clauses, unrestricted t = blank ps ∧ arity t ≤ d)
    (low : (clauses.map productProb).sum < 1) :
    ∃ w ∈ choices (blank ps), ones w ≤ d ∧ ∀ t ∈ clauses, hits t w = false := by
  obtain ⟨arity0,prob1,dataEq⟩ := blank_data ps
  apply no_violation d clauses scopes _ _ low
  · rw [pattern_exact (blank ps) d (by omega),prob1]
  · intro w hw
    have hwdata := (outcomes_data (blank ps) w hw).trans dataEq
    apply weight_nonneg d w
    · intro pair h
      apply hp pair.1
      rw [← hwdata]
      exact List.mem_map.mpr ⟨pair,h,rfl⟩
    · rwa [hwdata]

/-- For minority probability q, the spin variance bounds twice q. -/
theorem minority_variance (q : ℝ) (hq : 0 ≤ q) (h : q ≤ 1/2) :
    2*q ≤ 1-(1-2*q)^2 := by nlinarith [mul_nonneg hq (sub_nonneg.mpr h)]

/-- The first false bit among three specified bits costs one. All three must
    flip to repair; the seven strict clauses are checked in the Rust crosswalk. -/
theorem distance_three_price (a b c : ℝ) :
    (1-a)+a*(1-b)+a*b*(1-c) = 1-a*b*c := by ring

/-- With M≥4, variance at most 4/M² gives per-site minority mass at most
    1/(3M). This polynomial version avoids division. -/
theorem inverse_m_clause_budget (m p : ℝ) (hm : 4 ≤ m) (hp : 0 ≤ p)
    (hp' : p ≤ 1/2) (hv : m^2 * p * (1-p) ≤ 1) : 3*m*p ≤ 1 := by
  have mpos : 0 ≤ m := by linarith
  have m16 : 16 ≤ m^2 := by nlinarith [sq_nonneg (m-4)]
  have hpairs : 0 ≤ p*(1-p) := mul_nonneg hp (by linarith)
  have e := mul_nonneg (sub_nonneg.mpr m16) hpairs
  have f := mul_nonneg hp (show 0 ≤ 1/2-p by linarith)
  have eighth : p ≤ 1/8 := by nlinarith [e,f]
  have g := mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ 1-p by linarith)
  have h : 3 ≤ m*(1-p) := by nlinarith [g]
  have j := mul_nonneg (mul_nonneg mpos hp) (sub_nonneg.mpr h)
  nlinarith [j]

def failed (lit : Bool) : Nat := if lit then 0 else 1

theorem seven_clause_cost (a b c u v t : Bool) :
    failed (a || u || v) + failed (a || !u || v) +
    failed (a || u || !v) + failed (a || !u || !v) +
    failed (!a || b || t) + failed (!a || b || !t) +
    failed (!a || !b || c) = (if a && b && c then 0 else 1) := by
  decide +revert

/-- Cartesian products of low-order laws retain every joint cylinder with at
    most d tested sites in each group. -/
def blockChoices : List Pattern → List (List Outcome)
  | [] => [[]]
  | t::ts => (choices t).flatMap (fun x => (blockChoices ts).map (List.cons x))

def blockWeight (d : Nat) (xs : List Outcome) : ℝ := (xs.map (weight d)).prod

private theorem row_sum (rows : List Outcome) (rest : List (List Outcome)) (d : Nat) :
    ((rows.flatMap (fun x => rest.map (List.cons x))).map (blockWeight d)).sum =
    (rows.map (weight d)).sum * (rest.map (blockWeight d)).sum := by
  induction rows with
  | nil => simp
  | cons w ws ih =>
    have dist (rs : List (List Outcome)) :
        ((rs.map (List.cons w)).map (blockWeight d)).sum =
        weight d w * (rs.map (blockWeight d)).sum := by
      induction rs with
      | nil => simp
      | cons a rs ih' =>
        simp only [List.map_cons,List.sum_cons]
        change weight d w * blockWeight d a + _ = _
        rw [ih', mul_add]
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    rw [dist,ih,add_mul]

theorem block_pattern_exact (ts : List Pattern) (d : Nat) (ha : ∀ t ∈ ts, arity t ≤ d) :
    ((blockChoices ts).map (blockWeight d)).sum = (ts.map productProb).prod := by
  induction ts with
  | nil => simp [blockChoices, blockWeight]
  | cons t ts ih =>
    rw [blockChoices, row_sum, pattern_exact t d (ha t (by simp)),
      ih (fun t h => ha t (by simp [h]))]
    rfl

theorem block_radius (d : Nat) (ws : List Outcome) (h : blockWeight d ws ≠ 0) :
    (ws.map ones).sum ≤ d * ws.length := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    change weight d w * blockWeight d ws ≠ 0 at h
    have hn : weight d w ≠ 0 := fun z => h (by rw [z,zero_mul])
    have ht : blockWeight d ws ≠ 0 := fun z => h (by rw [z,mul_zero])
    have hs : ones w ≤ d := by
      by_contra! hj
      exact hn (supported d w hj)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    have := ih ht
    omega

/-- On a centre-violated ternary scope the zero-cost table has only seven
    possible atoms. If none of its one-flips extends with the outside bits
    unchanged, each singleton atom costs at least its mass in outside flips. -/
theorem no_one_flip_price (a b c ab ac bc abc outside : ℝ)
    (h : a+b+c+ab+ac+bc+abc = 1)
    (h1 : a ≤ outside) (h2 : b ≤ outside) (h3 : c ≤ outside)
    (hab : 0 ≤ ab) (hac : 0 ≤ ac) (hbc : 0 ≤ bc) (habc : 0 ≤ abc) :
    4/3 ≤ outside + a+b+c + 2*(ab+ac+bc) + 3*abc := by
  linarith

theorem star_price :
    (3 : ℚ)*(1/3) + 1/3 = 4/3 ∧ (3 : ℚ)*(1/3) = 1 := by norm_num

/-- Within a conflicting clause, every supported atom matching the shared
    pattern has at least one outside flip. Charge its mass to an outside bit. -/
theorem overlap_charge {A B : Type} [Fintype A] [Fintype B]
    (p : A → ℝ) (matched : A → Bool) (flip : A → B → Bool)
    (hp : ∀ a, 0 ≤ p a)
    (hit : ∀ a, matched a = true → p a ≠ 0 → ∃ j, flip a j = true) :
    (∑ a, if matched a then p a else 0) ≤ ∑ j, ∑ a, if flip a j then p a else 0 := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro a _
  have nn (j : B) : 0 ≤ (if flip a j then p a else 0) := by
    split <;> simp [hp]
  by_cases h : matched a = true
  · simp only [h, ite_true]
    by_cases z : p a = 0
    · rw [z]; simp
    · obtain ⟨j,hj⟩ := hit a h z
      simpa only [hj,ite_true] using
        (Finset.single_le_sum (f := fun b => if flip a b then p a else 0)
          (fun b _ => nn b) (Finset.mem_univ j))
  · simp only [h]
    exact Finset.sum_nonneg (fun j _ => nn j)

/-- A failed candidate supplies its obstructing clause-table distribution,
    the shared pattern, and a set of billed outside variables. The shared
    marginal dominates the candidate's atom; singleton consistency prices
    the outside flips by the common outside budget. -/
structure Conflict (A B : Type) [Fintype A] [Fintype B] (atom out : ℝ) where
  mass : A → ℝ
  shared : A → Bool
  flips : A → B → Bool
  nonneg : ∀ a, 0 ≤ mass a
  obstruction : ∀ a, shared a = true → mass a ≠ 0 → ∃ j, flips a j = true
  agree : atom ≤ ∑ a, if shared a then mass a else 0
  budget : (∑ j, ∑ a, if flips a j then mass a else 0) ≤ out

theorem conflict_price {A B : Type} [Fintype A] [Fintype B] {atom out : ℝ}
    (w : Conflict A B atom out) : atom ≤ out :=
  w.agree.trans ((overlap_charge w.mass w.shared w.flips w.nonneg w.obstruction).trans w.budget)

theorem one_flip_of_overlap {A B : Type} [Fintype A] [Fintype B]
    (atom : Fin 3 → ℝ) (works : Fin 3 → Bool) (ab ac bc abc out : ℝ)
    (norm : atom 0+atom 1+atom 2+ab+ac+bc+abc = 1)
    (hab : 0 ≤ ab) (hac : 0 ≤ ac) (hbc : 0 ≤ bc) (habc : 0 ≤ abc)
    (failed_cases : ∀ i, works i = false → Nonempty (Conflict A B (atom i) out))
    (price : out+atom 0+atom 1+atom 2+2*(ab+ac+bc)+3*abc < 4/3) :
    ∃ i, works i = true := by
  by_contra! h
  have bill (i : Fin 3) : atom i ≤ out := by
    obtain ⟨w⟩ := failed_cases i (by simpa using h i)
    exact conflict_price w
  exact (not_le_of_gt price)
    (no_one_flip_price _ _ _ _ _ _ _ _ norm (bill 0) (bill 1) (bill 2) hab hac hbc habc)

#print axioms SparseRounding.one_flip_of_overlap

#print axioms SparseRounding.no_one_flip_price

#print axioms SparseRounding.block_pattern_exact
#print axioms SparseRounding.block_radius

#print axioms SparseRounding.inverse_m_clause_budget
#print axioms SparseRounding.seven_clause_cost

#print axioms SparseRounding.sparse_decode
#print axioms SparseRounding.no_violation
#print axioms SparseRounding.weight_nonneg
#print axioms SparseRounding.supported
#print axioms SparseRounding.pattern_exact
end SparseRounding

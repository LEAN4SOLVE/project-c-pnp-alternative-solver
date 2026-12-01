import Mathlib

/-! Finite structural alternatives for the residual search questions in Part L. -/
namespace PartM

/-- All signed strict ternary clauses are complements of individual Boolean corners. -/
def PreservesSignedClauses {ι : Type*} (f : (ι → Bool) → Bool) : Prop :=
  ∀ (bad : Fin 3 → Bool) (a : Fin 3 → ι → Bool),
    (∀ i, ∃ k, a k i ≠ bad k) → ∃ k, f (a k) ≠ bad k

/-- Three output bits can always be read together from one input column. -/
def TraceThree {ι : Type*} (f : (ι → Bool) → Bool) : Prop :=
  ∀ x y z, ∃ i, x i = f x ∧ y i = f y ∧ z i = f z

theorem trace_iff_preserves {ι : Type*} (f : (ι → Bool) → Bool) :
    TraceThree f ↔ PreservesSignedClauses f := by
  constructor
  · intro h bad a hcols
    obtain ⟨i,h₀,h₁,h₂⟩ := h (a 0) (a 1) (a 2)
    obtain ⟨j,hj⟩ := hcols i
    exact ⟨j, by fin_cases j <;> grind⟩
  · intro h x y z
    let a : Fin 3 → ι → Bool := ![x,y,z]
    by_contra! hn
    have cols : ∀ i, ∃ k, a k i ≠ f (a k) := by
      intro i
      by_contra! hc
      exact hn i (by simpa [a] using hc 0) (by simpa [a] using hc 1)
        (by simpa [a] using hc 2)
    obtain ⟨_,hh⟩ := h (fun k => f (a k)) a cols
    exact hh rfl

private def indicator {ι : Type*} [DecidableEq ι] (s : Finset ι) (i : ι) :=
  decide (i ∈ s)

private theorem winning_singleton {ι : Type*} [DecidableEq ι] (f : (ι → Bool) → Bool)
    (h : TraceThree f) (s : Finset ι) (win : f (indicator s) = true) :
    ∃ i ∈ s, f (indicator {i}) = true := by
  induction s using Finset.strongInductionOn
  rename_i s ih
  obtain ⟨i,hi,_,_⟩ := h (indicator s) (indicator s) (indicator s)
  have his : i ∈ s := by simpa [indicator,win] using hi
  by_cases single : f (indicator {i}) = true
  · exact ⟨i,his,single⟩
  · have lose : f (indicator {i}) = false := by simpa using single
    obtain ⟨j,hs,hj,he⟩ := h (indicator s) (indicator {i}) (indicator (s.erase i))
    have hjs : j ∈ s := by simpa [indicator,win] using hs
    have hji : j ≠ i := by simpa [indicator,lose] using hj
    have remwin : f (indicator (s.erase i)) = true := by
      rw [← he]; simp [indicator,hjs,hji]
    obtain ⟨v,hv,good⟩ := ih _ (Finset.erase_ssubset his) remwin
    exact ⟨v,Finset.mem_of_mem_erase hv,good⟩

/-- Uniform pointwise operations preserving every signed 3-OR are exactly projections. -/
theorem projection_iff {ι : Type*} [Fintype ι] (f : (ι → Bool) → Bool) :
    PreservesSignedClauses f ↔ ∃ i, ∀ x, f x = x i := by
  classical
  constructor
  · intro hc
    have h := (trace_iff_preserves f).mpr hc
    obtain ⟨_,ht,_,_⟩ := h (indicator Finset.univ) (indicator Finset.univ) (indicator Finset.univ)
    have win : f (indicator Finset.univ) = true := by simpa [indicator] using ht.symm
    obtain ⟨i,_,hi⟩ := winning_singleton f h Finset.univ win
    refine ⟨i, fun x => ?_⟩
    obtain ⟨j,hj,hx,_⟩ := h (indicator {i}) x x
    have eq : j = i := by simpa [indicator,hi] using hj
    simpa [eq] using hx.symm
  · rintro ⟨i,h⟩
    exact (trace_iff_preserves f).mp (fun _ _ _ => ⟨i,(h _).symm,(h _).symm,(h _).symm⟩)

section Matching

variable {P H : Type*} [Fintype P] [DecidableEq H]

/-- Fractional edge masses sufficient to give an actual assignment of distinct holes.
The masses on unavailable edges are ignored. -/
theorem matching_of_marginals (allowed : P → Finset H) (p : P → H → ℚ)
    (nonneg : ∀ i j, 0 ≤ p i j)
    (rows : ∀ i, 1 ≤ ∑ j ∈ allowed i, p i j)
    (caps : ∀ j, ∑ i, (if j ∈ allowed i then p i j else 0) ≤ 1) :
    ∃ f : P → H, Function.Injective f ∧ ∀ i, f i ∈ allowed i := by
  classical
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' allowed).mp
  intro s
  let u := s.biUnion allowed
  let w := fun i j => if j ∈ allowed i then p i j else 0
  have hn (i) (j) : 0 ≤ w i j := by dsimp [w]; split_ifs <;> simp [nonneg]
  have hr (i) (hi : i ∈ s) : 1 ≤ ∑ j ∈ u, w i j := by
    calc
      1 ≤ ∑ j ∈ allowed i, w i j := by simpa [w] using rows i
      _ ≤ ∑ j ∈ u, w i j := Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj => Finset.mem_biUnion.mpr ⟨i,hi,hj⟩) (fun j _ _ => hn i j)
  have hh (j) : ∑ i ∈ s, w i j ≤ 1 := by
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      (fun i _ _ => hn i j)).trans (caps j)
  have hc : (s.card : ℚ) ≤ u.card := calc
    _ = ∑ _i ∈ s, (1 : ℚ) := by simp
    _ ≤ ∑ i ∈ s, ∑ j ∈ u, w i j := Finset.sum_le_sum hr
    _ = ∑ j ∈ u, ∑ i ∈ s, w i j := Finset.sum_comm
    _ ≤ ∑ _j ∈ u, (1 : ℚ) := Finset.sum_le_sum fun j _ => hh j
    _ = _ := by simp
  exact_mod_cast hc

/-- Multiplicity beyond the first occupied slot is paid by pair conflicts. -/
theorem pair_charge (k : ℕ) : k ≤ 1 + k.choose 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    cases k <;> simp_all; omega

theorem row_charge (k : ℕ) : 1 ≤ k + (if k = 0 then 1 else 0) := by
  split_ifs <;> omega

/-- The two local accounting identities give a gap for consistent incidence marginals.
The charges can be expected local violation counts, so no global joint law is assumed. -/
theorem incidence_gap (left right mass miss conflicts : ℚ)
    (rows : left ≤ mass + miss) (holes : mass ≤ right + conflicts) :
    left - right ≤ miss + conflicts := by linarith

/-- A maximum partial matching can cover every designated primary slot whenever
those slots alone admit a matching. Dummy resources can be restricted to secondary
slots without paying any additional Hall deficiency. -/
theorem priority_deficiency_iff (t : P → Finset H) (primary : P → Bool) (d : ℕ) :
    ((∀ s : Finset P, s.card ≤ (s.biUnion t).card + d) ∧
     (∀ s : Finset P, (∀ i ∈ s, primary i = true) → s.card ≤ (s.biUnion t).card)) ↔
      ∃ f : P → H ⊕ Fin d, Function.Injective f ∧ ∀ i, f i ∈
        (t i).disjSum (if primary i then ∅ else (Finset.univ : Finset (Fin d))) := by
  classical
  let u := fun i => (t i).disjSum (if primary i then ∅ else (Finset.univ : Finset (Fin d)))
  change _ ↔ ∃ f : P → H ⊕ Fin d, Function.Injective f ∧ ∀ i, f i ∈ u i
  rw [← Finset.all_card_le_biUnion_card_iff_existsInjective' u]
  have card (s : Finset P) :
      (s.biUnion u).card = (s.biUnion t).card +
        (if ∀ i ∈ s, primary i = true then 0 else d) := by
    have eq : s.biUnion u = (s.biUnion t).disjSum
        (if ∀ i ∈ s, primary i = true then ∅ else (Finset.univ : Finset (Fin d))) := by
      ext x
      by_cases h : ∀ i ∈ s, primary i = true
      · rcases x with x|x <;> simp [u]; grind
      · rcases x with x|x <;> simp [u]; grind
    rw [eq,Finset.card_disjSum]; split_ifs <;> simp
  simp_rw [card]
  constructor
  · rintro ⟨ha,hp⟩ s
    split_ifs with h
    · simpa using hp s h
    · exact ha s
  · intro h
    refine ⟨fun s => ?_,fun s hp => ?_⟩
    · specialize h s; split_ifs at h <;> omega
    · have hs := h s
      rw [ite_eq_left hp, Nat.add_zero] at hs
      exact hs

/-- At most d unfilled slots are equivalent to every Hall deficit being at most d.
Right injections into the shared d-element dummy set record exactly the unpaid slots. -/
theorem deficiency_iff (t : P → Finset H) (d : ℕ) :
    (∀ s : Finset P, s.card ≤ (s.biUnion t).card + d) ↔
      ∃ f : P → H ⊕ Fin d, Function.Injective f ∧
        ∀ i, f i ∈ (t i).disjSum (Finset.univ : Finset (Fin d)) := by
  classical
  let u := fun i => (t i).disjSum (Finset.univ : Finset (Fin d))
  change _ ↔ ∃ f : P → H ⊕ Fin d, Function.Injective f ∧ ∀ i, f i ∈ u i
  rw [← Finset.all_card_le_biUnion_card_iff_existsInjective' u]
  have hcard (s : Finset P) (hs : s.Nonempty) :
      (s.biUnion u).card = (s.biUnion t).card + d := by
    have he : s.biUnion u = (s.biUnion t).disjSum (Finset.univ : Finset (Fin d)) := by
      ext x
      rcases x with x | x
      · simp [u]
      · simp [u]; exact hs
    simp [he]
  constructor <;> intro h s <;> by_cases hs : s.Nonempty
  · simpa [hcard s hs] using h s
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]; simp
  · simpa [hcard s hs] using h s
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]; simp

/-- For a row of degree d, the clauses omit one slot in turn. Zero or one true slots
cost d or 1 violations respectively. -/
def omittingCost (d k : ℕ) : ℕ := if k = 0 then d else if k = 1 then 1 else 0

theorem orientation_row (d k : ℕ) (hd : 2 ≤ d) : 2 ≤ k + omittingCost d k := by
  unfold omittingCost; split_ifs <;> omega

/-- A clause omitting i fails precisely when all incoming slots are contained in {i}. -/
theorem omitting_violations {ι : Type*} [DecidableEq ι] (slots incoming : Finset ι)
    (sub : incoming ⊆ slots) :
    (slots.filter (fun i => incoming ⊆ {i})).card = omittingCost slots.card incoming.card := by
  classical
  by_cases h : incoming = ∅
  · simp [h,omittingCost]
  by_cases one : incoming.card = 1
  · obtain ⟨v,hv⟩ := Finset.card_eq_one.mp one
    subst incoming
    have vslot : v ∈ slots := sub (by simp)
    have eq : slots.filter (fun i => ({v} : Finset ι) ⊆ {i}) = {v} := by
      ext i; by_cases hi : i = v <;> simp_all [eq_comm]
    rw [eq]; simp [omittingCost]
  · have eq : slots.filter (fun i => incoming ⊆ {i}) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have hc := Finset.card_le_card (Finset.mem_filter.mp hi).2
      simp at hc
      have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h)
      omega
    rw [eq]; simp [omittingCost,one,h]

/-- Consistency of the two endpoint means prices each physical edge exactly once. -/
theorem endpoint_account {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (a b : E → V) (u w : E → ℚ) (comp : ∀ e, u e + w e = 1) :
    (∑ v, ∑ e, ((if a e = v then u e else 0) + (if b e = v then w e else 0))) =
      (Fintype.card E : ℚ) := by
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_add_distrib]
  simp [← Finset.sum_add_distrib,comp]

theorem padding_exact (x y : Bool) :
    (if (x || y) then 0 else 1 : ℕ) + (if (x || !y) then 0 else 1) =
    (if x then 0 else 1) := by cases x <;> cases y <;> decide

/-- Once every vertex has a primary incoming edge the exact clause cost equals
the unmet two-slot demand. -/
theorem cost_given_primary (d k : ℕ) (hk : 1 ≤ k) :
    omittingCost d k = 2 - k := by unfold omittingCost; split_ifs <;> omega

/-- Each row can have its own distribution. Consistency is needed only on the means
of the shared slots, whose sum over all endpoints is the available edge count. -/
theorem orientation_margin {V : Type*} [Fintype V]
    (d : V → ℕ) (hd : ∀ v, 2 ≤ d v) (w : V → Fin 5 → ℚ)
    (hn : ∀ v k, 0 ≤ w v k) (norm : ∀ v, ∑ k, w v k = 1)
    (edges : ℕ) (account : ∑ v, ∑ k : Fin 5, w v k * (k.val : ℚ) = edges) :
    2 * (Fintype.card V : ℚ) - edges ≤
      ∑ v, ∑ k : Fin 5, w v k * (omittingCost (d v) k.val : ℚ) := by
  have row (v : V) : (2 : ℚ) ≤ (∑ k : Fin 5, w v k * (k.val : ℚ)) +
      ∑ k : Fin 5, w v k * (omittingCost (d v) k.val : ℚ) := by
    calc
      _ = ∑ k, w v k * 2 := by rw [← Finset.sum_mul,norm]; norm_num
      _ ≤ ∑ k : Fin 5, w v k * ((k.val : ℚ) + (omittingCost (d v) k.val : ℚ)) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (by exact_mod_cast orientation_row _ _ (hd v)) (hn v k)
      _ = _ := by simp [mul_add,Finset.sum_add_distrib]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun v _ => row v)
  rw [Finset.sum_add_distrib,account] at h
  simp at h
  linarith

/-- In a graph, use two copies of each vertex as demand slots. A Hall deficit
of at most d for the double demand, and feasible single demand, yield a plan
for all primary slots and all but at most d secondary slots. -/
theorem two_slot_plan (t : P → Finset H) (d : ℕ)
    (first : ∀ s : Finset P, s.card ≤ (s.biUnion t).card)
    (twice : ∀ s : Finset P, 2*s.card ≤ (s.biUnion t).card + d) :
    ∃ f : (P × Bool) → H ⊕ Fin d, Function.Injective f ∧ ∀ i, f i ∈
      (t i.1).disjSum (if i.2 then ∅ else (Finset.univ : Finset (Fin d))) := by
  classical
  apply (priority_deficiency_iff (fun i : P × Bool => t i.1) Prod.snd d).mp
  have hu (s : Finset (P × Bool)) :
      (s.image Prod.fst).biUnion t = s.biUnion (fun i => t i.1) := by
    ext e; simp
  constructor
  · intro s
    have hsub : s ⊆ (s.image Prod.fst) ×ˢ (Finset.univ : Finset Bool) := by
      intro i hi; exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hi,Finset.mem_univ _⟩
    have hc := Finset.card_le_card hsub
    simp [Finset.card_product] at hc
    rw [← hu]
    exact (by omega : s.card ≤ 2*(s.image Prod.fst).card) |>.trans (twice _)
  · intro s hs
    have inj : Set.InjOn Prod.fst (s : Set (P × Bool)) := by
      intro a ha b hb he
      exact Prod.ext he ((hs a ha).trans (hs b hb).symm)
    rw [← hu,← Finset.card_image_of_injOn inj]
    exact first _

omit [Fintype P] in
/-- Any local tables on the selected vertices pay at least their Hall deficit.
A shared edge can contribute a total incoming probability of at most one to the set. -/
theorem subset_margin (t : P → Finset H) (s : Finset P) (incoming cost : P → ℚ)
    (demand : ∀ v ∈ s, 2 ≤ incoming v + cost v)
    (supply : ∑ v ∈ s, incoming v ≤ (s.biUnion t).card) :
    2*(s.card : ℚ) - (s.biUnion t).card ≤ ∑ v ∈ s, cost v := by
  have h := Finset.sum_le_sum demand
  rw [Finset.sum_add_distrib] at h
  simp at h
  linarith

end Matching

section Frontier

variable {α : Type*}

structure Account (α : Type*) where
  state : α
  budget : ℕ

def total (xs : List (Account α)) := (xs.map Account.budget).sum

def advance (children : Account α → List (Account α)) (xs : List (Account α)) :=
  (xs.flatMap children).filter (fun x => 0 < x.budget)

def layer (children : Account α → List (Account α)) (root : Account α) : ℕ → List (Account α)
  | 0 => [root]
  | n+1 => advance children (layer children root n)

private theorem total_filter (xs : List (Account α)) :
    total (xs.filter (fun x => 0 < x.budget)) = total xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : 0 < a.budget
    · simp [h,total] at *
      omega
    · have hz : a.budget = 0 := by omega
      simp [hz,total] at *
      exact ih

theorem budget_advance (children : Account α → List (Account α))
    (h : ∀ v, total (children v) ≤ v.budget) (xs : List (Account α)) :
    total (advance children xs) ≤ total xs := by
  rw [advance,total_filter]
  induction xs with
  | nil => simp [total]
  | cons v xs ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,total,List.map_cons,List.sum_cons] at *
    exact Nat.add_le_add (h v) ih

private theorem length_le_total (xs : List (Account α)) (h : ∀ x ∈ xs, 0 < x.budget) :
    xs.length ≤ total xs := by
  induction xs with
  | nil => simp [total]
  | cons v xs ih =>
    have hv := h v (by simp)
    have tail := ih (fun x hx => h x (by simp [hx]))
    simp [total] at *
    omega

theorem layer_budget (children : Account α → List (Account α)) (root : Account α)
    (h : ∀ v, total (children v) ≤ v.budget) (n : ℕ) :
    total (layer children root n) ≤ root.budget := by
  induction n with
  | zero => simp [layer,total]
  | succ n ih => exact (budget_advance children h _).trans ih

theorem layer_width (children : Account α → List (Account α)) (root : Account α)
    (hr : 0 < root.budget) (h : ∀ v, total (children v) ≤ v.budget) (n : ℕ) :
    (layer children root n).length ≤ root.budget := by
  apply le_trans (length_le_total _ ?_) (layer_budget children root h n)
  cases n with
  | zero =>
    intro x hx
    have he : x = root := by simpa [layer] using hx
    simpa [he] using hr
  | succ n =>
    intro x hx
    exact of_decide_eq_true (List.mem_filter.mp hx).2

theorem search_size (children : Account α → List (Account α)) (root : Account α)
    (hr : 0 < root.budget) (h : ∀ v, total (children v) ≤ v.budget) (d : ℕ) :
    (∑ n ∈ Finset.range (d+1), (layer children root n).length) ≤ (d+1)*root.budget := by
  calc
    _ ≤ ∑ _n ∈ Finset.range (d+1), root.budget := Finset.sum_le_sum fun n _ => layer_width _ _ hr h n
    _ = _ := by simp

/-- Every positive-budget edge of the chosen subtree really is visited. -/
theorem child_visited (children : Account α → List (Account α)) (root : Account α)
    {n : ℕ} {v w : Account α} (hv : v ∈ layer children root n)
    (hw : w ∈ children v) (hp : 0 < w.budget) : w ∈ layer children root (n+1) := by
  apply List.mem_filter.mpr
  exact ⟨List.mem_flatMap.mpr ⟨v,hv,hw⟩,decide_eq_true hp⟩

/-- Constructive witness retention along the budgeted frontier. The hard hypothesis
is local: each viable retained residual has at least one viable child with a ticket. -/
theorem retained_path (children : Account α → List (Account α)) (root : Account α)
    (viable : ℕ → Account α → Prop) (start : viable 0 root)
    (keep : ∀ n v, viable n v → ∃ w ∈ children v, 0 < w.budget ∧ viable (n+1) w)
    (n : ℕ) : ∃ v ∈ layer children root n, viable n v := by
  induction n with
  | zero => exact ⟨root,by simp [layer],start⟩
  | succ n ih =>
    obtain ⟨v,hv,ok⟩ := ih
    obtain ⟨w,hw,hp,good⟩ := keep n v ok
    exact ⟨w,child_visited _ _ hv hw hp,good⟩

end Frontier
#print axioms trace_iff_preserves
#print axioms projection_iff
#print axioms matching_of_marginals
#print axioms search_size
#print axioms child_visited
end PartM

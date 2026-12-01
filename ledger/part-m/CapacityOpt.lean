import PartM

namespace PartM.Capacity
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def received (owner : E → V) (v : V) := Finset.univ.filter fun e => owner e = v

def score (t : V → Finset E) (owner : E → V) :=
  ∑ v, omittingCost (t v).card (received owner v).card

/-- A cut deficit is a lower bound on all assignments, including assignments
with empty vertices. -/
theorem cut_le_score (t : V → Finset E) (deg : ∀ v, 2 ≤ (t v).card)
    (owner : E → V) (ok : ∀ e, e ∈ t (owner e)) (s : Finset V) :
    2*s.card ≤ (s.biUnion t).card + score t owner := by
  classical
  have supply : ∑ v ∈ s, (received owner v).card ≤ (s.biUnion t).card := by
    rw [show (∑ v ∈ s, (received owner v).card) =
        (Finset.univ.filter fun e => owner e ∈ s).card from
      Finset.sum_card_fiberwise_eq_card_filter _ _ _]
    exact Finset.card_le_card (fun e he =>
      Finset.mem_biUnion.mpr ⟨owner e,(Finset.mem_filter.mp he).2,ok e⟩)
  have h := Finset.sum_le_sum (s := s) (fun v _ =>
    orientation_row (t v).card (received owner v).card (deg v))
  rw [Finset.sum_add_distrib] at h
  have cost : (∑ v ∈ s, omittingCost (t v).card (received owner v).card) ≤ score t owner :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (by intros; omega)
  simp at h
  omega

/-- Exact Boolean optimum at every threshold. The single-slot Hall hypothesis follows
by counting incidences in a loopless graph of minimum degree two. Resources may also
occur at more endpoints whenever the hypotheses are independently satisfied. -/
theorem score_le_iff (t : V → Finset E) (deg : ∀ v, 2 ≤ (t v).card)
    (incident : ∀ e, ∃ v, e ∈ t v)
    (first : ∀ s : Finset V, s.card ≤ (s.biUnion t).card) (d : ℕ) :
    (∃ owner : E → V, (∀ e, e ∈ t (owner e)) ∧ score t owner ≤ d) ↔
    (∀ s : Finset V, 2*s.card ≤ (s.biUnion t).card + d) := by
  classical
  constructor
  · rintro ⟨owner,hok,hcost⟩ s
    exact (cut_le_score t deg owner hok s).trans (Nat.add_le_add_left hcost _)
  · intro hall
    obtain ⟨f,inj,allowed⟩ := two_slot_plan t d first hall
    let owner : E → V := fun e =>
      if h : ∃ i, f i = Sum.inl e then h.choose.1 else (incident e).choose
    have fits (i : V × Bool) (e : E) (h : f i = Sum.inl e) : owner e = i.1 := by
      have he : ∃ j, f j = Sum.inl e := ⟨i,h⟩
      have eq := inj (he.choose_spec.trans h.symm)
      simp only [owner,dite_eq_left he,eq]
    have ok (e) : e ∈ t (owner e) := by
      by_cases he : ∃ j, f j = Sum.inl e
      · have h := allowed he.choose
        rw [he.choose_spec] at h
        rw [fits _ _ he.choose_spec]; simpa only [Finset.inl_mem_disjSum] using h
      · simpa only [owner,dite_eq_right he] using (incident e).choose_spec
    have primary (v : V) : ∃ e, f (v,true) = Sum.inl e := by
      cases h : f (v,true) with
      | inl e => exact ⟨e,rfl⟩
      | inr u => have hh := allowed (v,true); simp [h] at hh
    let missing := Finset.univ.filter (fun v => (f (v,false)).isRight)
    have charge (v : V) :
        omittingCost (t v).card (received owner v).card ≤ if v ∈ missing then 1 else 0 := by
      obtain ⟨e,he⟩ := primary v
      have emem : e ∈ received owner v := Finset.mem_filter.mpr ⟨Finset.mem_univ _,fits _ _ he⟩
      have pos := Finset.card_pos.mpr ⟨_,emem⟩
      rw [cost_given_primary _ _ pos]
      cases hx : f (v,false) with
      | inr u => simp [missing,hx]; omega
      | inl g =>
        have gm : g ∈ received owner v := Finset.mem_filter.mpr ⟨Finset.mem_univ _,fits _ _ hx⟩
        have ne : e ≠ g := by
          rintro rfl
          have bad := inj (he.trans hx.symm)
          simp at bad
        have sub : ({e,g} : Finset E) ⊆ received owner v := by
          intro x hx
          simp only [Finset.mem_insert,Finset.mem_singleton] at hx
          rcases hx with rfl|rfl <;> assumption
        have hc := Finset.card_le_card sub
        simp [ne] at hc
        simp [missing,hx]; omega
    have indicator : (∑ v, (if v ∈ missing then 1 else 0 : ℕ)) = missing.card := by simp
    have charged : score t owner ≤ missing.card := by
      rw [← indicator]; exact Finset.sum_le_sum (fun v _ => charge v)
    have dummy (v : missing) : ∃ j : Fin d, f (v.val,false) = Sum.inr j := by
      have hv := (Finset.mem_filter.mp v.property).2
      cases h : f (v.val,false) with
      | inl e => simp [h] at hv
      | inr j => exact ⟨j,rfl⟩
    let pay : missing → Fin d := fun v => (dummy v).choose
    have unique : Function.Injective pay := by
      intro a b eq
      have ef : f (a.val,false) = f (b.val,false) :=
        (dummy a).choose_spec.trans ((congrArg Sum.inr eq).trans (dummy b).choose_spec.symm)
      exact Subtype.ext (congrArg Prod.fst (inj ef))
    have count := Fintype.card_le_of_injective pay unique
    exact ⟨owner,ok,charged.trans (by simpa using count)⟩

/-- At any integer threshold a low-energy locally consistent point yields a genuine
orientation at least as good after flooring. This can also be implemented using the
integral augmenting-path algorithm. -/
theorem round_local (t : V → Finset E) (deg : ∀ v, 2 ≤ (t v).card)
    (incident : ∀ e, ∃ v, e ∈ t v) (first : ∀ s : Finset V, s.card ≤ (s.biUnion t).card)
    (mean cost : V → ℚ) (nonneg : ∀ v, 0 ≤ cost v)
    (demand : ∀ v, 2 ≤ mean v + cost v)
    (supply : ∀ s : Finset V, ∑ v ∈ s, mean v ≤ (s.biUnion t).card)
    (d : ℕ) (low : ∑ v, cost v < (d : ℚ) + 1) :
    ∃ owner : E → V, (∀ e, e ∈ t (owner e)) ∧ score t owner ≤ d := by
  apply (score_le_iff t deg incident first d).mpr
  intro s
  have lower := subset_margin t s mean cost (fun v _ => demand v) (supply s)
  have total : ∑ v ∈ s, cost v ≤ ∑ v, cost v :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun v _ _ => nonneg v)
  have upper : ((2*s.card : ℕ) : ℚ) < (((s.biUnion t).card + d + 1 : ℕ) : ℚ) := by
    push_cast; linarith
  exact Nat.le_of_lt_succ (by exact_mod_cast upper)

omit [Fintype E] [DecidableEq V] in
/-- Elementary single-slot Hall condition when each resource appears at at most
two vertices and every vertex offers at least two distinct resources. -/
theorem single_hall (t : V → Finset E) (deg : ∀ v, 2 ≤ (t v).card)
    (cap : ∀ e, (Finset.univ.filter fun v => e ∈ t v).card ≤ 2)
    (s : Finset V) : s.card ≤ (s.biUnion t).card := by
  classical
  let u := s.biUnion t
  have eq (v) (hv : v ∈ s) : (u.filter fun e => e ∈ t v) = t v := by
    ext e; simp only [Finset.mem_filter]; exact ⟨And.right,fun he => ⟨Finset.mem_biUnion.mpr ⟨v,hv,he⟩,he⟩⟩
  have row (v) (hv : v ∈ s) : 2 ≤ ∑ e ∈ u, (if e ∈ t v then 1 else 0 : ℕ) := by
    rw [Finset.sum_boole, eq v hv]; exact deg v
  have col (e) : (∑ v ∈ s, (if e ∈ t v then 1 else 0 : ℕ)) ≤ 2 := by
    simp only [Finset.sum_boole]
    exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ s))).trans (cap e)
  have lo := Finset.sum_le_sum row
  rw [Finset.sum_comm] at lo
  have hi := Finset.sum_le_sum (s := u) (fun e _ => col e)
  simp at lo hi
  change s.card ≤ u.card
  omega

/-- Round local incoming-count laws directly. All cross-row hypotheses are
one-resource capacities; no joint law on all variables and no list of cuts is supplied. -/
theorem round_tables (t : V → Finset E) (deg : ∀ v, 2 ≤ (t v).card)
    (incident : ∀ e, ∃ v, e ∈ t v)
    (arity : ∀ e, (Finset.univ.filter fun v => e ∈ t v).card ≤ 2)
    (w : V → Fin 5 → ℚ) (hw : ∀ v k, 0 ≤ w v k) (norm : ∀ v, ∑ k, w v k = 1)
    (p : V → E → ℚ) (hp : ∀ v e, 0 ≤ p v e)
    (localMean : ∀ v, ∑ k : Fin 5, w v k * (k.val : ℚ) = ∑ e ∈ t v, p v e)
    (shared : ∀ e, ∑ v, (if e ∈ t v then p v e else 0) ≤ 1)
    (d : ℕ) (low : (∑ v, ∑ k : Fin 5, w v k * (omittingCost (t v).card k.val : ℚ)) < (d : ℚ)+1) :
    ∃ owner : E → V, (∀ e, e ∈ t (owner e)) ∧ score t owner ≤ d := by
  classical
  let m := fun v => ∑ e ∈ t v, p v e
  let c := fun v => ∑ k : Fin 5, w v k * (omittingCost (t v).card k.val : ℚ)
  apply round_local t deg incident (single_hall t deg arity) m c _ _ _ d low
  · intro v
    exact Finset.sum_nonneg (fun k _ => mul_nonneg (hw v k) (by positivity))
  · intro v
    dsimp [m,c]; rw [← localMean,← Finset.sum_add_distrib]
    calc
      (2 : ℚ) = ∑ k, w v k * 2 := by rw [← Finset.sum_mul,norm]; norm_num
      _ ≤ _ := Finset.sum_le_sum (fun k _ => by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast orientation_row _ k.val (deg v)) (hw v k))
  · intro s
    let u := s.biUnion t
    let weight := fun v e => if e ∈ t v then p v e else 0
    have nn (v) (e) : 0 ≤ weight v e := by dsimp [weight]; split_ifs <;> simp [hp]
    have row (v) (hv : v ∈ s) : m v ≤ ∑ e ∈ u, weight v e := by
      calc
        _ = ∑ e ∈ t v, weight v e := by simp [m,weight]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (fun e he => Finset.mem_biUnion.mpr ⟨v,hv,he⟩) (fun e _ _ => nn v e)
    have col (e) : ∑ v ∈ s, weight v e ≤ 1 := (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ s) (fun v _ _ => nn v e)).trans (shared e)
    calc
      _ ≤ ∑ v ∈ s, ∑ e ∈ u, weight v e := Finset.sum_le_sum row
      _ = ∑ e ∈ u, ∑ v ∈ s, weight v e := Finset.sum_comm
      _ ≤ ∑ _e ∈ u, (1 : ℚ) := Finset.sum_le_sum (fun e _ => col e)
      _ = _ := by simp [u]

#print axioms round_tables
#print axioms round_local
#print axioms single_hall
#print axioms score_le_iff
end PartM.Capacity

import Base

/-! Exact arithmetic accompanying the Part E feedback. A triple atom uses the spin
    pattern it counts. The four forbidden patterns have product minus the allowed target. -/
namespace PartE
open scoped BigOperators
structure Triple where
  unit : ℝ
  x : ℝ
  y : ℝ
  z : ℝ
  xy : ℝ
  xz : ℝ
  yz : ℝ
  xyz : ℝ

noncomputable def atom (M : Triple) (a b c : ℝ) : ℝ :=
  (M.unit+a*M.x+b*M.y+c*M.z+a*b*M.xy+a*c*M.xz+b*c*M.yz+a*b*c*M.xyz)/8

noncomputable def forbidden (M : Triple) (t : ℝ) : ℝ :=
  atom M 1 1 (-t) + atom M 1 (-1) t + atom M (-1) 1 t + atom M (-1) (-1) (-t)

theorem block_identity (M : Triple) (t : ℝ) : forbidden M t=(M.unit-t*M.xyz)/2 := by
  unfold forbidden atom; ring

theorem block_forcing (M : Triple) (t : ℝ) (sg : t=1 ∨ t= -1)
    (hn : M.unit=1) (h : forbidden M t=0) : M.xyz=t := by
  rw [block_identity,hn] at h; rcases sg with rfl|rfl <;> linarith

theorem block_family_gap {r : ℕ} (M : Fin r → Triple) (t : Fin r → ℝ)
    (hn : ∀ j,(M j).unit=1) (cut : ∑ j,t j*(M j).xyz ≤ (r:ℝ)-2) :
    1 ≤ ∑ j,forbidden (M j) (t j) := by
  simp_rw [block_identity,hn,div_eq_mul_inv]
  rw [← Finset.sum_mul,Finset.sum_sub_distrib]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  linarith

def spin (a : Fin 5 → Bool) (i : Fin 5) : ℤ := if a i then 1 else -1
def pairs (a : Fin 5 → Bool) : ℤ :=
  ∑ i : Fin 5, ∑ j : Fin 5, if i<j then spin a i*spin a j else 0

theorem five_vertex_bound : ∀ a : Fin 5 → Bool, -2 ≤ pairs a := by decide +kernel

theorem five_mixture_bound (w : (Fin 5 → Bool) → ℝ) (pos : ∀ a,0 ≤ w a) (norm : ∑ a,w a=1) :
    -2 ≤ ∑ a,w a*(pairs a:ℝ) := by
  calc
    (-2:ℝ) = (∑ a,w a)*(-2) := by rw [norm]; ring
    _ = ∑ a,w a*(-2) := Finset.sum_mul ..
    _ ≤ ∑ a,w a*(pairs a:ℝ) := Finset.sum_le_sum (fun a _ => by
      have h : (-2:ℝ) ≤ (pairs a:ℝ) := by exact_mod_cast five_vertex_bound a
      exact mul_le_mul_of_nonneg_left h (pos a))

theorem nae_triple_identity (M : Triple) :
    atom M 1 1 1 + atom M (-1) (-1) (-1) = (M.unit+M.xy+M.xz+M.yz)/4 := by unfold atom; ring

theorem five_pair_gap (p : ℝ) (h : -2 ≤ p) : 1 ≤ (10+3*p)/4 := by linarith
theorem five_psd_gap (p : ℝ) (h : 0 ≤ 5+2*p) : 5/8 ≤ (10+3*p)/4 := by linarith

theorem local_pair_witness : (10:ℚ)*(-1/3)< -2 ∧ (10+3*(10*(-1/3)):ℚ)/4=0 := by norm_num
section Parity
variable {A : Type*} [AddCommGroup A]

def signed (b : Bool) (y : ℝ) : ℝ := if b then -y else y
def step (p q : A × Bool) : A × Bool := (p.1+q.1,Bool.xor p.2 q.2)
def deficit (y : A → ℝ) (p : A × Bool) : ℝ := 1 - signed p.2 (y p.1)

/-- The triangle inequality for signed deficits when all nontrivial coordinates
    have magnitude at most one third. The support group has exponent two. -/
theorem third_triangle (y : A → ℝ) (base : y 0=1)
    (invol : ∀ a : A,a+a=0) (small : ∀ a : A,a≠0 → |y a| ≤ 1/3)
    (p q : A × Bool) : deficit y (step p q) ≤ deficit y p + deficit y q := by
  obtain ⟨a,s⟩ := p
  obtain ⟨b,t⟩ := q
  have unit (v : A) : -1 ≤ y v ∧ y v ≤ 1 := by
    by_cases hz : v=0
    · simp [hz,base]
    · have h := abs_le.mp (small v hz); constructor <;> linarith [h.1,h.2]
  by_cases ha : a=0
  · subst a; have bounds := unit b
    cases s <;> cases t <;> simp [step,deficit,signed,base] <;> linarith [bounds.1,bounds.2]
  by_cases hb : b=0
  · subst b; have bounds := unit a
    cases s <;> cases t <;> simp [step,deficit,signed,base] <;> linarith [bounds.1,bounds.2]
  by_cases hc : a+b=0
  · have same : a=b := add_right_cancel (hc.trans (invol b).symm)
    subst a; have bounds := unit b
    cases s <;> cases t <;> simp [step,deficit,signed,base,invol] <;> linarith [bounds.1,bounds.2]
  have aa := abs_le.mp (small a ha)
  have bb := abs_le.mp (small b hb)
  have cc := abs_le.mp (small (a+b) hc)
  cases s <;> cases t <;> simp [step,deficit,signed] <;> linarith [aa.1,aa.2,bb.1,bb.2,cc.1,cc.2]

/-- Any signed triangle metric telescopes around every inconsistent parity dependency. -/
theorem cycle_of_triangles (y : A → ℝ)
    (triangle : ∀ p q : A × Bool, deficit y (step p q) ≤ deficit y p + deficit y q)
    (xs : List (A × Bool)) (p : A × Bool) :
    deficit y (xs.foldl step p) ≤ deficit y p + (xs.map (deficit y)).sum := by
  induction xs generalizing p with
  | nil => simp
  | cons u us ih =>
    have e := triangle p u
    have h := ih (step p u)
    simp only [List.foldl_cons,List.map_cons,List.sum_cons]
    linarith

/-- Every finite signed inconsistent parity check passes throughout this entire cube. -/
theorem third_cube_passes_all_cycles (y : A → ℝ) (base : y 0=1)
    (invol : ∀ a : A,a+a=0) (small : ∀ a : A,a≠0 → |y a| ≤ 1/3)
    (xs : List (A × Bool)) (oddCycle : xs.foldl step (0,false)=(0,true)) :
    2 ≤ (xs.map (deficit y)).sum := by
  have h := cycle_of_triangles y (third_triangle y base invol small) xs (0,false)
  rw [oddCycle] at h; norm_num [deficit,signed,base] at h ⊢; exact h

/-- A three-support dependency witnesses sharpness of the common radius. -/
theorem three_term_sharp (u : ℝ) (hu : 1/3 < u) : 3*(1-u)<2 := by linarith
end Parity

noncomputable def naeMoment {n : ℕ} (a : Fin n → ZMod 2) : ℝ :=
  if a=0 then 1 else if (Finset.univ.filter (fun i => a i ≠ 0)).card=2 then -(1/3) else 0

theorem nae_all_cycles {n : ℕ} (xs : List ((Fin n → ZMod 2) × Bool))
    (oddCycle : xs.foldl step (0,false)=(0,true)) :
    2 ≤ (xs.map (deficit naeMoment)).sum := by
  apply third_cube_passes_all_cycles _ _ _ _ xs oddCycle
  · simp [naeMoment]
  · intro a; funext i
    exact (show ∀ z : ZMod 2, z+z=0 by decide) (a i)
  · intro a h; unfold naeMoment; split <;> rename_i hc
    · contradiction
    · split <;> norm_num

/-- The imbalance of an odd number of spins is an odd integer. Equal weights on
the two nearest class sizes make the bound sharp. -/
theorem odd_pair_bound (k d p : ℤ) (pairsIdentity : 2*p=(2*d+1)^2-(2*k+1)) :
    -k ≤ p := by
  have h : 0 ≤ d*(d+1) := by
    by_cases hd : 0 ≤ d
    · exact mul_nonneg hd (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  nlinarith


/-- Product of the literal signs of the four forbidden atoms on one support,
    evaluated only on the indicated set of slots. The full coefficient carries
    minus the target. -/
def atomSign (a b c : ℝ) : Fin 3 → ℝ := ![a,b,c]

theorem four_columns (t : ℝ) (u : Finset (Fin 3)) :
    (∏ k ∈ u, atomSign 1 1 (-t) k) + (∏ k ∈ u, atomSign 1 (-1) t k) +
    (∏ k ∈ u, atomSign (-1) 1 t k) + (∏ k ∈ u, atomSign (-1) (-1) (-t) k)
      = (if u=∅ then 4 else 0) + (if u=Finset.univ then -4*t else 0) := by
  have hcard : ∀ v : Finset (Fin 3), v=∅ ∨ v={0} ∨ v={1} ∨ v={2} ∨
      v={0,1} ∨ v={0,2} ∨ v={1,2} ∨ v={0,1,2} := by decide
  have hall : (Finset.univ : Finset (Fin 3)) = {0,1,2} := by decide
  rcases hcard u with h|h|h|h|h|h|h|h <;> subst u <;>
    norm_num [hall,atomSign,Finset.prod_insert,Finset.ext_iff,Fin.forall_fin_succ]; ring

noncomputable def slotEnergy (Y : Finset (Fin 3) → ℝ) (s : Fin 3 → ℝ) : ℝ :=
    ∑ u : Finset (Fin 3), ((∏ k ∈ u,s k)/8)*Y u

theorem four_slot_energy (Y : Finset (Fin 3) → ℝ) (t : ℝ) :
    slotEnergy Y (atomSign 1 1 (-t)) + slotEnergy Y (atomSign 1 (-1) t) +
    slotEnergy Y (atomSign (-1) 1 t) + slotEnergy Y (atomSign (-1) (-1) (-t)) =
      (Y ∅ - t*Y Finset.univ)/2 := by
  unfold slotEnergy
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  simp_rw [← add_mul,← add_div,four_columns,add_div,add_mul]
  rw [Finset.sum_add_distrib]
  simp [ite_div,ite_mul]; ring

/-- Unfold the repository's precise lift into the same signed slot contributions. -/
theorem canonical_slot_energy {n m : ℕ} (S : ClauseSystem n m) (Y : cLiftIndex n → ℝ) :
    cLiftEnergy S Y = ∑ j, slotEnergy (fun u => Y (cSlotIndex S j u)) (fun k => -S.q j k) := by
  classical
  simp [cLiftEnergy,slotEnergy,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
/-- The four CNF clause rows, indexed by the patterns that violate them. -/
noncomputable def badRow (t : ℝ) : Fin 4 → (Fin 3 → ℝ) :=
  ![atomSign 1 1 (-t), atomSign 1 (-1) t, atomSign (-1) 1 t, atomSign (-1) (-1) (-t)]

/-- Exact value of the canonical functional on a formula partitioned into
    complete parity blocks. Different blocks may share variables. -/
theorem canonical_blocks_identity {n m r : ℕ} (S : ClauseSystem n m)
    (ix : Fin r × Fin 4 ≃ Fin m) (Y : cLiftIndex n → ℝ) (t : Fin r → ℝ)
    (same : ∀ j a, S.v (ix (j,a)) = S.v (ix (j,0)))
    (signs : ∀ j a k, -S.q (ix (j,a)) k = badRow (t j) a k)
    (unit : ∀ j, Y (cSlotIndex S (ix (j,0)) ∅)=1) :
    cLiftEnergy S Y = ((r:ℝ)-∑ j,t j*Y (cSlotIndex S (ix (j,0)) Finset.univ))/2 := by
  classical
  rw [canonical_slot_energy,← ix.sum_comp,Fintype.sum_prod_type]
  have hr (j : Fin r) (a : Fin 4) :
      slotEnergy (fun u => Y (cSlotIndex S (ix (j,a)) u)) (fun k => -S.q (ix (j,a)) k) =
        slotEnergy (fun u => Y (cSlotIndex S (ix (j,0)) u)) (badRow (t j) a) := by
    congr 1
    · funext u; congr 1; apply Subtype.ext; exact congrArg (fun f => u.image f) (same j a)
    · exact funext (signs j a)
  simp_rw [hr]
  have sum4 (j : Fin r) :
      ∑ a, slotEnergy (fun u => Y (cSlotIndex S (ix (j,0)) u)) (badRow (t j) a) =
      (1-t j*Y (cSlotIndex S (ix (j,0)) Finset.univ))/2 := by
    rw [Fin.sum_univ_four]
    simpa [badRow,unit,add_assoc] using four_slot_energy (fun u => Y (cSlotIndex S (ix (j,0)) u)) (t j)
  simp_rw [sum4]; rw [← Finset.sum_div,Finset.sum_sub_distrib]; simp

theorem canonical_blocks_unit_gap {n m r : ℕ} (S : ClauseSystem n m)
    (ix : Fin r × Fin 4 ≃ Fin m) (Y : cLiftIndex n → ℝ) (t : Fin r → ℝ)
    (same : ∀ j a, S.v (ix (j,a)) = S.v (ix (j,0)))
    (signs : ∀ j a k, -S.q (ix (j,a)) k = badRow (t j) a k)
    (unit : ∀ j, Y (cSlotIndex S (ix (j,0)) ∅)=1)
    (cut : ∑ j,t j*Y (cSlotIndex S (ix (j,0)) Finset.univ) ≤ (r:ℝ)-2) :
    1 ≤ cLiftEnergy S Y := by rw [canonical_blocks_identity S ix Y t same signs unit]; linarith

/-- The diagonal spin square is the constant monomial, including when the spin
    itself takes value minus one. -/
def pairSlot {n : ℕ} (i j : Fin n) : cLiftIndex n :=
  if i=j then ⟨∅,by simp⟩ else ⟨{i,j},by
    have h := Finset.card_insert_le i ({j} : Finset (Fin n)); simp at h; omega⟩

noncomputable def corrEntry {n : ℕ} (i j : Fin n) :
    (cLiftIndex n → ℝ) →ₗ[ℝ] ℝ :=
  let e (s : cLiftIndex n) := LinearMap.proj (R := ℝ) (φ := fun _ : cLiftIndex n => ℝ) s
  (1/4:ℝ) • (e ⟨∅,by simp⟩ + e ⟨{i},by simp⟩ + e ⟨{j},by simp⟩ + e (pairSlot i j))

theorem corr_vertex {n : ℕ} (a : Fin n → Bool) (i j : Fin n) :
    corrEntry i j (cLiftAt (spinOf a)) = (if a i && a j then 1 else 0) := by
  by_cases h : i=j
  · subst j; cases h₁ : a i <;> norm_num [corrEntry,pairSlot,cLiftAt,spinOf,h₁]
  · cases h₁ : a i <;> cases h₂ : a j <;>
      norm_num [corrEntry,pairSlot,cLiftAt,spinOf,h,h₁,h₂,Finset.prod_insert]

/-- The image of the canonical moment body is exactly the binary correlation polytope,
    defined here by its vertex mixtures. Uses the same distribution in both directions. -/
theorem corr_image {n : ℕ} (Q : Fin n → Fin n → ℝ) :
    (∃ Y, s117_InMomentBody Y ∧ ∀ i j, Q i j=corrEntry i j Y) ↔
    ∃ w : (Fin n → Bool) → ℝ, s117_IsWeight w ∧
      ∀ i j, Q i j=∑ a,w a*(if a i && a j then 1 else 0) := by
  constructor
  · rintro ⟨Y,⟨w,hw,rfl⟩,he⟩
    refine ⟨w,hw,?_⟩
    intro i j; rw [he,map_sum]; simp [map_smul,corr_vertex,smul_eq_mul]
  · rintro ⟨w,hw,he⟩
    refine ⟨_,⟨w,hw,rfl⟩,?_⟩
    intro i j; rw [he,map_sum]; simp [map_smul,corr_vertex,smul_eq_mul]

section TripleCover
variable {E : Type*}

/-- Number of selected triples that contain a given ground element. -/
def coverDegree {n : ℕ} (edge : E → Finset (Fin n)) (selected : Finset E) (v : Fin n) : ℕ :=
  ∑ e ∈ selected, if v ∈ edge e then 1 else 0

theorem cover_degree_sum {n : ℕ} (edge : E → Finset (Fin n)) (selected : Finset E)
    (width : ∀ e ∈ selected,(edge e).card=3) :
    ∑ v, coverDegree edge selected v = 3*selected.card := by
  classical
  unfold coverDegree
  rw [Finset.sum_comm]
  simp [Nat.mul_comm]
  calc
    _ = ∑ _e ∈ selected, (3:ℕ) := Finset.sum_congr rfl width
    _ = selected.card*3 := by simp

/-- With all 3k ring rows selected, parity requires odd cover degree on
    every original vertex. The weight threshold allows at most k old triples. -/
theorem exact_cover_iff_odd_budget {k n : ℕ} (size : n=3*k) (edge : E → Finset (Fin n))
    (selected : Finset E) (width : ∀ e ∈ selected,(edge e).card=3) :
    (∀ v,coverDegree edge selected v=1) ↔
      (∀ v,Odd (coverDegree edge selected v)) ∧ selected.card≤k := by
  subst n
  have mass := cover_degree_sum edge selected width
  constructor
  · intro exactCover
    simp [exactCover] at mass
    exact ⟨fun v => by rw [exactCover]; decide,by omega⟩
  · rintro ⟨odd,budget⟩ v
    have lower (i : Fin (3*k)) : 1 ≤ coverDegree edge selected i := by
      obtain ⟨u,hu⟩ := odd i; omega
    by_contra h
    have bad : 1 < coverDegree edge selected v := by have := lower v; omega
    have lt := Finset.sum_lt_sum (s := (Finset.univ : Finset (Fin (3*k))))
      (f := fun _ => (1:ℕ)) (g := coverDegree edge selected)
      (fun i _ => lower i) ⟨v,Finset.mem_univ _,bad⟩
    simp at lt; omega

/-- At a private ring vertex the two incident selected bits must agree.
    Propagation from the marked first row forces the whole ring. -/
theorem marker_propagates {n : ℕ} (selected : Fin (n+1) → Bool)
    (first : selected 0=true) (link : ∀ i : Fin n,selected i.castSucc=selected i.succ) :
    ∀ i,selected i=true :=
  Fin.induction first (fun i ih => (link i).symm.trans ih)

/-- Costs in units of 1/(4k+1). A wrong sign already costs 8k. Every
    nonempty inconsistent dependency on listed triples contains at least two terms. -/
theorem cheap_cycle_iff {k cheap wrong : ℕ} (hk : 1≤k) (two : 2≤cheap+wrong) :
    2*cheap+(8*k)*wrong < 2*(4*k+1) ↔ wrong=0 ∧ cheap≤4*k := by
  constructor
  · intro h
    have noWrong : wrong=0 := by
      by_contra nonzero
      by_cases one : wrong=1
      · subst wrong; simp at h; omega
      have big := Nat.mul_le_mul_left (8*k) (show 2≤wrong by omega)
      omega
    subst wrong; simp at h; exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, lengthBound⟩; simp; omega

theorem even_next_iff (d : ℕ) : Even (d+1) ↔ Odd d := by
  constructor
  · rintro ⟨i,hi⟩; exact ⟨i-1,by omega⟩
  · rintro ⟨i,hi⟩; exact ⟨i+1,by omega⟩

/-- Preferred-sign separation on the actual marked ring. Its private vertices
    have consecutive ring incidences (including the closing incidence). Each
    primary vertex reads its old triple degree plus its unique feeder bit. -/
theorem exact_cover_iff_marked_ring {k n : ℕ} (size : n+1=3*k)
    (edge : E → Finset (Fin (n+1))) (width : ∀ e,(edge e).card=3) :
    (∃ s : Finset E, ∀ v,coverDegree edge s v=1) ↔
    ∃ (s : Finset E) (f : Fin (n+1) → Bool),
      f 0=true ∧ (∀ i : Fin n, Even ((f i.castSucc).toNat+(f i.succ).toNat)) ∧
      Even ((f (Fin.last n)).toNat+(f 0).toNat) ∧
      (∀ v,Even (coverDegree edge s v+(f v).toNat)) ∧
      2*((Finset.univ.filter (fun v => f v=true)).card+s.card)<2*(4*k+1) := by
  have rule (s : Finset E) := exact_cover_iff_odd_budget size edge s (fun e _ => width e)
  constructor
  · rintro ⟨s,hs⟩
    have budget := ((rule s).1 hs).2
    refine ⟨s,fun _ => true,rfl,fun _ => ⟨1,rfl⟩,⟨1,rfl⟩,?_,?_⟩
    · intro v; rw [hs]; exact ⟨1,rfl⟩
    · simp; omega
  · rintro ⟨s,f,marked,adjacent,_,ground,cost⟩
    have same (a b : Bool) (even : Even (a.toNat+b.toNat)) : a=b := by
      cases a <;> cases b <;> simp_all
    have forced := marker_propagates f marked (fun i => same _ _ (adjacent i))
    refine ⟨s,(rule s).2 ⟨?_,?_⟩⟩
    · intro v; apply (even_next_iff _).1; simpa [forced] using ground v
    · simp [forced] at cost; omega

/-- Coefficient of a point failing h+1 clauses in the order-three
    inclusion-exclusion lower bound. The zero-failure coefficient is one. -/
theorem triple_bonferroni_atom (h : ℕ) :
    1-((h:ℤ)+1)+((h+1).choose 2:ℤ)-((h+1).choose 3:ℤ) = -(h.choose 3:ℤ) := by
  rw [Nat.choose_succ_succ, Nat.choose_succ_succ, Nat.choose_one_right]
  push_cast
  ring

end TripleCover

end PartE

#print axioms PartE.block_identity
#print axioms PartE.block_forcing
#print axioms PartE.block_family_gap
#print axioms PartE.five_vertex_bound
#print axioms PartE.five_mixture_bound
#print axioms PartE.nae_triple_identity
#print axioms PartE.five_pair_gap
#print axioms PartE.five_psd_gap
#print axioms PartE.local_pair_witness
#print axioms PartE.third_triangle
#print axioms PartE.cycle_of_triangles
#print axioms PartE.third_cube_passes_all_cycles
#print axioms PartE.three_term_sharp
#print axioms PartE.nae_all_cycles
#print axioms PartE.odd_pair_bound
#print axioms PartE.four_columns
#print axioms PartE.four_slot_energy
#print axioms PartE.canonical_slot_energy
#print axioms PartE.canonical_blocks_identity
#print axioms PartE.canonical_blocks_unit_gap
#print axioms PartE.corr_vertex
#print axioms PartE.corr_image
#print axioms PartE.cover_degree_sum
#print axioms PartE.exact_cover_iff_odd_budget
#print axioms PartE.marker_propagates
#print axioms PartE.cheap_cycle_iff
#print axioms PartE.exact_cover_iff_marked_ring
#print axioms PartE.even_next_iff
#print axioms PartE.triple_bonferroni_atom

noncomputable section

/-! # §178  [Fable] EUREKA XLVII — THE MARGIN IS THE CONSTANT 1, AND A SECOND LINEAR FAMILY:
THE HYPERMETRIC CUTS

Timestamp 2026-11-30T10:40Z — Fable.

Two things, both linear in the lift coordinates and both uniform in `n`.

**§178.1 composes §176 with Codex's §177.**  §176 proved the parity cut valid on the moment body;
§177's `canonical_blocks_unit_gap` turns the cut into `1 ≤ cLiftEnergy` on a formula partitioned
into complete parity blocks.  Composing, any relaxation that carries the unit coordinate and
satisfies the cut has `s134_HasMargin F R 1`: §134's inverse-polynomial scalar, delivered at the
constant `1`, which is the largest it can be.  `s134_margin_certificate_decides` then needs only
`δ/4 = 1/4` accuracy.

**§178.2 adds a second family, valid for every integer weight vector with odd coefficient sum.**
For `b : Fin n → ℤ` with `∑ i, b i` odd, the integer form `∑ i, b i · x i` is odd at every Boolean
vertex, hence never zero, hence has square at least one.  Expanding the square in the lift
coordinates gives the LINEAR inequality

`1 ≤ ∑ i, ∑ j, b i · b j · Y (pairSlot i j)`

valid on every Boolean vertex and therefore, by averaging, on the whole moment body.  This is the
hypermetric family of the correlation polytope, written in the lift coordinates; §177's `corr_image`
is what identifies the pair projection of the moment body with that polytope, so the family is
valid for exactly that reason.  Codex's five-variable NAE bound is the all-ones case at `n = 5`
(`s178_hypermetric_all_ones_odd`), and the family covers every odd `n` and every integer weighting
at once.  It is a different mechanism from the parity cuts: it sees the region where every
nonconstant moment is small, which is precisely where §177 shows every parity cut passes.
-/

/-! ## §178.1  The margin is the constant 1 on parity-block formulas -/

/-- [Fable] **The cut-augmented relaxation has energy at least 1, unconditionally.**  Composition of
§176's cut with Codex's §177 block identity.  No satisfiability hypothesis is needed: the bound
holds at every admissible point. -/
theorem s178_cut_relaxation_energy_ge_one {n m r : ℕ} (S : ClauseSystem n m)
    (ix : Fin r × Fin 4 ≃ Fin m) (t : Fin r → ℝ)
    (same : ∀ j a, S.v (ix (j, a)) = S.v (ix (j, 0)))
    (signs : ∀ j a k, -S.q (ix (j, a)) k = PartE.badRow (t j) a k)
    (R : (cLiftIndex n → ℝ) → Prop)
    (hunit : ∀ Y, R Y → ∀ j, Y (cSlotIndex S (ix (j, 0)) ∅) = 1)
    (hcut : ∀ Y, R Y →
      ∑ j, t j * Y (cSlotIndex S (ix (j, 0)) Finset.univ) ≤ (r : ℝ) - 2) :
    ∀ Y, R Y → 1 ≤ cLiftEnergy S Y := by
  intro Y hR
  exact PartE.canonical_blocks_unit_gap S ix Y t same signs (hunit Y hR) (hcut Y hR)

/-- [Fable] **§134's margin, delivered at the constant 1.**  `s134_HasMargin F R 1` for every
relaxation that carries the unit coordinate and satisfies the parity cut, on any formula
partitioned into complete parity blocks.  By `s134_margin_certificate_decides` an accuracy of
`1/4` then decides satisfiability, so nothing inverse-polynomial is required here at all. -/
theorem s178_hasMargin_one_of_cut {n m r : ℕ} (F : Formula3 n m)
    (ix : Fin r × Fin 4 ≃ Fin m) (t : Fin r → ℝ)
    (same : ∀ j a, F.toSystem.v (ix (j, a)) = F.toSystem.v (ix (j, 0)))
    (signs : ∀ j a k, -F.toSystem.q (ix (j, a)) k = PartE.badRow (t j) a k)
    (R : (cLiftIndex n → ℝ) → Prop)
    (hunit : ∀ Y, R Y → ∀ j, Y (cSlotIndex F.toSystem (ix (j, 0)) ∅) = 1)
    (hcut : ∀ Y, R Y →
      ∑ j, t j * Y (cSlotIndex F.toSystem (ix (j, 0)) Finset.univ) ≤ (r : ℝ) - 2) :
    s134_HasMargin F R 1 := by
  intro _ Y hR
  exact s178_cut_relaxation_energy_ge_one F.toSystem ix t same signs R hunit hcut Y hR

/-! ## §178.2  The hypermetric family: one linear cut per odd integer weight vector -/

/-- [Fable] The integer spin form attached to an integer weight vector. -/
def s178_intForm {n : ℕ} (b : Fin n → ℤ) (a : Fin n → Bool) : ℤ :=
  ∑ i, b i * (if a i then 1 else -1)

/-- [Fable] An integer spin form has the parity of its coefficient sum, at every vertex. -/
theorem s178_intForm_parity {n : ℕ} (b : Fin n → ℤ) (a : Fin n → Bool) :
    ((s178_intForm b a : ℤ) : ZMod 2) = ((∑ i, b i : ℤ) : ZMod 2) := by
  unfold s178_intForm
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : a i <;> simp [h, CharTwo.neg_eq]

/-- [Fable] With an odd coefficient sum the form never vanishes — all `n`, every vertex. -/
theorem s178_intForm_ne_zero {n : ℕ} (b : Fin n → ℤ) (hodd : Odd (∑ i, b i))
    (a : Fin n → Bool) : s178_intForm b a ≠ 0 := by
  intro h
  have hc := s178_intForm_parity b a
  rw [h] at hc
  have hdvd : (2:ℤ) ∣ ∑ i, b i :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (∑ i, b i) 2).1 (by simpa using hc.symm)
  obtain ⟨k, hk⟩ := hdvd
  obtain ⟨jj, hj⟩ := hodd
  omega

/-- [Fable] Hence its square is at least one. -/
theorem s178_intForm_sq_ge_one {n : ℕ} (b : Fin n → ℤ) (hodd : Odd (∑ i, b i))
    (a : Fin n → Bool) : (1:ℤ) ≤ (s178_intForm b a) ^ 2 := by
  rcases lt_or_gt_of_ne (s178_intForm_ne_zero b hodd a) with hlt | hgt
  · have hle : s178_intForm b a ≤ -1 := by omega
    nlinarith [sq_nonneg (s178_intForm b a + 1)]
  · have hge : 1 ≤ s178_intForm b a := by omega
    nlinarith [sq_nonneg (s178_intForm b a - 1)]

/-- [Fable] On the lift, the pair slot of `i` and `j` always carries the product of the two spins,
including the diagonal, because a spin squares to one. -/
theorem s178_cLiftAt_pairSlot {n : ℕ} (a : Fin n → Bool) (i j : Fin n) :
    cLiftAt (spinOf a) (PartE.pairSlot i j) = spinOf a i * spinOf a j := by
  classical
  by_cases h : i = j
  · subst h
    simp [PartE.pairSlot, cLiftAt, s176_spin_mul_self]
  · have hmem : i ∉ ({j} : Finset (Fin n)) := by simpa using h
    simp [PartE.pairSlot, cLiftAt, h, Finset.prod_insert hmem]

/-- [Fable] The hypermetric functional: one fixed LINEAR functional per integer weight vector. -/
def s178_hyperMap {n : ℕ} (b : Fin n → ℤ) : (cLiftIndex n → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i, ∑ j, ((b i : ℝ) * (b j : ℝ)) •
    LinearMap.proj (R := ℝ) (φ := fun _ : cLiftIndex n => ℝ) (PartE.pairSlot i j)

theorem s178_hyperMap_apply {n : ℕ} (b : Fin n → ℤ) (Y : cLiftIndex n → ℝ) :
    s178_hyperMap b Y = ∑ i, ∑ j, ((b i : ℝ) * (b j : ℝ)) * Y (PartE.pairSlot i j) := by
  unfold s178_hyperMap
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]

/-- [Fable] The real spin form equals the cast of the integer one. -/
theorem s178_form_cast {n : ℕ} (b : Fin n → ℤ) (a : Fin n → Bool) :
    (∑ i, (b i : ℝ) * spinOf a i) = ((s178_intForm b a : ℤ) : ℝ) := by
  unfold s178_intForm
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : a i <;> simp [spinOf, h]

/-- [Fable] At a vertex the hypermetric functional is exactly the square of the spin form. -/
theorem s178_hyperMap_vertex {n : ℕ} (b : Fin n → ℤ) (a : Fin n → Bool) :
    s178_hyperMap b (cLiftAt (spinOf a)) = (∑ i, (b i : ℝ) * spinOf a i) ^ 2 := by
  rw [s178_hyperMap_apply, sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [s178_cLiftAt_pairSlot]
  ring

/-- [Fable] **The hypermetric inequality at a vertex**, for every integer weight vector with odd
coefficient sum.  All `n`, no range bound. -/
theorem s178_hypermetric_vertex {n : ℕ} (b : Fin n → ℤ) (hodd : Odd (∑ i, b i))
    (a : Fin n → Bool) : (1:ℝ) ≤ s178_hyperMap b (cLiftAt (spinOf a)) := by
  rw [s178_hyperMap_vertex, s178_form_cast]
  exact_mod_cast s178_intForm_sq_ge_one b hodd a

/-- [Fable] **The hypermetric inequality on the whole moment body**, by averaging.  Linear, so the
admissible set stays convex — the same property that made §176's parity cut free. -/
theorem s178_hypermetric_body {n : ℕ} (b : Fin n → ℤ) (hodd : Odd (∑ i, b i))
    {Y : cLiftIndex n → ℝ} (hY : s117_InMomentBody Y) : (1:ℝ) ≤ s178_hyperMap b Y := by
  obtain ⟨w, ⟨hw0, hw1⟩, hYw⟩ := hY
  rw [hYw, map_sum]
  calc (1:ℝ) = ∑ a : Fin n → Bool, w a * 1 := by rw [← Finset.sum_mul, hw1, one_mul]
    _ ≤ ∑ a : Fin n → Bool, s178_hyperMap b (w a • cLiftAt (spinOf a)) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [map_smul, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (s178_hypermetric_vertex b hodd a) (hw0 a)

/-- [Fable] The inequality written out, so it can be read off as a cut. -/
theorem s178_hypermetric_explicit {n : ℕ} (b : Fin n → ℤ) (hodd : Odd (∑ i, b i))
    {Y : cLiftIndex n → ℝ} (hY : s117_InMomentBody Y) :
    (1:ℝ) ≤ ∑ i, ∑ j, ((b i : ℝ) * (b j : ℝ)) * Y (PartE.pairSlot i j) := by
  rw [← s178_hyperMap_apply]
  exact s178_hypermetric_body b hodd hY

/-- [Fable] Codex's five-variable NAE pair bound is the all-ones case at `n = 5`.  Stated for every
odd `n`: the sum of all `n²` pair-slot coordinates is at least one on the moment body. -/
theorem s178_hypermetric_all_ones_odd {n : ℕ} (hn : Odd n) {Y : cLiftIndex n → ℝ}
    (hY : s117_InMomentBody Y) :
    (1:ℝ) ≤ ∑ i, ∑ j, Y (PartE.pairSlot i j) := by
  have hsum : (∑ _i : Fin n, (1:ℤ)) = (n:ℤ) := by simp
  have hodd : Odd (∑ _i : Fin n, (1:ℤ)) := by
    rw [hsum]; exact_mod_cast hn
  have h := s178_hypermetric_explicit (fun _ => (1:ℤ)) hodd hY
  simpa using h

/-- [Fable] **CAPSTONE §178.**  Two independent linear mechanisms, both convexity-preserving, with
the margin already at the constant 1 on parity-block formulas.  The construction target of row 2046
now reads: a separation oracle, polynomial under a stated cost model, for the union of the parity
family of §176 and the hypermetric family of §178, restricted to the points a search actually
reaches.  Codex's §177 shows the unrestricted parity separation on arbitrary listed triples is
NP-complete, so the restriction is not optional; and §177's `corr_image` plus the published
extension-complexity lower bound for the correlation polytope shows no polynomial explicit linear
description of the full hull exists, so the oracle must be implicit.  Per the framing convention
this is a construction target, never an equivalence. -/
theorem s178_capstone_two_families {n : ℕ} (b : Fin n → ℤ) (hodd : Odd (∑ i, b i))
    (r : ℕ) (T : Fin r → cLiftIndex n) (t : Fin r → ℝ) (ht : ∀ j, t j = 1 ∨ t j = -1)
    (heven : ∀ i, 2 ∣ (Finset.univ.filter fun j => i ∈ (T j).val).card)
    (hneg : (∏ j, t j) = -1) :
    (∀ Y, s117_InMomentBody Y → s176_parityMap T t Y ≤ (r:ℝ) - 2)
      ∧ (∀ Y, s117_InMomentBody Y → (1:ℝ) ≤ s178_hyperMap b Y)
      ∧ (∀ Y Z : cLiftIndex n → ℝ, ∀ lam : ℝ,
          s178_hyperMap b (lam • Z + (1 - lam) • Y)
            = lam * s178_hyperMap b Z + (1 - lam) * s178_hyperMap b Y) := by
  refine ⟨?_, fun Y hY => s178_hypermetric_body b hodd hY, ?_⟩
  · intro Y hY
    exact s176_body_score_le T t ht
      (fun a => s176_hno_of_product_mismatch T t
        (fun c => s176_even_occurrence_vertex c T heven) hneg a) hY
  · intro Y Z lam
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

end

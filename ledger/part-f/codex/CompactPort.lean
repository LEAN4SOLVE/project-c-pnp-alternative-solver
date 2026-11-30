import ProjectC

/-! Replay for the ten-variable version of the §184 hidden-port certificate.
Variable order is u, v, w, a, a′, b, c, d, e, f. The false bit denotes spin +1. -/
namespace CompactPortReceipt

open PartFVirtual

def blocks : Fin 7 → Fin 3 → Fin 10 :=
  ![![3, 5, 6], ![4, 7, 8], ![5, 7, 9], ![6, 8, 9],
    ![0, 3, 4], ![1, 3, 4], ![2, 0, 1]]

def evenAt (x : Fin 10 → Bool) (j : Fin 7) : Prop :=
  xor (x (blocks j 0)) (xor (x (blocks j 1)) (x (blocks j 2))) = false

theorem true_ports (x : Fin 10 → Bool) (h : ∀ j, evenAt x j) :
    x 0 = false ∧ x 1 = false ∧ x 2 = false := by
  have hu := port_forced (x 0) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9)
    (h 0) (h 1) (h 2) (h 3) (h 4)
  have hv := port_forced (x 1) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9)
    (h 0) (h 1) (h 2) (h 3) (h 5)
  have hw := h 6
  change xor (x 2) (xor (x 0) (x 1)) = false at hw
  exact ⟨hu, hv, by simpa [hu, hv] using hw⟩

instance (x : Fin 10 → Bool) (j : Fin 7) : Decidable (evenAt x j) := by
  unfold evenAt
  infer_instance

def cost (x : Fin 10 → Bool) : ℕ :=
  (Finset.univ.filter fun j => ¬ evenAt x j).card +
    if x 0 = false ∧ x 1 = false ∧ x 2 = false then 1 else 0

theorem every_assignment_costs_one_or_more (x : Fin 10 → Bool) : 1 ≤ cost x := by
  by_cases h : ∀ j, evenAt x j
  · simp [cost, true_ports x h]
  · push Not at h
    obtain ⟨j, hj⟩ := h
    have pos : 0 < (Finset.univ.filter fun k => ¬ evenAt x k).card :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    unfold cost
    omega

theorem all_plus_attains_one : cost (fun _ => false) = 1 := by decide +kernel

def edge : Fin 10 → Fin 7 := ![0, 0, 0, 1, 1, 2, 3, 4, 5, 6]
def phase : Fin 10 → Bool := ![true, true, false, false, true, false, false, false, false, false]

def moment3 (i j k : Fin 10) : ℤ :=
  pm (phase i) * pm (phase j) * pm (phase k) *
    virtual ((edgeMask (edge i) ^^^ edgeMask (edge j)) ^^^ edgeMask (edge k))

theorem all_seven_positive : ∀ j, moment3 (blocks j 0) (blocks j 1) (blocks j 2) = 1 := by
  decide +kernel

theorem missing_atom :
    virtualAtom (edgeMask (edge 0)) (edgeMask (edge 1)) (edgeMask (edge 2))
      (pm (phase 0)) (pm (phase 1)) (pm (phase 2)) = 0 := by decide +kernel

theorem every_local_table (i j k : Fin 10) (s t u : Bool) :
    0 ≤ virtualAtom (edgeMask (edge i)) (edgeMask (edge j)) (edgeMask (edge k))
      (pm (xor s (phase i))) (pm (xor t (phase j))) (pm (xor u (phase k))) :=
  virtual_local _ _ _ _ _ _

theorem product_pullback (a b : BitVec 6) (p q s t : Bool)
    (ha : shortMask a) (hb : shortMask b) (hc : shortMask (a ^^^ b)) :
    pm s * (pm p * virtual a) + pm t * (pm q * virtual b) -
      pm s * pm t * (pm (xor p q) * virtual (a ^^^ b)) ≤ 1 := by
  have sign_mul : ∀ i j, pm (xor i j) = pm i * pm j := by decide
  have valid := virtual_product a b ha hb hc (xor s p) (xor t q)
  simp only [sign_mul] at valid ⊢
  linarith only [valid]

#print axioms every_assignment_costs_one_or_more
#print axioms all_plus_attains_one
#print axioms true_ports
#print axioms all_seven_positive
#print axioms missing_atom
#print axioms every_local_table
#print axioms product_pullback
end CompactPortReceipt

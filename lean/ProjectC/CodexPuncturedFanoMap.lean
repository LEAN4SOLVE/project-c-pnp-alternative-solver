import ProjectC
import ProjectC.CodexGroupAU

noncomputable section
abbrev MapBooleanTarget := (Fin 1 → Bool) → ZMod 2
def mapTargetX : MapBooleanTarget := fun a => if a 0 then 1 else 0
 theorem map_target_char_two (z : MapBooleanTarget) : z + z = 0 := by
  funext a
  calc z a + z a = (2 : ZMod 2) * z a := by ring
    _ = 0 := by
      have h2 : (2 : ZMod 2) = 0 := by decide
      calc
        (2 : ZMod 2) * z a = 0 * z a := by rw [h2]
        _ = 0 := zero_mul _
 theorem mapTargetX_idempotent : mapTargetX * mapTargetX = mapTargetX := by
  funext a; cases h : a 0 <;> simp [mapTargetX, h]

def mapP7 (a b c : Fin 7) : MvPolynomial (Fin 7) (ZMod 2) :=
  MvPolynomial.C 1 + MvPolynomial.X a + MvPolynomial.X b + MvPolynomial.X c +
    MvPolynomial.X a * MvPolynomial.X b + MvPolynomial.X b * MvPolynomial.X c +
    MvPolynomial.X a * MvPolynomial.X c

def mapG7 : Fin 7 → MapBooleanTarget
  | 0 => mapTargetX | 1 => mapTargetX | 2 => mapTargetX | 3 => 1 + mapTargetX
  | 4 => mapTargetX | 5 => 1 + mapTargetX | 6 => 1 + mapTargetX

def mapF7 : MvPolynomial (Fin 7) (ZMod 2) →+* MapBooleanTarget :=
  MvPolynomial.eval₂Hom (algebraMap (ZMod 2) MapBooleanTarget) mapG7

def mapPfGens : Fin 6 → MvPolynomial (Fin 7) (ZMod 2)
  | 0 => mapP7 0 3 4 | 1 => mapP7 0 5 6 | 2 => mapP7 1 3 5
  | 3 => mapP7 1 4 6 | 4 => mapP7 2 3 6 | 5 => mapP7 2 4 5

theorem punctured_fano_polynomial_generator_map_zero : ∀ i : Fin 6, mapF7 (mapPfGens i) = 0 := by
  have h := groupAU_thm3_punctured_fano_ring_substitution map_target_char_two mapTargetX mapTargetX_idempotent
  intro i
  fin_cases i
  · simpa [mapF7, mapPfGens, mapP7, mapG7] using h.1
  · simpa [mapF7, mapPfGens, mapP7, mapG7] using h.2.1
  · simpa [mapF7, mapPfGens, mapP7, mapG7] using h.2.1
  · simpa [mapF7, mapPfGens, mapP7, mapG7] using h.2.2
  · simpa [mapF7, mapPfGens, mapP7, mapG7] using h.2.1
  · simpa [mapF7, mapPfGens, mapP7, mapG7] using h.2.2



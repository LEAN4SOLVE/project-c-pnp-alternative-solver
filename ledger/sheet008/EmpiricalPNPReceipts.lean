import Init

set_option maxRecDepth 10000

theorem rust_receipt1_primorial_p15_fits_in_u64 :
    (614889782588491410 : Nat) = 2*3*5*7*11*13*17*19*23*29*31*37*41*43*47 ∧ 614889782588491410 < (2:Nat)^64 := by decide

theorem rust_receipt2_manders_adleman_diophantine_witness_verified :
    (19 : Nat)*137^2+2310*421=1329121 ∧ 2310 ∣ (1329121-19*137^2 : Nat) := by decide

def rust_witness_n16 (i : Fin 16) : Bool := (26475 : Nat).testBit i.val

theorem rust_receipt3_n16_critical_3sat_68_clauses_kernel_verified :
    (((rust_witness_n16 1 == true) || (rust_witness_n16 2 == false) || (rust_witness_n16 13 == false)) &&
    ((rust_witness_n16 15 == true) || (rust_witness_n16 10 == false) || (rust_witness_n16 7 == false)) &&
    ((rust_witness_n16 3 == false) || (rust_witness_n16 4 == false) || (rust_witness_n16 5 == true)) &&
    ((rust_witness_n16 5 == true) || (rust_witness_n16 4 == true) || (rust_witness_n16 8 == true)) &&
    ((rust_witness_n16 9 == true) || (rust_witness_n16 14 == false) || (rust_witness_n16 11 == true)) &&
    ((rust_witness_n16 12 == false) || (rust_witness_n16 14 == false) || (rust_witness_n16 13 == true)) &&
    ((rust_witness_n16 5 == true) || (rust_witness_n16 2 == true) || (rust_witness_n16 6 == false)) &&
    ((rust_witness_n16 14 == true) || (rust_witness_n16 12 == false) || (rust_witness_n16 11 == true)) &&
    ((rust_witness_n16 6 == true) || (rust_witness_n16 8 == true) || (rust_witness_n16 2 == false)) &&
    ((rust_witness_n16 14 == false) || (rust_witness_n16 4 == false) || (rust_witness_n16 5 == true)) &&
    ((rust_witness_n16 7 == false) || (rust_witness_n16 0 == true) || (rust_witness_n16 14 == true)) &&
    ((rust_witness_n16 8 == true) || (rust_witness_n16 13 == true) || (rust_witness_n16 1 == true)) &&
    ((rust_witness_n16 2 == false) || (rust_witness_n16 3 == true) || (rust_witness_n16 1 == false)) &&
    ((rust_witness_n16 14 == true) || (rust_witness_n16 7 == false) || (rust_witness_n16 1 == false)) &&
    ((rust_witness_n16 8 == false) || (rust_witness_n16 12 == true) || (rust_witness_n16 11 == false)) &&
    ((rust_witness_n16 9 == false) || (rust_witness_n16 4 == false) || (rust_witness_n16 2 == true)) &&
    ((rust_witness_n16 4 == false) || (rust_witness_n16 2 == false) || (rust_witness_n16 13 == true)) &&
    ((rust_witness_n16 11 == false) || (rust_witness_n16 14 == true) || (rust_witness_n16 3 == true)) &&
    ((rust_witness_n16 9 == false) || (rust_witness_n16 15 == false) || (rust_witness_n16 6 == false)) &&
    ((rust_witness_n16 5 == true) || (rust_witness_n16 1 == true) || (rust_witness_n16 7 == false)) &&
    ((rust_witness_n16 0 == true) || (rust_witness_n16 7 == false) || (rust_witness_n16 9 == true)) &&
    ((rust_witness_n16 14 == true) || (rust_witness_n16 6 == true) || (rust_witness_n16 9 == true)) &&
    ((rust_witness_n16 4 == false) || (rust_witness_n16 1 == false) || (rust_witness_n16 14 == true)) &&
    ((rust_witness_n16 0 == true) || (rust_witness_n16 5 == true) || (rust_witness_n16 8 == false)) &&
    ((rust_witness_n16 11 == true) || (rust_witness_n16 15 == false) || (rust_witness_n16 0 == false)) &&
    ((rust_witness_n16 2 == false) || (rust_witness_n16 9 == false) || (rust_witness_n16 3 == false)) &&
    ((rust_witness_n16 14 == false) || (rust_witness_n16 15 == false) || (rust_witness_n16 2 == false)) &&
    ((rust_witness_n16 9 == false) || (rust_witness_n16 6 == true) || (rust_witness_n16 8 == true)) &&
    ((rust_witness_n16 7 == true) || (rust_witness_n16 2 == false) || (rust_witness_n16 1 == false)) &&
    ((rust_witness_n16 6 == true) || (rust_witness_n16 10 == false) || (rust_witness_n16 5 == false)) &&
    ((rust_witness_n16 8 == true) || (rust_witness_n16 14 == true) || (rust_witness_n16 9 == false)) &&
    ((rust_witness_n16 3 == false) || (rust_witness_n16 8 == false) || (rust_witness_n16 15 == false)) &&
    ((rust_witness_n16 9 == false) || (rust_witness_n16 5 == true) || (rust_witness_n16 11 == true)) &&
    ((rust_witness_n16 2 == true) || (rust_witness_n16 9 == true) || (rust_witness_n16 6 == false)) &&
    ((rust_witness_n16 6 == false) || (rust_witness_n16 7 == false) || (rust_witness_n16 5 == false)) &&
    ((rust_witness_n16 13 == false) || (rust_witness_n16 1 == true) || (rust_witness_n16 0 == true)) &&
    ((rust_witness_n16 3 == true) || (rust_witness_n16 0 == false) || (rust_witness_n16 5 == false)) &&
    ((rust_witness_n16 14 == false) || (rust_witness_n16 5 == false) || (rust_witness_n16 0 == true)) &&
    ((rust_witness_n16 1 == true) || (rust_witness_n16 10 == true) || (rust_witness_n16 3 == true)) &&
    ((rust_witness_n16 6 == false) || (rust_witness_n16 8 == false) || (rust_witness_n16 2 == false)) &&
    ((rust_witness_n16 13 == true) || (rust_witness_n16 3 == true) || (rust_witness_n16 14 == true)) &&
    ((rust_witness_n16 1 == true) || (rust_witness_n16 6 == true) || (rust_witness_n16 2 == true)) &&
    ((rust_witness_n16 0 == false) || (rust_witness_n16 13 == false) || (rust_witness_n16 4 == false)) &&
    ((rust_witness_n16 0 == true) || (rust_witness_n16 5 == true) || (rust_witness_n16 15 == true)) &&
    ((rust_witness_n16 11 == true) || (rust_witness_n16 7 == true) || (rust_witness_n16 5 == true)) &&
    ((rust_witness_n16 6 == true) || (rust_witness_n16 0 == true) || (rust_witness_n16 14 == true)) &&
    ((rust_witness_n16 8 == true) || (rust_witness_n16 2 == true) || (rust_witness_n16 3 == true)) &&
    ((rust_witness_n16 6 == false) || (rust_witness_n16 9 == true) || (rust_witness_n16 14 == true)) &&
    ((rust_witness_n16 5 == true) || (rust_witness_n16 10 == true) || (rust_witness_n16 7 == false)) &&
    ((rust_witness_n16 8 == true) || (rust_witness_n16 11 == true) || (rust_witness_n16 2 == true)) &&
    ((rust_witness_n16 9 == true) || (rust_witness_n16 11 == true) || (rust_witness_n16 12 == true)) &&
    ((rust_witness_n16 15 == false) || (rust_witness_n16 14 == false) || (rust_witness_n16 9 == false)) &&
    ((rust_witness_n16 5 == true) || (rust_witness_n16 0 == false) || (rust_witness_n16 7 == true)) &&
    ((rust_witness_n16 8 == false) || (rust_witness_n16 13 == true) || (rust_witness_n16 5 == false)) &&
    ((rust_witness_n16 10 == true) || (rust_witness_n16 3 == true) || (rust_witness_n16 7 == true)) &&
    ((rust_witness_n16 10 == true) || (rust_witness_n16 0 == true) || (rust_witness_n16 4 == false)) &&
    ((rust_witness_n16 0 == false) || (rust_witness_n16 13 == true) || (rust_witness_n16 3 == true)) &&
    ((rust_witness_n16 10 == false) || (rust_witness_n16 13 == true) || (rust_witness_n16 6 == true)) &&
    ((rust_witness_n16 6 == false) || (rust_witness_n16 15 == false) || (rust_witness_n16 2 == true)) &&
    ((rust_witness_n16 0 == true) || (rust_witness_n16 4 == false) || (rust_witness_n16 11 == true)) &&
    ((rust_witness_n16 3 == true) || (rust_witness_n16 0 == false) || (rust_witness_n16 8 == true)) &&
    ((rust_witness_n16 15 == false) || (rust_witness_n16 10 == false) || (rust_witness_n16 6 == true)) &&
    ((rust_witness_n16 15 == false) || (rust_witness_n16 2 == true) || (rust_witness_n16 13 == false)) &&
    ((rust_witness_n16 14 == false) || (rust_witness_n16 0 == true) || (rust_witness_n16 12 == false)) &&
    ((rust_witness_n16 5 == false) || (rust_witness_n16 15 == false) || (rust_witness_n16 10 == true)) &&
    ((rust_witness_n16 14 == false) || (rust_witness_n16 15 == false) || (rust_witness_n16 8 == false)) &&
    ((rust_witness_n16 1 == true) || (rust_witness_n16 6 == true) || (rust_witness_n16 0 == true)) &&
    ((rust_witness_n16 15 == false) || (rust_witness_n16 9 == true) || (rust_witness_n16 3 == true))) = true := by decide +kernel

theorem rust_receipt4_n16_supplied_xors_verified :
    ((rust_witness_n16 0 ^^ rust_witness_n16 1 == false) &&
    (rust_witness_n16 3 ^^ rust_witness_n16 4 == true) &&
    (rust_witness_n16 6 ^^ rust_witness_n16 7 == true) &&
    (rust_witness_n16 9 ^^ rust_witness_n16 10 == false) &&
    (rust_witness_n16 12 ^^ rust_witness_n16 13 == true)) = true := by decide +kernel
#print axioms rust_receipt1_primorial_p15_fits_in_u64
#print axioms rust_receipt2_manders_adleman_diophantine_witness_verified
#print axioms rust_receipt3_n16_critical_3sat_68_clauses_kernel_verified
#print axioms rust_receipt4_n16_supplied_xors_verified

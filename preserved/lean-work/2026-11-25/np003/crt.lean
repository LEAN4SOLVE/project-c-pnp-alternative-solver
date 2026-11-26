/-- Fifteen independently addressable residues in one unsigned 64-bit word. -/
def np003Prime : Fin 15 → ℕ := ![2,3,5,7,11,13,17,19,23,29,31,37,41,43,47]
def np003Modulus : ℕ := 614889782588491410
def np003Selector : Fin 15 → ℕ := ![307444891294245705,204963260862830470,368933869553094846,175682795025283260,503091640299674790,236496070226342850,108509961633263190,64725240272472780,294077722107539370,21203095951327290,277692159878673540,332372855453238600,59989247081804040,171597148629346440,562558737261811290]

theorem np003_crt_table : ∀ i j : Fin 15,
    np003Selector j % np003Prime i = (if j = i then 1 else 0) := by decide +kernel

theorem np003_crt_moduli : ∀ i : Fin 15, np003Prime i ∣ np003Modulus ∧ 1 < np003Prime i := by
  decide +kernel

def np003Pack (bits : Fin 15 → Bool) : ℕ :=
  (∑ j, if bits j then np003Selector j else 0) % np003Modulus

theorem np003_crt_word (bits : Fin 15 → Bool) : np003Pack bits < 2^64 :=
  lt_trans (Nat.mod_lt _ (by decide : 0 < np003Modulus)) (by decide)

theorem np003_crt_decode (bits : Fin 15 → Bool) (i : Fin 15) :
    np003Pack bits % np003Prime i = (bits i).toNat := by
  let f : Fin 15 → ℕ := fun j => if bits j then np003Selector j else 0
  have h : (∑ j, f j) ≡ f i [MOD np003Prime i] :=
    Nat.sum_modEq_single (by simp) (by
      intro j _ hj
      change f j % np003Prime i = 0 % np003Prime i
      cases hjb : bits j <;> simp [f, hjb, np003_crt_table, hj])
  have proj : ∀ z : ℕ, z % np003Modulus % np003Prime i = z % np003Prime i :=
    fun z => Nat.mod_mod_of_dvd z (np003_crt_moduli i).1
  change (∑ j, f j) % np003Modulus % np003Prime i = _
  rw [proj, show (∑ j, f j) % np003Prime i = f i % np003Prime i from h]
  cases hb : bits i <;> simp [f, hb, np003_crt_table]

/-- Multiply three packed literal-falsity words modulo the joint modulus.
One residue gives the violated-clause bit for that particular assignment. -/
theorem np003_crt_clause (a b c : Fin 15 → Bool) (i : Fin 15) :
    ((np003Pack a * np003Pack b * np003Pack c) % np003Modulus) % np003Prime i =
      (a i && b i && c i).toNat := by
  rw [Nat.mod_mod_of_dvd _ (np003_crt_moduli i).1]
  have conv (bits : Fin 15 → Bool) : np003Pack bits ≡ (bits i).toNat [MOD np003Prime i] := by
    change _ = _ % _
    rw [np003_crt_decode, Nat.mod_eq_of_lt (by cases h : bits i <;> simp [Bool.toNat] <;> have := (np003_crt_moduli i).2 <;> omega)]
  have he := ((conv a).mul (conv b)).mul (conv c)
  change _ % np003Prime i = _ % np003Prime i at he
  rw [he]
  have hi := (np003_crt_moduli i).2
  cases ha : a i <;> cases hb : b i <;> cases hc : c i <;> simp [Nat.mod_eq_of_lt hi]


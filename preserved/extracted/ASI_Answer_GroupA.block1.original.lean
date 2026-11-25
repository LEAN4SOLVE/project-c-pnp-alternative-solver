  structure PolynomiallyBoundedPhysicalSystem (Problem : ℕ → Type) where
    c_space : ℕ
    c_time : ℕ
    c_precision : ℕ
    active_components : ∀ N, Problem N → ℕ
    settling_ticks : ∀ N, Problem N → ℕ
    bits_per_component : ∀ N, Problem N → ℕ
    h_space_poly : ∀ N (P : Problem N), active_components N P ≤ N ^ c_space
    h_time_poly : ∀ N (P : Problem N), settling_ticks N P ≤ N ^ c_time
    h_snr_poly : ∀ N (P : Problem N), bits_per_component N P ≤ N ^ c_precision

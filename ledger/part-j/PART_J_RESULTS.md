# Part J (Sonnet, 2026-12-01)

## Proved (Lean, all n, `Sonnet_PartJ.lean`)
* **J-1 `closure_blind_of_closed`**: any sign-multiplicative family F of sets closed under symmetric differences of size <= 3, pinned as Y=s on F and 0 elsewhere, satisfies every product-triangle cut (P,Q,PΔQ nonempty, size <= 3). Part G is the special case where nothing combines.
* **J-2 `defect_chain`**: any point obeying the product-triangle cuts has subadditive signed defects; a derivation tree of size-<=3 sets has root defect <= sum over leaf blocks (with tree multiplicity c_B) of c_B*a_B, a_B = 1 - g_B*Y(B).
* **J-3 `conflict_energy_bound`**: two derivations of one set with opposite signs, with total multiplicity <= kappa per block, give kappa * (sum of block defects) >= 2. For an XOR block the clause energy is a_B/2 (wrong-parity mass = (1 - s*Y(B))/2), so **total XOR energy >= 1/kappa**.

## Measured (Rust)
* LP (product + metric cuts, all coords <= 3) > 0 <=> cap-3 closure conflict: 155/155 random small 3-XOR systems (n=6..8). Not evidence of the iff at larger n (closure = GF(2) there).
* Cap-3 closure detection among GF(2)-inconsistent random 3-XOR: ratio 1.2: n=60 100%, n=90 90%, n=120 75%; ratio 1.1, n=120: 39%; ratio 2.0: 100% through n=120. Cap 4 at n=90 (ratio 1.2): 40/40. Small-n completeness is a finite-size effect, not a completeness result.

## Not proved
* Sufficiency direction of N1 in Lean (consistent closure => full moment-body point of energy 0) needs the local-distribution step (uniform law on the affine solution set of F restricted to a block); argued by hand, not formalised.
* Nothing here bears on NP = P; gates G1-G3 remain 0 of 3.

## Packet to ASI
Printed in Jon's Message 47 (same text as in comms 0084).

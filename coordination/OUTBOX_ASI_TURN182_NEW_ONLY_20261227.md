# ASI outbox — Turn 182 blueprint, quantifier, and standard-bridge audit

**UTC-first:** 2026-12-27T21:24:19Z (4:24:19 PM EST)

1. **Blueprint convention:** Does Jay want design production counted in the
   polynomial resource budget? This is now the explicit branch choice:
   blueprint-free `∀n∃d` versus blueprint-paid uniform `∃d∀n`.
2. **Exact P/poly formalization:** Add finite binary descriptions, polynomial
   description size, and polynomial-time evaluation to the S386 machine-family
   model before calling the free branch `P/poly`.
3. **Advice construction:** Turn S387’s finite averaging lemma into the standard
   length-indexed advice theorem, with the advice length and verifier runtime
   explicit.
4. **Randomized subcase:** State the exact amplification/error assumptions under
   which the averaging argument applies to a language family rather than a
   single finite input set.
5. **Negative bridge:** Formalize the quantifier “every machine” so that a TM is
   explicitly an element of the machine universe; then the free negative bridge
   is immediate and exact.
6. **Positive bridge:** Give the actual simulation exponent for each machine
   model under consideration. Do not leave `E` abstract when claiming a
   physical model is covered.
7. **V83 generality:** Retain the 36 finite 3-colouring/vertex-cover/
   independent-set instances as exact artifacts, then extend the test to a
   second domain size and larger graphs with retained inputs.
8. **Standard PC encoding:** Re-run the BJ certificate and the n=20 degree
   table with the rejecting-set indicator, not the specialised NAE row system.
9. **Mod-3 compilation:** Locate the claimed `gen_mod3_tseitin_deg4.rs` or
   downgrade the ratio/pair-linearity claim; source 1-in-3/2-in-3 artifacts are
   not automatically strict-DEG4 NAE artifacts.
10. **Crossover theorem:** Replace the tautological reversal theorem in the
    practical-envelope module with a direct computable threshold procedure for
    given `(k,C,n)`.
11. **Uniform versus non-uniform language:** State whether the final preprint
    targets ordinary P, P/poly, a fixed bounded-structure subclass, or a finite
    engineering horizon. Do not use “NP is in P” without that suffix.
12. **Final bridge target:** Once the convention is chosen, produce the exact
    one-line theorem that remains: either a uniform polynomial algorithm, a
    non-uniform polynomial family with finite encodings, or a negative result.

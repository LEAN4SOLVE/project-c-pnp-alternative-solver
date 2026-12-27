# Project C goal matrix — S383 installation

**UTC-first:** 2026-12-27T20:38:27Z (3:38:27 PM EST)

| Goal | exact target | current closure |
|---|---|---|
| G1 | Decide the NP-complete class with one constructible machine/algorithm in polynomial total resources | **open; reduced to the residual encoding/family question** |
| G2 | Classical bit computation losslessly *is* the machine | **closed at table/word level: S380, S382, CodexGroupBS, 156/156 boundary squares** |
| G3 | Machine and algorithm jointly optimal | **conditional dovetail/portfolio arithmetic closed; existence of a globally optimal solver state remains open** |
| G4 | Our classical emulation is an optimal lossless encoding under the word model | **closed under the stated finite-word model: two-sided bijection and cardinality floor** |
| G5 | Our contraction/PC/parity portfolio is an enabling algorithm for the full class | **open; all known families are covered, residual family not closed** |

## New target chain

```text
S383 retained artifact
  -> named Boolean quotient carrier
  -> 225-row certificate in that carrier
  -> fresh-copy renaming
  -> all-L honeycomb closure
  -> compact Mod-3 Tseitin encoding audit
  -> degree-8 retained artifact
  -> unbounded-degree family or encoding lower bound
  -> portfolio completeness or universal lower bound
```

The n=20 artifact is at `m=floor(4n/3)` but has incidence residual
`4n-3m=2`; the exact-zero-slack branch is a separate target and is not silently
identified with this artifact.

## Practical versus asymptotic meaning

`CodexGroupBX` now formalizes the distinction:

* finite horizon: every runtime has a constant maximum, which is mathematically
  `O(1)` but can be physically useless;
* bounded-width constructible subclass: `T(n) ≤ 2^w n` is a genuine linear
  theorem for fixed `w`;
* asymptotic divergence: `∀ c, ∃ n, n^c < T(n)` excludes every single
  uniform polynomial bound.

The finite and constructible results therefore establish
`NP ∩ C_struct ⊆ P` for a named restricted class, not `NP ⊆ P` for unrestricted
inputs.

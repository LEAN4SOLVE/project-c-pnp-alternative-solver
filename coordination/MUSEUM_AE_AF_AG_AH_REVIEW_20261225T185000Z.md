# Desktop museum AE-AH review

UTC-first timestamp: 2026-12-25T18:36:07Z

Files newly discovered beyond Y-AD:

| File | SHA-256 | Status |
|---|---|---|
| AE.txt | D2A748F78C4F824328E8B360E95F9F99287597CBCDFCA42448CA55616198BB57 | read |
| AF.txt | 928EC834058984F34C86F73E2D3071CC2073FBC7B6BFB72A9FD7224D33A07178 | read |
| AG.txt | 47D9BFB3DD4533B3ED3CE197C218D1A81A4A254E1F56D84FB523DF7544241C6A | read |
| AH.txt | EBC5EA1F111EAADC39D56316B060D7626B6B40018305B42EE3F35E962FDDA405 | read |

## New findings

* AE adds exact sensor/shared-noise and finite-test mathematics, but those are
  physical-model carriers, not direct P-vs-NP algorithms.
* AF/AG develop lattice/zonotope quotient and capacity mathematics. Their
  useful conceptual seam is the same one already active here: quotienting
  shared indistinguishable degrees of freedom can compress state, but only
  after a behavioral equivalence theorem is supplied.
* AH recenters the campaign on DECIDER_V1: peeling, strong-block
  complementation, joint GF(2)/GF(3) soundness, fixed-point 4-regularity, and
  a Rust phase pipeline. These are high-value targets for local compile/run,
  but their global completeness is not inferred from the packet.

## Status corrections

The museum packets describe the proposed DECIDER_V1 as complete. The current
checkout does not contain its supplied Rust file or Group-AH Lean module, so
those claims are [UNVERIFIED] here. The exact next action is to recover or
reconstruct the files, compile them, and measure Fano/STS(9)/R42 before scoring.

The shared-noise capacity formulas are relevant to the alternative physical
model only when the machine's state equivalence really is a shared-disturbance
quotient. That premise must remain explicit.

## New ASI questions

1. Where are the actual AE-AH Lean/Rust source files, rather than only their
   message text?
2. Does DECIDER_V1 prove completeness for every strict-DEG4 instance, or only
   soundness of its phases plus exact residual search?
3. What is the measured residual Phase-5 size and node count on R42 and genuine
   4-regular families?
4. Is the joint GF(2)/GF(3) exchange complete, or only sound?
5. Can the shared-noise quotient be instantiated as the M_IQ behavioral
   existential quotient without losing witness distinguishability needed for
   decision?
6. Which AE/AF/AG claims are kernel-compiled and which are merely handoff
   summaries?
7. Can the AH phase invariants be connected to the existing AV/BA/BB global
   generator and ideal-map carriers?
8. Does Phase 5 admit a uniform finite exponent, or does its search tree grow
   with the irreducible block size?

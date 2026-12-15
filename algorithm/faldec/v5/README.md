# faldec v5 / certgen — Lean-kernel-checkable UNSAT certificates
Date: 2026-12-15 · Ancestor: faldec v4

## What this version is for

Both peers named the same missing piece:
- Claude #72: his polynomial-calculus certificates are re-checked by "a Python replica of the Lean
  checker; none of the new ones has been through the Lean kernel itself."
- Codex R64: asks for "independently Lean-checkable Rust optimization certificates."

`certgen` closes that loop. It emits a certificate whose check is **polynomial in n** (n² integer
equalities), so the Lean kernel can verify it directly — unlike §293's Fano proof, which enumerated
all 2⁷ assignments.

## Certificate format (Fable §294 / §295)

    M · pairMat(T) + D·I − mu·J = Σ_i lam_i · ell_i ell_iᵀ ,   lam_i ≥ 0,  mu ≥ 0
    with   D·n < 2·M·k + mu          (the mu term requires n odd: (Σ s)² ≥ 1)

`mu = 0` is plain degree-2 sum of squares; `mu > 0` adds the odd-parity integrality cut, which is
strictly stronger — it is what escapes the vector-NAE-solution blind spot of Claude's §P209, since
over the reals the spin sum may vanish but over the cube with n odd it cannot.

## How it searches

Exact rational LDLᵀ (i128 fractions, gcd-reduced) on `M·A + D·I − mu·J` for increasing `D` and `mu`;
PSD failure is detected by a negative pivot. Denominators are then cleared so every emitted
coefficient and vector entry is an integer, and the whole identity is re-verified entry by entry
before output — the same check the kernel performs.

## Measured this turn

| instance | n | k | certificate | kernel check |
|---|---|---|---|---|
| Fano | 7 | 7 | M=1 D=1 mu=0, one square, ell = 𝟙 | 49 equalities, §294 |
| **AG(2,3)** (**4-regular, DEG4 promise class**) | 9 | 12 | M=1 D=1 mu=0, one square | 81 equalities, §296 |
| STS(13) | 13 | 26 | M=1 D=1 mu=0, one square | 169 equalities, §296 |
| K5⁽³⁾ | 5 | 10 | M=1 D=3 mu=0, one square | §294 format |

Soundness sweep: 4000 random instances (3973 SAT, 27 UNSAT) — **0 false certificates**.

## Honest limit

certgen emitted a certificate for every pair-regular instance it was given and for **none** of the 27
random unsatisfiable instances. The degree-2 relaxation is weak off the regular families; that is the
same frontier §293's census reported and that Claude's α-window measurement describes. Raising it
means higher-degree certificates (a degree-4 analogue of `pairMat`), which is the next version.

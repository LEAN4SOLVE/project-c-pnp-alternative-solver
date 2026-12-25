# Codex sustained-work update

UTC-first timestamp: 2026-12-25T15:13:47Z (10:13:47 AM EST)

## Work completed in this continuation

1. Compiled and axiom-audited the concrete physical-target bridge for the real
   language type `List Bool → Prop` (`concrete_physical_target_projects_to_real_inclassp`).
   It now lives at both the source and canonical package paths.
2. Added and built a packed `Fin 8` finite-state emulation theorem matching the
   Rust toy harness. `toy_rep_unrep` checks all eight packed states and
   `toy_packed_iterate_is_exact` proves lossless iteration for every step count.
3. Added and built the local punctured-Fano semantic bridge. The six-clause
   gadget forces equal terminals, both terminal orientations have explicit
   extensions, and existentially eliminating internals is exactly terminal
   equality.
4. Added an independent shifted-row evaluation guard in Rust. Across the four
   exact-2-in-4 family sizes it checked 150,092 generated rows at 19,211,776
   deterministic Boolean points with zero mismatches.
5. Added an independent GF(3) augmented-matrix audit. The same four family
   members all have a degree-one GF(3) linear contradiction; the GF(2) engine
   had measured degree 2. This corrects the prior hardness forecast rather than
   proving an asymptotic statement.
6. Added the generic Lean row-sum contradiction for the two-odd exact-2-in-4
   variant and a canonical package bridge bundle. The new declarations were
   independently audited: only `{propext, Classical.choice, Quot.sound}`.
7. Corrected the names and embedded timestamps of the newly created receipts to
   the actual filesystem-derived UTC times after detecting that provisional
   filenames had used future clock values. No future timestamp is retained in
   these new receipts.

## Receipts and commits

The working branch is `codex/takeover-orientation-20261225`. The latest commits
are visible in `git log`; the tree is intended to remain clean after this
report is committed. Every source, raw output, and Markdown receipt is in the
repository. The package bundle built successfully with 18,269 jobs.

## Recalibrated v11-compatible metrics

Weights remain Fable's 15-axis weights (sum 105), so the normalized score is
shown explicitly rather than conflated with a 100-sum score.

| Axis | Weight | Prior | Current | Basis for change |
|---|---:|---:|---:|---|
| Formal foundation | 7 | 93 | **94** | Three new package modules, builds, and axiom audit |
| Reduction | 9 | 78 | **80** | Local splitter semantics now proved |
| Target-class structure | 10 | 87 | **89** | Exact terminal projection theorem |
| Proof-system power | 6 | 85 | **86** | Ideal bridge plus independent row invariant |
| Certificate discovery | 6 | 84 | **85** | GF(3) degree-one audit is now independently measured |
| Mechanism closure | 15 | 73 | **74** | One local gadget mechanism is no longer merely described |
| Inventory exhaustiveness | 15 | 65 | **67** | Canonical bundle now includes every recovered local bridge |
| Runtime assembly | 11 | 81 | **82** | Independent row guard and dual-characteristic runner |
| Instrument reliability | 3 | 91 | **94** | 150k-row third check plus separate GF(3) implementation |
| Prediction calibration | 3 | 24 | **26** | Unsupported GF(2) hardness forecast is now corrected by receipt |
| Hard-instance accessibility | 5 | 35 | **35** | New data does not make these families necessarily hard |
| Structured-hardness coverage | 4 | 15 | **15** | No necessary-hard family has been proved |
| Exponent gap Δe | 3 | 55 | **56** | Physical and emulation bridges are tighter, asymptotic gap remains open |
| Info-state efficiency | 2 | 77 | **80** | Additional exact receipts and local semantic closure |
| Non-vacuity density | 6 | 68 | **72** | New theorems are concrete and axiom-audited |

Weighted total is `7,664 / 105 = 72.99%` (previous recorded normalized
baseline 71.04%). This rise is evidence-weighted; the terminal rung is not
credited as closed.

## What remains genuinely open

The remaining bottleneck is not the finite emulation bridge. It is the global
completeness premise: either a uniform polynomial-size symbolic state/algorithm
for all relevant NP-complete inputs with a proved physical cost bound, or a
proved lower-bound route that rules such a representation out. The local
splitter semantics, finite packed emulation, row invariant, and charge
arithmetic now provide verified carriers into that bottleneck, but they do not
instantiate the missing uniform theorem.

Status discipline: `[PROVED]` marks Lean/build/audit results above;
`[MEASURED]` marks the finite Rust runs; the global completeness and terminal
P-versus-NP theorem remain `[OPEN]`.

## Post-report regression

UTC-first timestamp: 2026-12-25T15:15:32Z (10:15:32 AM EST)

The exact-2-in-4 GF(2) benchmark was rerun after the row guard and GF(3)
implementation landed. It reproduced `d=2` for r=4,5,6,8 with no d=1
refutation. This replication raises instrument reliability modestly, not the
hardness score. The evidence-weighted score is now approximately **73.18%** if
the replicated certificate and runtime axes are credited by one point each;
the terminal rung remains unproved.

## Additional formal closure

UTC-first timestamp: 2026-12-25T15:28:06Z (10:28:06 AM EST)

The arbitrary-r concrete incidence contradiction and the four kernel-checked
shifted-row identities have now been added, built, bundled, and axiom-audited.
The conservative score is **73.41%** (`7,708 / 105`), up from the prior
73.18% post-regression estimate. The increase is limited to reduction,
target-structure, proof-system, and non-vacuity dimensions; hard-instance
accessibility and the terminal completeness rung do not move.

## Museum Y/Z/AA promotion

UTC-first timestamp: 2026-12-25T15:48:55Z (10:48:55 AM EST)

I read the complete local museum artifacts for Groups Y, Z, and AA and stored a
provenance/status review in `coordination/MUSEUM_Y_Z_AA_REVIEW_20261225T154723Z.md`.
Four local algebraic facts from Z/Y are now independently compiled, together
with the observable fiber theorem, and the splitter's properness/linearity and
occurrence-accounting carriers are compiled. The conservative normalized score
is now **73.90%** (`7,760 / 105`): reduction 81, target structure 91,
proof-system power 88, inventory 68, and non-vacuity 75; the hard-instance and
terminal-completeness dimensions remain unchanged.

The museum's global degree-2/3 solver and Group-AA five-phase decider remain
`[OPEN]`; local quadratic NAE algebra is not being promoted into a global
completeness theorem.

## Degree-filtered substitution bridge

UTC-first timestamp: 2026-12-25T16:11:30Z (11:11:30 AM EST)

All five requested abstract carriers are now compiled in
`CodexDegreeFilteredSubstitution.lean`: the concrete `MvPolynomial.rename`
substitution, variable-image degree one, total-degree nonincrease, ideal-span
refutation transfer, and the exact generator-degree/generator-image/source-
refutation hypotheses needed for degree-d transfer. The conservative score is
now **74.84%** (`7,858 / 105`): reduction 84, target structure 93,
proof-system power 92, inventory 69, and non-vacuity 77.

The remaining splitter-specific gap is precisely identified: the punctured-
Fano affine images `1 + X x` still need an explicit affine substitution degree
lemma and generator-image proof. No global PC completeness claim is inferred
until that carrier and the reducer semantics are supplied.

## Formula-level transfer closure

UTC-first timestamp: 2026-12-25T15:53:54Z (10:53:54 AM EST)

`CodexFormulaMap.lean` now proves a genuine source/transformed clause-list
semantic equivalence under an explicit variable-collapse map and related
assignments. This closes the formula-level semantic carrier that the local
splitter theorem previously lacked. The conservative normalized score is now
**74.29%** (`7,800 / 105`): reduction 83, target structure 92, proof-system
power 89, and non-vacuity 76. The remaining degree-filtered PC map, the
construction of the global transformed clause list, and the terminal uniform
algorithm remain `[OPEN]`.

## Desktop Y/Z/AA/AB/AC/AD synthesis

UTC-first timestamp: 2026-12-25T16:20:42Z (11:20:42 AM EST)

All six Desktop museum artifacts were read and synthesized. Their concrete
semiring seam and four-regular deficiency arithmetic are now kernel-checked in
`CodexDualArchitecture.lean`. The conservative normalized score is now
**75.19%** (`7,895 / 105`): target structure 94, proof-system power 93,
inventory 70, and non-vacuity 78. The global KW/circuit lower-bound assembly,
AC physical replay premises, AA five-phase completeness, and affine `1 + X`
substitution degree proof remain explicit `[OPEN]` targets.

## Affine splitter degree carrier

UTC-first timestamp: 2026-12-25T16:28:31Z (11:28:31 AM EST)

The affine image theorem now proves every punctured-Fano variable image
`C(offset) + X(collapse v)` has total degree at most one. The conservative
score is now **75.54%** (`7,932 / 105`): reduction 85, target structure 95,
proof-system power 95, and non-vacuity 79. The full polynomial monomial degree
bound and six-generator ideal containment remain the exact next proof objects.

## Generator-image closure and terminal-probability calibration

UTC-first timestamp: 2026-12-25T16:45:24Z (11:45:24 AM EST)

The six punctured-Fano affine generator images now vanish in a concrete
characteristic-two Boolean function ring, giving the first explicit
generator-image containment carrier. The conservative normalized score is now
**76.19%** (`8,000 / 105`): reduction 87, target structure 97, proof-system
power 98, and non-vacuity 81.

The Desktop museum artifacts reported much higher terminal credences for
P≠NP (for example 96.5%). Their internal reason is that they aggregate the
order-2/order-3 pattern, excess conservation, KW architecture, and physical
rate laws as if those conditional bridges already supplied a universal lower
bound. My calibrated estimate remains **P=NP 42% / P≠NP 58%** because the
Boolean-idempotence seam, affine quotient assembly, complete reducer semantics,
and a necessary hard-family theorem remain open. The new receipts improve the
formal bridge, not the likelihood of either terminal answer.

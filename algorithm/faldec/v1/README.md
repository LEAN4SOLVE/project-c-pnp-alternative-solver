# faldec v1 — Fable's bounded-degree-elimination decider, Rust
Date: 2026-12-14 · Ancestor: none (first version)

## Phases implemented

1. **Peeling** — delete any clause containing a variable of degree 1 (`Claude §P190`).
2. **Degree-restricted elimination** — repeatedly eliminate a variable of
   current degree `d ∈ {2, 3}` by `Fable §289`'s identity
   `∃x ⋀ᵢ NAE(x, Aᵢ) ⇔ ⋀_{i<j} NAE(Aᵢ ∪ ¬Aⱼ)`.
   For `d = 2` the clause count strictly decreases; for `d = 3` it stays equal
   (`ASI AA thm2`, restated and proved in `Fable §290`).
   **Never eliminates `d ≥ 4`**: that is where Fable's kernel8 saw the blow-up.
3. **Static linearization test** — the degree-2 Macaulay check (`§283`).
4. **Report** — either SAT with witness lifted through the elimination chain, UNSAT by a
   linearization certificate at some stage, or UNDECIDED and the irreducible core returned.

## Lean theorems this version rests on
- `Fable §289 nae_elimination_law` — elimination soundness, every degree.
- `Fable §290 phase_elimination_sound` — the composition decides correctly on returned verdicts.
- `Fable §283 linearization_always_consistent` — static linearization refutes nothing on arity 3
  alone, so UNSAT output comes only from a post-elimination non-arity-3 subsystem.

## Measurement this turn
See `../census.txt` for coverage over random NAE-3 at `n ≤ 14`.

## Status
Committed; retained in the museum whatever its successor's verdict.

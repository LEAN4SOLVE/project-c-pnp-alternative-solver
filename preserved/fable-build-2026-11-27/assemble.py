import re,sys
src=open('/home/claude/001/lean/ProjectC.lean',encoding='utf-8').read()
stamp=sys.argv[1]
i_end=src.index("\nend\n\n/-! # §10  The ledger -/")
head=src[:i_end+len("\nend\n")]
i_audit=src.index("/-! # §11  Axiom audit")
i_log=src.index("/-\n================================================================================\nCHANGE LOG")
audit=src[i_audit:i_log]
log=src[i_log:]
def rep(s,a,b):
    assert a in s, a[:60]
    return s.replace(a,b)
# header
h_old=head[:head.index("import Mathlib")]
h_new='''/-
================================================================================
PROJECT C — CANONICAL LEAN FILE (single file, `sorry`-free)
Source: preserved/ASI_NP_Sheet_001.md  (SHA-256 recorded in ledger/MANIFEST.md)
Toolchain: leanprover/lean4:v4.36.0, Mathlib v4.36.0 (the sheet targeted v4.34.1)
Maintained in turns by Sonnet and Fable.  Declarations added by Fable carry "[Fable]"
in their docstring; everything else in §0–§9 is Sonnet's.

Every one of the 40 CLAIM ids (001–040) of the sheet, every unlabeled assertion,
all 12 sheet theorems, and the Rust deliverable is a MATTER with an entry in
`claimLedger` (§10, near the bottom).  An entry's `lean` field lists Lean
declarations that are checked to EXIST at compile time (double-backtick names).

Rules used throughout (revised by Fable, 2026-11-24, on the project owner's instruction):
  * a matter is only ever marked against (`refuted` / `provedRefined`) when a Lean
    theorem in this file proves the counter-statement; the theorem is named in the entry
    (`claimLedger_no_flag_without_lean_proof` checks this at compile time);
  * anything not yet proved either way is `openMatter` (or the open remainder of a
    `partlyProved` entry) — open means pending, never judged;
  * sheet theorems 1–12 are ported verbatim, except theorem 7's tactic line;
  * logarithms in new statements use `Real.logb` with the base named; `Real.log`
    appears only in the verbatim sheet theorem 8 and inside proofs.

Section order: §0–§9 (Sonnet), §12–§27 (Fable, appended in sequence), then §10 ledger,
§11 axiom audit, and the change log with UTC timestamps at the very bottom.
================================================================================
-/
'''
head=h_new+head[len(h_old):]
# status vocabulary
a=head.index("/-- What kind of statement a ledger entry is. -/"); b=head.index("/-- One ledger row.")
head=head[:a]+'''/-- Status of a MATTER (vocabulary revised by Fable 2026-11-24; replaces Sonnet's 12-value list). -/
inductive ClaimStatus
  | proved            -- the matter, as encoded, is proved in Lean in this file
  | provedRefined     -- the conclusion is proved in a refined form; the literal wording has a Lean counterexample (both named)
  | refuted           -- the opposite of the matter is proved in Lean in this file (theorem named)
  | partlyProved      -- named components are proved in Lean; the remainder is OPEN (pending, not judged)
  | definitionEncoded -- a definition / setting, encoded in Lean; its stated properties proved where named
  | openMatter        -- no Lean proof yet of the matter or of its opposite (pending, not judged)
  | receipt           -- an execution record (compile / run in the container), not a Lean proposition
  deriving DecidableEq, Repr

'''+head[b:]
# docstring refresh (each signed)
head=rep(head,'''/-- Sheet theorem 1 (verbatim).  NOTE: it takes `0 ≤ d_k` as hypotheses, so it does not
    connect `C_m` to `x`, `q`; see `projectC_thm1_genuine_energy_in_unit_interval`. -/''',
'''/-- Sheet theorem 1 (verbatim).  The version deriving `0 ≤ d_k` from `x ∈ [-1,1]`, `q = ±1` is
    `projectC_thm1_genuine_energy_in_unit_interval`. -/''')
head=rep(head,'''/-- Sheet theorem 3 (verbatim).  It proves only the case "satisfied via ANOTHER literal";
    the docstring's second case is NOT proved by it (see `claim018_corrected_force_pushes_outward`). -/''',
'''/-- Sheet theorem 3 (verbatim): the case "satisfied via ANOTHER literal".  The docstring's second
    case is `claim018_corrected_force_pushes_outward`; the whole-system form (all `N`, `M`) is
    `claim019_solution_vertex_force_outward`. -/''')
head=rep(head,'''/-- Sheet theorem 7 — statement verbatim, proof REPAIRED (the sheet's `omega` fails:
    "omega could not prove the goal" on Lean 4.36).  NOTE: this is an accounting identity
    (`64·m·M / 64 = m·M`); it says nothing about hardware speed. -/''',
'''/-- Sheet theorem 7 — statement verbatim; tactic line replaced (on Lean 4.36 `omega` does not close
    the nonlinear goal).  The identity is `64·m·M / 64 = m·M`; lane-exactness of the 64-way pass is
    `claim022_swar_formula_lane_semantics`. -/''')
head=rep(head,'''/-- CLAIM 015 (weakened to what is true and checkable): on the SATISFIABLE formula
    `(x₁ ∨ x₂ ∨ x₃) ∧ (¬x₁ ∨ ¬x₂ ∨ ¬x₃)` the origin of the box has strictly positive energy
    yet the two clauses' forces on `x₁` cancel exactly (a critical, non-solution point — a
    saddle, not a proved local minimum), while a satisfying point `(1,-1,1)` exists. -/''',
'''/-- CLAIM 015 (first form): on the SATISFIABLE formula
    `(x₁ ∨ x₂ ∨ x₃) ∧ (¬x₁ ∨ ¬x₂ ∨ ¬x₃)` the origin of the box has strictly positive energy
    yet the two clauses' forces on `x₁` cancel exactly (a critical, non-solution point), while a
    satisfying point `(1,-1,1)` exists.  The full claim — a strict non-solution LOCAL MINIMUM —
    is `claim015_strict_nonsolution_local_minimum` (§12). -/''')
head=rep(head,'''    memory.  (That this "physically forces a variable to flip" is NOT proved — heuristic.) -/''',
'''    memory.  ("Physically forces a variable to flip" is `claim017_memory_dominance_forces_flip`, §13.) -/''')
head=rep(head,'''/-- CLAIM 018 is FALSE as stated: clause satisfied ONLY by literal 1 (`q₁x₁ = 1`, the other two
    literals false) has `C̃ = 0` but its primal force on `x₁` is `1/2 ≠ 0` (memory weight 1). -/''',
'''/-- CLAIM 018, literal wording ("the gradient vanishes for every `m` individually"): Lean
    counterexample — a clause satisfied ONLY by literal 1 (`q₁x₁ = 1`, the other two literals false)
    has `C̃ = 0` but primal force `1/2 ≠ 0` on `x₁`.  The claim's conclusion (stationarity of `x*` for
    all memory weights) is proved in refined form: `claim019_solution_vertex_force_outward`. -/''')
head=rep(head,'''    clause is satisfied.  (The sheet's "stable attractor" half is NOT proved.) -/''',
'''    clause is satisfied.  (Rest-point characterisation for all `N`, `M`: §13; asymptotic stability: open.) -/''')
head=rep(head,'''/-- CLAIM 030 — the conflict between claims 017/035 and 030/031: a VIOLATED clause (`C = 1`)
    sitting AT the ceiling `1 + 1/δ` has memory drift exactly `0`.  So bounded memory cannot
    keep "destabilising" a trap: strict growth stops at the ceiling. -/''',
'''/-- CLAIM 030, ceiling behaviour: a VIOLATED clause (`C = 1`) sitting AT the ceiling `1 + 1/δ` has
    memory drift exactly `0` — under the bounded law, strict growth stops at the ceiling. -/''')
head=rep(head,'''/-- CLAIM 031 (arithmetic part only): `M ≤ c N` and `a ≤ N²` give `3 M a ≤ 3 c N³`.
    The Jacobian bound `‖DF‖ ≤ 3 M N²` itself is NOT proved here. -/''',
'''/-- CLAIM 031 (arithmetic part): `M ≤ c N` and `a ≤ N²` give `3 M a ≤ 3 c N³`.
    The bound `3 M N²` itself (Lipschitz form) is `claim031_primal_field_jointly_lipschitz`, §26. -/''')
head=rep(head,'''    (The sheet's index "thm5 & thm6" is wrong: thm5 is the memory clamp.) -/''',
'''    (Indexing: the step-count theorem is sheet theorem 6; theorem 5 is the memory clamp.) -/''')
head=rep(head,'''/-- CLAIM 028 corrected: Gronwall-type amplification for the linear test equation `ε' = L ε` is
    `e^{L T}`; if `L·T ≥ N` then guaranteeing the answer needs at least `N` bits
    (`log_2 e^{LT} ≥ N`), NOT `O(log N)` bits as the sheet states. -/''',
'''/-- CLAIM 028, precision for the linear test equation `ε' = L ε`: the amplification is `e^{L T}`, so
    if `L·T ≥ N` at least `N` guard bits are needed (`log_2 e^{LT} ≥ N`).  The matching positive result
    (`L·T ≤ c·log_e N` ⇒ amplification `≤ N^c`) is `claim028_polynomial_amplification_when_LT_logarithmic`. -/''')
head=rep(head,'''/-- CLAIM 002: `L_{b,c}(X) = log_e X` for every admissible pair of bases: the two-base scaffolding
    adds nothing (`log_e c · log_c b · log_b X = log_e X`). -/''',
'''/-- CLAIM 002: `L_{b,c}(X) = log_e X` for every admissible pair of bases — base invariance
    (`log_e c · log_c b · log_b X = log_e X`). -/''')
head=rep(head,"/-! # §3  Clause energy: claims 012, 013, 014 (genuine, non-vacuous) -/","/-! # §3  Clause energy: claims 012, 013, 014 -/")
def body(p):
    s=open('/home/claude/lean/projc/'+p,encoding='utf-8').read()
    s=re.sub(r'^import .*\n','',s,flags=re.M)
    s=s.replace("set_option linter.style.longLine false\n","").replace("open Real\n","",1)
    return s.strip()+"\n"
parts=[body(f) for f in ['FA.lean','FB.lean','FC.lean','FD.lean','FE.lean','FF.lean']]
ledger=open('ledger_new.txt',encoding='utf-8').read()
log=log.rstrip()
assert log.endswith("-/")
log=log[:-2].rstrip()
assert log.endswith("="*80)
log=log[:-80].rstrip()+"\n"+open('log_add.txt',encoding='utf-8').read().replace("@STAMP@",stamp)+"="*80+"\n-/\n"
out=head+"\n/-! # ===== Sections §12–§27 added by Fable (2026-11-24, UTC); every declaration below is tagged [Fable] ===== -/\n\n"+"\n".join(parts)+"\n"+ledger+"\n"+audit+log
open(sys.argv[2],'w',encoding='utf-8').write(out)
print(len(out))

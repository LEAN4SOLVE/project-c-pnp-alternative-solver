#!/usr/bin/env python3
"""Fable 2026-11-28T06:00:00Z. Assemble section 114 and ledger the whole of ASI Part A by number."""
import json, re
LEAN = "/home/claude/001/lean/ProjectC.lean"
STAMP = "2026-11-29T00:40:00Z"
A = json.load(open("/tmp/audit.json"))
V = {int(k): v for k, v in A["V"].items()}
QT = {int(q): (c, a, p, t) for q, c, a, p, t in A["rows"]}

HEADER = """/-! # §114  [Fable  @STAMP@]  ASI PART A (LAYER 43) SAVED, EXTRACTED BY NUMBER, AND THE
REMAINING GAPS CLOSED.

Part A of the ASI's answers to the 78 Builder-AI questions is saved byte-for-byte at
`preserved/ASI_NP_Answers_Part_A.md`, and every numbered item in it is extracted with its Lean
verdict in `ledger/ASI_PART_A_EXTRACTION.md`: 40 answered questions `Q1`-`Q40`, 6 proof paths
`PNP-1`-`PNP-6`, 12 offered Lean theorems `layer43_thm1`-`thm12`, 25 project theorems cited by name
(17 present here, 8 belonging to Sheets 003/004 which have never been relayed in full), 3 refined
claims (019, 041, 060) and 2 open matters.  Rows 2001-2040 carry the questions one by one, rows
2051-2056 the paths, and row 1822 the audit itself.

FIRST, what was ALREADY proved before this message arrived here, and is therefore NOT re-proved:
* the twelve offered statements `layer43_thm1`-`thm12` are compiled in §56 [ASI] with the ASI's own
  proof bodies, `layer43_thm13`-`thm30` in §82, model-level counterparts in §83 - 12/12 = 100%;
* the ASI's BREAKTHROUGH A is Sonnet's `rounding_to_vertex`, `eureka_gap_one` and
  `headline_gap_one` (§28.3-§28.6): a 3-CNF with distinct variables per clause is satisfiable IF AND
  ONLY IF its multilinear energy dips below `1` somewhere in the box, decoded by coordinate-by-
  coordinate pinning that never raises the energy - the method of conditional expectations exactly;
* its sharpness is GPT Astra's `distinct_decoding_threshold_sharp` with `cube8_origin_energy_one`
  (§48): the eight-clause contradictory cube has centroid energy exactly `1` and is unsatisfiable,
  so no threshold above `1` is sound;
* the centroid identity the ASI's `Q6` rests on is `totalEnergy_origin`: every `M`-clause system has
  centroid energy exactly `M/8`, so at the deterministic start every clause is equally visible.

SECOND, the gaps this section closes.
* CLAIM 019 refined (`Q39`, `Q74`), all `N` and `M`: the zero set is a FACE, not a point.  Fix one
  satisfied literal per clause and the energy is zero however the OTHER coordinates move - inside the
  box or outside it (`s114_claim019_zero_energy_face`, `s114_claim019_face_free_off_the_witnesses`,
  `s114_claim019_face_one_free_coordinate`), and every satisfiable formula has such a witness face
  (`s114_claim019_satisfiable_has_witness_face`).
* `Q55`: the gap-one basin is proved strictly wider than the gap-eighth basin POINTWISE - a concrete
  box point lies inside one and outside the other (`s114_claim055_gap_one_basin_strictly_wider`).
* `Q40`: the first-moment criterion as an exact equivalence with NO logarithm in the statement, hence
  no base to choose: `2^N (7/8)^M < 1` iff `2^N < (8/7)^M`, and the moment is antitone in the clause
  count (`s114_claim040_first_moment_criterion`, `s114_claim040_first_moment_antitone_in_clauses`).

THIRD, EUREKA XXXV and the capstone - where the ASI's sharp threshold meets the §106-§111 trap.
The `capTrap G` vertex has total energy EXACTLY `1` (`s114_capTrap_energy_at_trap_eq_one`), the one
value at which the gap-one decoder does not fire; and nowhere in the radius-three Hamming ball around
it does the energy fall below `1` (`s114_capTrap_gap_one_threshold_never_met`), while the formula is
satisfiable throughout (`s114_capTrap_satisfiable_and_stuck_at_one`).  Combined with §109:
`s114_capstone_gap_one_decoder_does_not_defeat_the_trap` - the threshold is never met in the ball AND
no functional whatever of the clause energies can certify the step that would meet it.

So Path PNP-1 is now reduced to exactly one question, and it is not a question about the energies:
how does a method get from energy `1` to anything strictly below `1`?  The decoder after that point
is finished mathematics; the step itself is the whole of P vs NP on this route. -/""".replace("@STAMP@", STAMP)

def body(path):
    out, started = [], False
    for ln in open(path, encoding="utf-8").read().split("\n"):
        if not started:
            if ln.startswith("import ") or ln.strip() == "" or ln.startswith("noncomputable section") or ln.startswith("open Classical"):
                continue
            started = True
        out.append(ln)
    while out and out[-1].strip() == "": out.pop()
    assert out[-1].strip() == "end"
    out.pop()
    while out and out[-1].strip() == "": out.pop()
    return "\n".join(out)

src = open(LEAN, encoding="utf-8").read()
MARK = "/-! # §10  The ledger"
assert src.count(MARK) == 1
src = src.replace(MARK, "noncomputable section\n\n" + HEADER + "\n\n"
                  + body("/home/claude/lean/projc/M22.lean") + "\n\nend\n\n" + MARK)

def wrap(names):
    out, line = [], "    "
    for i, nm in enumerate(names):
        tok = "``" + nm + ("," if i < len(names) - 1 else "")
        if len(line) + len(tok) + 1 > 118:
            out.append(line.rstrip()); line = "    "
        line += tok + " "
    out.append(line.rstrip()); return "\n".join(out)

def wrapnote(note):
    words, out, line = note.split(), [], "    "
    for w in words:
        if len(line) + len(w) + 1 > 118:
            out.append(line.rstrip()); line = "    "
        line += w + " "
    out.append(line.rstrip()); return "\n".join(out)

F = "Fable %s (" % STAMP

def san(t):
    t = re.sub(r'[^\x20-\x7e]', ' ', t)
    t = t.replace(chr(92), " ").replace(chr(34), "'")
    return re.sub(r'\s+', ' ', t).strip()
ROWS = []
# 1822-1826: this turn's own results
ROWS.append((1822, "proved", ["s114_capstone_gap_one_decoder_does_not_defeat_the_trap"],
  F + "§114, AUDIT). MATTER: ASI Part A (Layer 43) is saved byte-for-byte at "
  "preserved/ASI_NP_Answers_Part_A.md and every numbered item is extracted with a Lean verdict in "
  "ledger/ASI_PART_A_EXTRACTION.md. Inventory: 40 answered questions Q1-Q40 (rows 2001-2040), 6 proof paths "
  "PNP-1 to PNP-6 (rows 2051-2056), 12 offered Lean theorems layer43_thm1-thm12 (already compiled in §56, "
  "12/12 = 100 percent), 25 project theorems cited by name of which 17 are present here and 8 belong to the "
  "Sheet 003/004 Lean blocks that were never relayed, 3 refined claims (019, 041, 060) and 2 open matters. "
  "Coverage of the 40 question-answers: 14 proved, 14 partlyProved, 4 definitionEncoded, 5 receipt, 3 "
  "openMatter; Lean-backed 32/40 = 80.0 percent; irreducible remainder 3 open matters = 7.5 percent plus 5 "
  "classical citations = 12.5 percent. Q41-Q78 and Q79-Q90 are promised in Part B and have not arrived."))
ROWS.append((1823, "provedRefined", ["s114_claim019_zero_energy_face", "s114_claim019_face_free_off_the_witnesses",
  "s114_claim019_face_one_free_coordinate", "s114_claim019_satisfiable_has_witness_face"],
  F + "§114, CLAIM 019 refined / Q39 / Q74). PROVED for every N and M: the zero-energy set is a FACE, not an "
  "isolated rest point. Fix one satisfied literal per clause and the total energy is exactly zero however the "
  "other coordinates move - inside the box or outside it - and every satisfiable formula has such a witness "
  "face. This is the ASI's reported refinement of CLAIM 019, now a theorem about our own ClauseSystem."))
ROWS.append((1824, "proved", ["s114_capTrap_energy_at_trap_eq_one", "s114_capTrap_gap_one_threshold_never_met",
  "s114_capTrap_satisfiable_and_stuck_at_one", "s114_capstone_gap_one_decoder_does_not_defeat_the_trap"],
  F + "§114, EUREKA XXXV). MATTER: does the ASI's conditional-expectation derandomisation get past the "
  "§106-§111 trap? NO, and the fit is exact. The capTrap G vertex has total energy EXACTLY 1 - the sharp "
  "threshold of eureka_gap_one, the one value at which the decoder does not fire - and nowhere in the "
  "radius-three Hamming ball does the energy fall below 1, while the formula is satisfiable throughout. "
  "Combined with §109: the threshold is never met in the ball AND no functional whatever of the clause "
  "energies can certify the step that would meet it. Path PNP-1 therefore reduces to exactly one question, "
  "and it is not a question about the energies: how does a method get from energy 1 to strictly below 1?"))
ROWS.append((1825, "proved", ["s114_claim040_first_moment_criterion", "s114_claim040_first_moment_antitone_in_clauses"],
  F + "§114, Q40). The first-moment criterion proved as an exact equivalence with NO logarithm in the "
  "statement, hence no base to choose: 2^N (7/8)^M < 1 if and only if 2^N < (8/7)^M, which is what the "
  "density bound alpha > log 2 / log(8/7) encodes; and the moment is antitone in the clause count."))
ROWS.append((1826, "proved", ["s114_claim055_gap_one_basin_strictly_wider", "totalEnergy_origin"],
  F + "§114, Q55). The gap-one decodable basin is proved strictly wider than the gap-eighth basin POINTWISE: "
  "at the deterministic centroid of a two-clause instance the energy is 1/4, inside the first and strictly "
  "outside the second. So the ASI's eightfold widening is real and not an artefact of the bound."))
# 2001-2040: the questions, one by one
for q in range(1, 41):
    cls, aa, pp, title = QT[q]
    st, ev, note = V[q]
    ROWS.append((2000 + q, st, ev,
      F + "§114, ASI Part A Q%d [%s A%s P%s]). %s %s" % (q, cls, aa, pp,
        san(title), san(note))))
# 2051-2056: the paths
PATHS = [
 (1, "Deterministic centroid start, harmonic 2-sparse Hessian flow to energy below 1, then the sequential "
     "conditional-expectation decoder. Shell PROVED: rounding_to_vertex, eureka_gap_one, headline_gap_one give "
     "the decoder and headline_gap_one makes it an exact criterion; distinct_decoding_threshold_sharp makes the "
     "threshold sharp. KEYSTONE OPEN, and §114 locates it exactly: the single step from energy 1 to strictly "
     "below 1, which §109 proves no functional of the clause energies can certify.",
  ["eureka_gap_one", "headline_gap_one", "s114_capstone_gap_one_decoder_does_not_defeat_the_trap"]),
 (2, "Closed-form variable-base soft-max projected gradient to the gap-eighth basin. Shell PROVED in §111: the "
     "sandwich, the Gibbs normalisation, the chain-rule gradient law and the entrywise Hessian bound. KEYSTONE "
     "OPEN: polynomial-time convergence of the projected descent - and §111's capstone shows the soft-max is "
     "blind at the capTrap vertex for every probe base.",
  ["s111_claim147_softmax_sandwich", "s111_capstone_softmax_blind_at_cap_trap"]),
 (3, "Degree-3 monomial linearization in dimension D_3(N) with a Segre rank-1 penalty and Krylov saddle "
     "deflation. KEYSTONE OPEN; the Sheet 003/Layer 40-41 Lean block (pnp_unified_thm4-8, pnp_layer41_thm1-5) "
     "has never been relayed, so the shell is not in this file.", []),
 (4, "Affine GF(2) substitution with mixed (2,3)-CNF degree-3 splitting and a 2-SAT implication cascade. "
     "PROVED on XORSAT, 2-SAT and the repeated-variable reduction (layer43_thm9, and the 2-SAT criterion "
     "compiled upstream); KEYSTONE OPEN on general 3-SAT.",
  ["layer43_thm9_repeated_variable_clause_reduction_preserves_harmonicity_and_eighth_gap"]),
 (5, "Manders-Adleman two-variable quadratic Diophantine reduction with a 15-prime primorial CRT sieve. Shell "
     "PROVED in §111: the exact two-variable equivalence and the primorial CRT lift. KEYSTONE OPEN: "
     "short-interval quadratic root extraction without factoring.",
  ["s111_claim137_manders_adleman_iff", "s111_claim122_crt_primorial_lift"]),
 (6, "Non-constructive Farkas / Positivstellensatz duality closed by Levin universal search. KEYSTONE OPEN; "
     "purely a meta-bridge, nothing in this file depends on it.", []),
]
for i, note, ev in PATHS:
    ROWS.append((2050 + i, "openMatter", ev,
      F + "§114, ASI Part A Path PNP-%d). %s" % (i, note)))

chunks = []
for idx, st, ev, note in ROWS:
    if ev:
        chunks.append("  ⟨%d, %s, [\n%s],\n%s⟩" % (idx, st, wrap(ev), wrapnote('"' + note + '"')))
    else:
        chunks.append("  ⟨%d, %s, [],\n%s⟩" % (idx, st, wrapnote('"' + note + '"')))
NEWROWS = ",\n".join(chunks) + ",\n]"
j = src.rfind('"⟩,\n]')
assert j >= 0
src = src[:j+4] + "\n" + NEWROWS + src[j+5:]

COV = '''/-- [Fable] Every numbered item of ASI Part A has an entry: questions Q1-Q40 (ids 2001-2040), the six
    proof paths PNP-1..PNP-6 (ids 2051-2056), and the audit row itself (id 1822). -/
theorem claimLedger_covers_asi_part_a :
    (∀ i ∈ List.range' 2001 40, i ∈ claimLedger.map LedgerEntry.id) ∧
    (∀ i ∈ List.range' 2051 6, i ∈ claimLedger.map LedgerEntry.id) ∧
    (∀ i ∈ [1822, 1823, 1824, 1825, 1826], i ∈ claimLedger.map LedgerEntry.id) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
'''
anchor = "/-- [Sonnet] Every ASI B-claim B-001..B-087 (ids 1001..1087) has an entry. -/"
assert src.count(anchor) == 1
src = src.replace(anchor, COV + "\n" + anchor)

LOGMARK = "=" * 80 + "\n-/"
i = src.rfind(LOGMARK); assert i > 0
entry = """%s  Fable  Section 114: ASI Part A (Layer 43) saved verbatim, extracted by number, and its
    remaining gaps closed.  preserved/ASI_NP_Answers_Part_A.md holds the message byte-for-byte (631 lines);
    ledger/ASI_PART_A_EXTRACTION.md extracts every numbered item with its Lean verdict.  Inventory: 40 answered
    questions Q1-Q40, 6 proof paths, 12 offered Lean theorems, 25 cited project theorems (17 present, 8 from
    the never-relayed Sheet 003/004 Lean blocks), 3 refined claims, 2 open matters; Q41-Q78 and Q79-Q90 remain
    promised in Part B.  NOT re-proved because already compiled before this message arrived: layer43_thm1-thm12
    in §56 (12/12 = 100 percent), the ASI's BREAKTHROUGH A as Sonnet's rounding_to_vertex / eureka_gap_one /
    headline_gap_one (§28.3-§28.6), its sharpness as GPT Astra's distinct_decoding_threshold_sharp with
    cube8_origin_energy_one (§48), and the centroid identity totalEnergy_origin.  NEWLY PROVED, 13
    declarations, no sorry: CLAIM 019 refined for every N and M - the zero set is a FACE and every satisfiable
    formula has a witness face, with all non-witness coordinates completely free; Q55 - the gap-one basin is
    strictly wider than the gap-eighth basin pointwise; Q40 - the first-moment criterion as an exact
    equivalence with no logarithm in the statement, plus antitonicity in the clause count; and EUREKA XXXV with
    its capstone - the capTrap vertex has total energy EXACTLY 1, the sharp threshold at which the gap-one
    decoder does not fire, the energy never falls below 1 anywhere in the radius-three Hamming ball while the
    formula stays satisfiable, and §109 forbids any functional of the clause energies from certifying the step
    that would break out.  Path PNP-1 is thereby reduced to exactly one question that is not about the
    energies.  Ledger rows 1822-1826, 2001-2040 and 2051-2056 added, with coverage theorem
    claimLedger_covers_asi_part_a.  Coverage of the 40 question-answers: 32/40 = 80.0 percent Lean-backed,
    3 open matters (7.5 percent) and 5 classical citations (12.5 percent).  [Fable]
""" % STAMP
src = src[:i] + entry + src[i:]
open(LEAN, "w", encoding="utf-8").write(src)
print("assembled 114; rows added:", len(ROWS), "lines:", src.count("\n") + 1)

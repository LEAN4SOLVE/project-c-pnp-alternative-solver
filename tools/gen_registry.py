#!/usr/bin/env python3
"""Maintain the theorem registry of the ONE canonical Lean file.  Signed: Sonnet (UTC stamp passed in).
Fable 2026-11-27T06:40:00Z: emit `set_option maxRecDepth 40000 in` before `theoremRegistry`; past ~1100
entries the code generator hit its recursion limit on the literal list.

Usage: python3 -I tools/gen_registry.py <repo_root> <lean_file> <utc_stamp> [--write-lean] [--stripped OUT.lean]

* ledger/REGISTRY.tsv   : stable internal numbers   id <TAB> name <TAB> author <TAB> first_seen_utc
                          (ids are assigned once, in file order, and NEVER change or get reused)
* ledger/PROVEN_STATEMENTS.md : numbered list of every theorem STATEMENT (proof omitted) with PROVED/OPEN tag,
                          preceded by all definitions verbatim
* --write-lean          : rewrite the GENERATED REGISTRY block inside the Lean file (before §11 audit)
* --stripped OUT.lean   : emit the file with every proof replaced by `sorry` (statements-only check)
"""
import os, re, sys

root, lean_path, stamp = sys.argv[1], sys.argv[2], sys.argv[3]
write_lean = "--write-lean" in sys.argv
signer = sys.argv[sys.argv.index("--signer") + 1] if "--signer" in sys.argv else "Sonnet"
stripped_out = sys.argv[sys.argv.index("--stripped") + 1] if "--stripped" in sys.argv else None
src = open(lean_path, encoding="utf-8").read()
BEGIN, END = "-- BEGIN GENERATED REGISTRY (tools/gen_registry.py)", "-- END GENERATED REGISTRY"

# GPT Astra · 2026-11-25T05:40:47Z. Align inventory documentation with the strict axiom audit.
# remove the generated block from consideration
if BEGIN in src:
    pre, rest = src.split(BEGIN, 1)
    _, post = rest.split(END, 1)
    body = pre + post
else:
    body = src

lines = body.split("\n")
KW = re.compile(r"^(theorem|lemma|def|abbrev|structure|inductive|instance|class|noncomputable section|end\b|open\b|set_option|import|namespace|section|elab|#audit|private|protected|macro|syntax|/--|/-!|/-\s*$|--)")

# split into top-level chunks
chunks, cur = [], []
for ln in lines:
    if KW.match(ln) and cur:
        # a docstring directly before a declaration stays attached to it
        if cur and cur[-1].strip().endswith("-/") and cur[0].startswith("/--") and not ln.startswith("/--"):
            cur.append(ln); continue
        chunks.append(cur); cur = [ln]
    else:
        cur.append(ln)
chunks.append(cur)

def split_doc(ch):
    """return (doc, decl_lines): docstring chunk may be glued to a following declaration only via `cur` above"""
    return ch

def stmt_and_proof(text):
    """split a theorem chunk at its top-level `:=` (depth-aware, skipping strings/comments crudely)."""
    depth = 0; i = 0; n = len(text); lets = 0
    while i < n:
        c = text[i]
        if c in "([{⟨": depth += 1
        elif c in ")]}⟩": depth -= 1
        elif depth == 0 and text.startswith("let ", i) and (i == 0 or not text[i-1].isalnum()):
            lets += 1
        elif c == ":" and text[i:i+2] == ":=" and depth == 0:
            if lets > 0: lets -= 1
            else: return text[:i], text[i:]
        i += 1
    return text, ""

decl_re = re.compile(r"^(?:/--.*?-/\s*)?(?:open [^\n]* in\s*\n)?(?:private |protected )?(theorem|lemma)\s+([^\s\(\{\[:]+)", re.S)
decls = []   # (name, docstring, stmt, proof, author, kind)
defs = []
# Signed GPT Astra · 2026-11-25T04:37:25Z. Preserve authorship of supplied ASI proofs.
sec_author = "Sheet/Sonnet"
for ch in chunks:
    text = "\n".join(ch).rstrip("\n")
    # [Fable 2026-11-25] remember the author of the current section header, for theorems without a tagged docstring
    hm = re.match(r"^/-! #+ §\d+\s+\[(Fable|Sonnet|GPT Astra|ASI|Codex)\]", text)
    if hm: sec_author = hm.group(1)
    elif re.match(r"^/-! # §\d+", text): sec_author = "Sheet/Sonnet"
    if not text.strip():
        continue
    # docstring glue: chunk may start with /-- and contain the theorem
    m = decl_re.match(text)
    if m:
        name = m.group(2)
        # find the 'theorem' keyword position to split doc from declaration
        k = re.search(r"^(?:open [^\n]* in\s*\n)?(?:private |protected )?(theorem|lemma)\s", text, re.M)
        doc = text[:k.start()].strip()
        decl = text[k.start():]
        stmt, proof = stmt_and_proof(decl)
        credit = re.match(r"^/-- \[(Fable|Sonnet|GPT Astra|ASI|Codex)\]", doc)
        au = credit[1] if credit else sec_author
        decls.append((name, doc, stmt, proof, au))
    elif re.match(r"^(?:/--.*?-/\s*)?(?:noncomputable )?(def|abbrev|structure|inductive|instance|class)\b", text, re.S) and "claimLedger" not in text[:200] and "theoremRegistry" not in text[:200]:
        defs.append(text)

# GPT Astra · 2026-11-25T03:40:10Z: recognize signed Astra section headers.
# stable ids
reg_path = os.path.join(root, "ledger", "REGISTRY.tsv")
reg, order = {}, []
if os.path.exists(reg_path):
    for ln in open(reg_path, encoding="utf-8").read().splitlines()[1:]:
        if ln.strip():
            i, nm, au, ts = ln.split("\t")
            reg[nm] = (int(i), au, ts); order.append(nm)
nxt = max([v[0] for v in reg.values()] + [0]) + 1
new = 0
for name, doc, stmt, proof, au in decls:
    if name not in reg:
        reg[name] = (nxt, au, stamp); nxt += 1; new += 1
    elif reg[name][1] != au:   # [Fable 2026-11-25] ids never change; only a mis-attributed author is corrected
        reg[name] = (reg[name][0], au, reg[name][2])
with open(reg_path, "w", encoding="utf-8") as f:
    f.write("id\tname\tauthor\tfirst_seen_utc\n")
    for nm, (i, au, ts) in sorted(reg.items(), key=lambda kv: kv[1][0]):
        f.write(f"{i}\t{nm}\t{au}\t{ts}\n")

present = {d[0] for d in decls}
is_open = {d[0]: ("sorry" in d[3]) for d in decls}
n_open = sum(is_open.values()); n_proved = len(decls) - n_open

# PROVEN_STATEMENTS.md
md = []
w = md.append
w("# PROVEN STATEMENTS — numbered, proofs omitted")
w("")
w(f"Generated {stamp} by {signer} (`tools/gen_registry.py`, by Sonnet, revised by Fable) from `lean/ProjectC.lean`. Internal ids are STABLE (`ledger/REGISTRY.tsv`): a number is assigned once and never changes.")
w(f"**{n_proved} theorems PROVED (compiled, axiom-audited), {n_open} OPEN (`sorry`, named `open_matter_*`).**")
w("")
w("Part A lists every definition verbatim; Part B lists each theorem statement with its proof omitted. "
  "Only entries tagged PROVED are established mathematical truths; OPEN entries are pending MATTERS (neither judged true nor false).")
w("")
w("## Part A — definitions"); w("")
for d in defs:
    w("```lean"); w(d.strip()); w("```"); w("")
w("## Part B — theorems"); w("")
for name, doc, stmt, proof, au in decls:
    i = reg[name][0]
    tag = "OPEN" if is_open[name] else "PROVED"
    w(f"### #{i} `{name}` — {tag} — {au}")
    w("```lean")
    if doc: w(doc)
    w(stmt.strip() + " := …(proof omitted)")
    w("```"); w("")
open(os.path.join(root, "ledger", "PROVEN_STATEMENTS.md"), "w", encoding="utf-8").write("\n".join(md))

# Lean registry block
ents = ",\n  ".join(f"({reg[d[0]][0]}, ``{d[0]})" for d in decls)
opens = ", ".join(f"``{d[0]}" for d in decls if is_open[d[0]])
block = f"""{BEGIN}
set_option maxRecDepth 40000 in
/-- Internal identifier numbers (STABLE; see ledger/REGISTRY.tsv).  Double-backtick names are resolved by the
    elaborator, so a missing or renamed theorem breaks compilation. -/
def theoremRegistry : List (Nat × Lean.Name) := [
  {ents}
]

/-- Statement inventory for incomplete proofs. The strict whole-module audit rejects any such dependency. -/
def openMatterRegistry : List Lean.Name := [{opens}]

/-- Linear-time duplicate check with a Nat bit-mask (kernel GMP arithmetic); replaces the quadratic `List.Nodup` decision
    procedure, which ran out of memory at ~1060 registry entries.  Sonnet 2026-11-27. -/
def idsNoDupB : List Nat → Nat → Bool
  | [], _ => true
  | a :: l, m => (m.testBit a == false) && idsNoDupB l (m ||| 2 ^ a)

theorem idsNoDupB_sound : ∀ (l : List Nat) (m : Nat), idsNoDupB l m = true →
    l.Nodup ∧ ∀ x ∈ l, m.testBit x = false
  | [], m, _ => ⟨List.nodup_nil, by simp⟩
  | a :: l, m, h => by
    simp only [idsNoDupB, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨ha, hl⟩ := h
    obtain ⟨hnd, hx⟩ := idsNoDupB_sound l (m ||| 2 ^ a) hl
    refine ⟨List.nodup_cons.2 ⟨fun hmem => ?_, hnd⟩, ?_⟩
    · have := hx a hmem
      rw [Nat.testBit_or, Nat.testBit_two_pow_self] at this
      simp at this
    · intro x hxm
      rcases List.mem_cons.1 hxm with rfl | hxl
      · exact ha
      · have := hx x hxl
        rw [Nat.testBit_or] at this
        exact (Bool.or_eq_false_iff.mp this).1

theorem theoremRegistry_ids_nodup : (theoremRegistry.map Prod.fst).Nodup :=
  (idsNoDupB_sound _ 0 (by decide +kernel)).1
theorem theoremRegistry_size : theoremRegistry.length = {len(decls)} := by decide +kernel
theorem openMatterRegistry_size : openMatterRegistry.length = {n_open} := by decide +kernel
{END}"""
if write_lean:
    marker = "/-! # §11  Axiom audit"
    if BEGIN in src:
        pre, rest = src.split(BEGIN, 1); _, post = rest.split(END, 1)
        out = pre + block + post
    else:
        j = src.index(marker)
        out = src[:j] + block + "\n\n" + src[j:]
    open(lean_path, "w", encoding="utf-8").write(out)

if stripped_out:
    s2 = body
    for name, doc, stmt, proof, au in decls:
        if proof and (stmt + proof) in s2:
            s2 = s2.replace(stmt + proof, stmt.rstrip() + " := by sorry\n", 1)
    open(stripped_out, "w", encoding="utf-8").write(s2)

print(f"registry: {len(decls)} theorems ({n_proved} proved, {n_open} open), {new} new ids, next id {nxt}, {len(defs)} definitions")

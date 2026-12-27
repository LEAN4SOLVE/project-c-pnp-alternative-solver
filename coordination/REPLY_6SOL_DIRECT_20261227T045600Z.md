## Project C handoff

[OPEN] **Repository audit:** I could not read the current branch, receipts, or [CodexNAE4SignCompilation.lean](C:/work/projects/pnp-takeover-001-git-20261225T115338693Z/lean/ProjectC/CodexNAE4SignCompilation.lean). The sandbox rejected file reads and `git` before execution. I therefore cannot certify which Lean statements are proved, which use axioms or placeholders, or which compilation obligations remain open.

[MEASURED] **Rust probes:** Neither [nae4_to_nae3_compiled_probe.rs](C:/work/projects/pnp-takeover-001-git-20261225T115338693Z/rust/nae4_to_nae3_compiled_probe.rs) nor [weight14_ramanujan_probe.rs](C:/work/projects/pnp-takeover-001-git-20261225T115338693Z/rust/weight14_ramanujan_probe.rs) ran. The shell returned `rejected: blocked by policy` for repository commands. **Exact probe output: none; probe status: NOT RUN.** I will not substitute guessed or earlier output for a rerun.

[DERIVED] **Treewidth and PC degree:** For an unsatisfiable CNF with a specified standard Boolean polynomial encoding, a small *primal* treewidth supports a bounded-width variable-elimination refutation and hence a PC-degree **upper bound** tied to the bags. This is encoding-dependent. Large treewidth supplies no PC-degree lower bound: take any CNF whose primal graph is a clique on \(m\) variables and add contradictory unit clauses \(x\) and \(\neg x\). Its treewidth is at least \(m-1\), while those two units have a degree-one PC refutation. A lower bound needs an argument about the particular formula, encoding, and field; field characteristic can change degree behavior for Tseitin formulas. [Proof-complexity treatment](https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegree_JACM.pdf), [formalized Tseitin example](https://www.cslib.io/cslib-frontier/CslibFrontier/Logics/Propositional/Algebraic/PolynomialCalculus/Tseitin.html).

### Five falsifiable questions for the parent

1. [OPEN] At the handoff commit, does `lake env lean lean/ProjectC/CodexNAE4SignCompilation.lean` succeed, and what does `#print axioms` report for **each** claimed final theorem?
2. [OPEN] Does the Lean theorem prove both directions of NAE4 sign-compilation satisfiability for every input and assignment, or only a restricted statement? Which exact declaration states the full claim?
3. [OPEN] What are the commit hash, compile command, exit code, and complete stdout/stderr for `nae4_to_nae3_compiled_probe.rs`? Does its checker compare both satisfiability directions on every reported case?
4. [OPEN] What are the commit hash, compile command, exit code, and complete stdout/stderr for `weight14_ramanujan_probe.rs`? Which asserted identity is checked exactly, and over what finite range or modulus?
5. [OPEN] What explicit infinite formula family, coefficient field, and polynomial encoding support the proposed PC-degree claim, and what lemma proves its degree lower bound independently of a treewidth measurement?

[OPEN] The requested output file was not identified in the supplied message, and this workspace is read only, so I could not write a copy. None of the unrun finite probes establishes \(P=NP\) or \(P\ne NP\).
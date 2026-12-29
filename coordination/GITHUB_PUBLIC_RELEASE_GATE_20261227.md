# Public GitHub release gate

**UTC-first:** 2026-12-27T19:43:00Z (2:43:00 PM EST)

The former candidate URL `https://github.com/bbarry88/001.git` returned
**Repository not found**. The corrected public repository supplied by Jay is:

`https://github.com/LEAN4SOLVE/project-c-pnp-alternative-solver.git`

Read access was verified with `git ls-remote`, returning `main` at commit
`35b7a4bf3f4d563def644f722603bfc70ab5e032`. The reviewed branch is now
published at `codex-turn177`; `main` remains untouched. The configured and
verified write remote remains GitLab:

`https://gitlab.com/bbarry88/001.git`

The preprint, Lean modules, Rust instruments, and receipts are organized for a
public release. Once Jay supplies the exact GitHub repository URL or creates
the repository, the procedure is:

1. verify the exact URL with `git ls-remote`;
2. add it as a separate remote without replacing GitLab;
3. rerun the rooted Lean audit and Rust smoke suite;
4. verify a clean tree and compare commit hashes;
5. push the reviewed branch;
6. record the URL, branch, commit, UTC timestamp, and receipt.

The public branch is claimed as published; the branch hash must be refreshed
after each reviewed commit and recorded in the corresponding push receipt.

## Public branch now published

The verified preprint/artifact tree has now been pushed to:

`https://github.com/LEAN4SOLVE/project-c-pnp-alternative-solver/tree/codex-turn177`

Initial public branch commit:

```text
c1aa76c4b4cd737ca87802282fd98b83b9bd10e8
```

Current synchronized **content** commit (the release-gate metadata commit is
subsequent and intentionally not folded into this content hash):

```text
527fba3400d8ced87c7b145e785192150327fd96
```

It includes the BS packing theorem, the finite generator/shift provenance
module, the word-level hardware theorem, the rooted recheck receipt, the
Target-3 pack/unpack executable, the Fable S380/S381 integration receipt, the
Fable 228–229 obstruction digest, and the exact merge boundary criterion with
its 6,084-case executable replay and negative canary, plus the exact λ audit
showing Fano λ=3 and the n=9 witness λ=4, and the rooted donor-side join
invariant theorem.

Last refresh: `2026-12-29T09:09:16Z (4:09:16 AM EST)`.  The live branch tip is
verified with `git ls-remote` and is recorded in the push receipt rather than
recursively self-referencing this gate file.

The repository `main` branch remains the pre-existing empty placeholder at
`35b7a4bf3f4d563def644f722603bfc70ab5e032`; no force-push was used.

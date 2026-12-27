# Public GitHub release gate

**UTC-first:** 2026-12-27T18:29:46Z (1:29:46 PM EST)

The candidate URL was tested with `git ls-remote https://github.com/bbarry88/001.git`.
The result was **Repository not found**. No public GitHub push has been
attempted. The configured and verified remote is GitLab:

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

Until then, public release is prepared but not claimed as published.

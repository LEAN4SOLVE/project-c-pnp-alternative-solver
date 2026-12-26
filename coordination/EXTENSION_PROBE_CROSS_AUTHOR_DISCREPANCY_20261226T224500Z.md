# Mechanism-15 cross-author discrepancy

UTC-first timestamp: 2026-12-26T22:45:00Z

Fable's §336 reports that an independently rebuilt two-extension system does
not refute at degree 4 for r=4,5,6. The current branch's two row-guarded sparse
implementations report degree-4 refutation for their own extension system.
This is now an explicit instrument/definition discrepancy, not a settled
Mechanism-15 result.

Current branch system:

- source variables: 4r edge variables;
- two extension variables per normal weight-{1,4} vertex;
- equations for e₂=0 and 1+e₁+w*u=0;
- six defining equations for w=ab and u=cd;
- two exceptional right vertices use e₁=0 and 1+e₂=0;
- row guards compare every generated shifted row against direct Boolean
  evaluation at eight assignments;
- independent HashSet/parity reducer agrees with the indexed reducer.

Current branch output:

```text
r=4: d=4 refutes=true
r=5: d=4 refutes=true
r=6: d=4 refutes=true
r=8: d=4 refutes=true
```

Fable's reported output:

```text
r=4: d=4 refutes=false
r=5: d=4 refutes=false
r=6: d=4 refutes=false
```

The two systems have not yet been proven definitionally identical. The next
required action is to exchange the exact source code or canonical row list,
compare `(n, m)`, polynomial generators, extension-variable allocation, and
Boolean axioms, then run both reducers on the same serialized matrix. Until
that comparison is complete, neither d=4 result is promoted to a universal
Mechanism-15 conclusion.

This discrepancy does not invalidate the local Lean extension semantics; it
invalidates only the assumption that the two measured implementations are
measuring the same generated system.

# Project C — algorithm museum

Every Rust version lives under `algorithm/<name>/v<n>/` with its own README naming:
its date, its ancestor, the phases it implements, the Lean theorems it rests on,
what it decides or measures, and the measurement that justified promotion or
retired it to the museum.

Nothing is deleted. Refuted or superseded versions move to `algorithm/MUSEUM.md`
with the refutation certificate (counter-example, worse benchmark, or peer proof).
This record is kept alongside the Lean file so that an archaeological sweep can
reconstruct exactly what was tried, what held, and what did not, at any commit.

- `faldec/` - Fable's deciders: degree-restricted elimination + static / dynamic calculus.

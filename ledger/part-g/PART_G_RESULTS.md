# Part G (Sonnet, Message 44)

## G-1 (Lean, all n). Product-triangle closure is blind on separated parity blocks
Let F be any family of at-most-3-subsets of the variables, pairwise at symmetric distance >= 4, with signs s(A) = +-1. Put Y(A) = s(A) on F and 0 elsewhere. Then every product triangle e1 Y(P) + e2 Y(Q) - e1 e2 Y(P xor Q) <= 1 holds for all nonempty P, Q, P xor Q of size <= 3. (`product_closure_blind`; the key fact `at_most_one` says at most one of P, Q, P xor Q lies in F.) Together with `local_table` (uniform distribution on the four spin triples of parity s: singleton and pair moments 0, triple moment s, wrong-parity patterns probability 0), the point has local energy 0.
Tseitin on any simple cubic graph: vertex blocks share at most one edge, so their symmetric differences have size >= 4. With odd total charge the formula is unsatisfiable (every assignment violates a clause), yet the closure minimum is 0 for every such graph, every n. Coordinates outside the clause triples are included, so this is the full size-<=3 closure, not the live-only one.

## G-2 (Lean, all r). The parity cut closes the same point
`parity_cut_valid`: for sign vectors with product -1, sum <= r - 2. `pinned_violates_cut`: the pinned point z_v = s_v (product -1 = odd charge) gives sum = r > r - 2. The cut family has 2^(r-1) members, but a violated member is found by one multiplication (take t = the rounded z), so separation is polynomial.

## G-3 (Rust). K3,3 / cube / Petersen confirm minimum 0 with 4848 / 16544 / 42280 cuts.

## Consequence for the program
The two cut families are complementary: product triangles do width-3 elimination (G-1 says they cannot do more on separated blocks), parity cuts do global parity. Neither handles NAE-style or mixed instances in general; GPT's ten-variable example shows a fractional point passing all of them. Static families of this kind remain incomplete (Grigoriev, Schoenebeck).

## Estimate (see reply)
Probability that this route yields a proof of P = NP: about 0.1% (plausible range 0.01-0.5%). There is no measurable 'percent of the way'.

# Credit: Jonathan Patrick Winslow. Explicit cyclic 4-regular bipartite spectra.
import cmath, itertools, math

CASES = {
    8: (0, 1, 4, 7),
    12: (0, 4, 9, 10),
    16: (3, 5, 6, 10),
    20: (1, 3, 4, 10),
}

def spectrum(r, shifts):
    values = []
    for k in range(r):
        z = sum(cmath.exp(2j * math.pi * k * s / r) for s in shifts)
        values.append(abs(z))
    return values

for r, shifts in CASES.items():
    g = r
    for s in shifts[1:]:
        g = math.gcd(g, s - shifts[0])
    vals = spectrum(r, shifts)
    nontrivial = max(vals[1:])
    print(f"r={r} shifts={shifts} gcd={g} lambda2={nontrivial:.12f} ramanujan_bound={2*math.sqrt(3):.12f}")

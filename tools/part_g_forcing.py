"""Enumerate all zero-energy faces of a normalized three-spin local Walsh table."""
from itertools import permutations
from collections import Counter
from pathlib import Path
import argparse


def character(x, u):
    return (-1)**((x & u).bit_count())


def transform(x, perm, shift):
    return sum(((x >> p) & 1) << j for j,p in enumerate(perm)) ^ shift


def catalogue():
    classes = set()
    signature = Counter()
    lines = ["allowed_mask\tsurvivors\trepresentative\taffine_dimension_real\twalsh_pins\tzero_atom_equations"]
    for m in range(256):
        good = [i for i in range(8) if (m >> i) & 1]
        bad = [i for i in range(8) if not (m >> i) & 1]
        pins = [(u,character(good[0],u)) for u in range(1,8)
                if good and all(character(x,u)==character(good[0],u) for x in good)]
        rep = min(sum(1 << transform(x,p,s) for x in good)
                  for p in permutations(range(3)) for s in range(8))
        classes.add(rep)
        # Fourier matrix including the constant character: forbidden-atom equations are independent.
        for x in range(8):
            for y in range(8):
                assert sum(character(x,u)*character(y,u) for u in range(8)) == 8*(x==y)
        if good:
            assert len(pins)+1 in (1,2,4,8)
            for u in range(1,8):
                vals = {character(x,u) for x in good}
                assert (len(vals)==1) == any(v==u for v,_ in pins)
        signature[len(good),len(pins)] += 1
        lines.append('\t'.join((f'{m:02x}',str(len(good)),f'{rep:02x}',str(len(good)-1) if good else 'empty',
                               ' '.join(f'{u}:{v:+d}' for u,v in pins) or '-', ' '.join(map(str,bad)) or '-')))
    print(f"256 masks, {len(classes)} signed-permutation orbits, 255 nonempty simplex faces")
    print("survivor count / exact number of nonconstant pins / masks:",sorted(signature.items()))
    return '\n'.join(lines)+'\n'


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--write',action='store_true')
    args=p.parse_args()
    path=Path(__file__).resolve().parents[1]/'ledger/part-g/codex/forcing.tsv'
    data=catalogue()
    if args.write: path.write_text(data)
    else: assert path.read_text()==data

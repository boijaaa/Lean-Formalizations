"""Consecutive 13-multiplication certificates. Requires LevelSieve.py."""
from pathlib import Path
from collections import Counter
from LevelSieve import local, prime, require
import sys

def verify(ell, p):
    h, _, _, rows = local(ell, p)
    C = {b: v for v, indices in rows.items() for b in indices}
    alive = set(C)
    for length in range(2, 6):
        alive = {b for b in alive if C[13*b % h] == pow(C[b], 169, p)}
        if not alive:
            return h, length
        alive = {13*b % h for b in alive}
    raise ArithmeticError((ell, p, len(alive)))

def main():
    tests = [tuple(map(int, line.split()))
             for line in Path(__file__).with_suffix('.tsv').read_text().splitlines()]
    require([ell for ell, p in tests] ==
            [ell for ell in range(5, 2747) if ell != 13 and prime(ell)])
    lengths = Counter()
    for ell, p in tests:
        h, length = verify(ell, p)
        lengths[length] += 1
        if '--verbose' in sys.argv:
            print(ell, p, h, length, 0, flush=True)
    print('Checked', len(tests), 'levels from 5 through 2746, excluding 13.')
    print('Levels by number of layers:', sorted(lengths.items()))
    print('All consecutive tests have empty intersections.')

if __name__ == '__main__':
    main()

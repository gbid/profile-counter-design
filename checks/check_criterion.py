"""Exhaustive four-coordinate tests using cell indicators and a packing search."""
from itertools import combinations, product

import numpy as np
from scipy.optimize import linprog


def cell_width(n, scopes):
    atoms = tuple(product((0, 1), repeat=n))
    rows = []
    for scope in scopes:
        for pattern in product((0, 1), repeat=len(scope)):
            row = [int(tuple(atom[i] for i in scope) == pattern) for atom in atoms]
            rows.append(row + [-entry for entry in row])
    size = len(atoms)
    rows.extend([[1] * size + [0] * size, [0] * size + [1] * size])
    target = np.zeros(2 * size)
    target[0], target[size] = -1, 1
    result = linprog(target, A_eq=rows, b_eq=[0] * (len(rows) - 2) + [1, 1], method='highs')
    assert result.success, result.message
    return -result.fun


def main():
    n = 4
    pairs = tuple(combinations(range(n), 2))
    covers = [((0, 1), (2, 3)), ((0, 1, 2), (2, 3)), ((0, 1), (1, 2), (2, 3))]
    checked = 0
    for cover in covers:
        b = len(cover)
        for bits in product((0, 1), repeat=len(pairs)):
            extra = [pair for pair, selected in zip(pairs, bits) if selected]
            scopes = tuple(dict.fromkeys((*cover, *extra)))
            witnesses = combinations(range(n), b)
            packing = any(all(len(set(chosen).intersection(scope)) <= 1 for scope in scopes)
                          for chosen in witnesses)
            width = cell_width(n, scopes)
            bound = 1 - 1 / b
            assert width <= bound + 1e-8, (cover, extra, width)
            assert (abs(width - bound) < 1e-8) == packing, (cover, extra, width, packing)
            checked += 1
    print(f'{checked} cover/menu combinations agree with the packing criterion.')


if __name__ == '__main__':
    main()

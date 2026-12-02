"""Small independent LPs for maximum ambiguity and exact checks for the decision rule."""
from fractions import Fraction as F
from itertools import combinations
from math import ceil
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import hstack, vstack, csr_matrix


def ambiguity(n, scopes):
    """Two probability vectors; matching raw joint moments fix each local law."""
    atoms = np.arange(2**n)
    moments = set()
    for scope in scopes:
        for size in range(1, len(scope) + 1):
            for subset in combinations(scope, size):
                moments.add(sum(1 << i for i in subset))
    a = csr_matrix(np.asarray([(atoms & m) == m for m in sorted(moments)], dtype=float))
    one = csr_matrix(np.ones((1, len(atoms))))
    zero = csr_matrix(one.shape)
    eq = vstack((hstack((a, -a)), hstack((one, zero)), hstack((zero, one))))
    target = np.zeros(2 * len(atoms))
    target[0] = -1
    target[len(atoms)] = 1
    result = linprog(target, A_eq=eq, b_eq=[0] * len(moments) + [1, 1],
                     method="highs")
    assert result.success, result.message
    return -result.fun


def color_scopes(n, edges):
    groups = [tuple(3*i+c for c in range(3)) for i in range(n)]
    conflicts = [(3*i+c, 3*j+c) for i, j in edges for c in range(3)]
    return groups + conflicts


def test_frontier():
    checked = 0
    for s in map(lambda i: F(i, 20), range(10, 21)):
        robust, consistent = s*s, (1-s)**2
        for i in range(21):
            loss = F(i, 20)
            for j in range(21-i):
                gain = F(j, 20)
                obey = 1 if loss <= robust else robust/loss
                assert obey*loss <= robust
                assert (1-obey)*gain <= consistent <= robust
                checked += 1
        obey = 1 if s <= robust else robust/s
        assert (1-obey)*(1-s) == consistent
    return checked


if __name__ == "__main__":
    for n in range(1, 7):
        for k in range(1, n+1):
            scopes = [range(i, i+k) for i in range(n-k+1)]
            expected = 1 - 1 / ceil(n/k)
            assert abs(ambiguity(n, scopes)-expected) < 1e-8
    print("All 21 interval-profile linear programs agree with the formula.")
    print(f"{test_frontier()} rational endpoint decisions verified.")
    for n, omit in [(3, None), (4, (0, 1)), (4, None)]:
        edges = [e for e in combinations(range(n), 2) if e != omit]
        width = ambiguity(3*n, color_scopes(n, edges))
        if n == 4 and omit is None:
            m = 3*len(edges)
            assert width <= 1-1/n - 1/(n*(n*m+1)) + 1e-8
        else:
            assert abs(width-(1-1/n)) < 1e-8
        print(f"n={n} complete graph, omit={omit}, LP width={width:.9f}, cover cap={1-1/n:.9f}")

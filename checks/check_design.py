"""Cross-check the counter-design reduction independently for small CNFs."""
from itertools import combinations, product


def design(formula, n):
    next_var = n + len(formula) + 1
    clauses = []
    for j, clause in enumerate(formula):
        encoded = [-(n+j+1), *clause]
        while len(encoded) > 3:
            fresh = next_var
            next_var += 1
            clauses.append([encoded[0], encoded[1], fresh])
            encoded = [-fresh, *encoded[2:]]
        clauses.append(encoded)
    parts = [[(i, 0), (i, 1)] for i in range(1, next_var)]
    pairs = []
    for j, clause in enumerate(clauses):
        part = [(next_var+j, h) for h in range(len(clause))]
        parts.append(part)
        pairs.extend((w, (abs(lit), int(lit < 0))) for w, lit in zip(part, clause))
    anchor = (next_var+len(clauses), 0)
    parts.insert(0, [anchor])
    menu = [(anchor, (n+j+1, 0)) for j in range(len(formula))]
    return parts, pairs, menu


def has_packing(parts, pairs):
    conflicts = {v: set() for part in parts for v in part}
    for v, w in pairs:
        conflicts[v].add(w)
        conflicts[w].add(v)

    def visit(i, selected):
        if i == len(parts):
            return True
        return any(visit(i+1, selected | {v}) for v in parts[i]
                   if conflicts[v].isdisjoint(selected))

    return visit(0, set())


def check(formula, n):
    parts, pairs, menu = design(formula, n)
    count = 0
    for size in range(len(formula) + 1):
        for selected in combinations(range(len(formula)), size):
            sat = any(all(any(bool(values[abs(lit)-1]) == (lit > 0) for lit in formula[j])
                          for j in selected)
                      for values in product(range(2), repeat=n))
            observed = has_packing(parts, pairs + [menu[j] for j in selected])
            assert sat == observed, (formula, selected)
            count += 1
    return count


if __name__ == "__main__":
    cases = [([[], [1]], 1),
             ([[1], [-1], [1, -1]], 1),
             ([[1, 2, 3], [-1], [-2], [-3]], 3),
             ([[1, -2, 3, 4], [-1], [2], [-3], [-4]], 4),
             ([[1, 2], [1, -2], [-1, 2], [-1, -2]], 2)]
    total = sum(check(f, n) for f, n in cases)
    print(f"{total} counter designs agree with direct Boolean satisfiability.")

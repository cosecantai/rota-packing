"""Finite tests for packing-square-root.md.

The first test is exhaustive on all nonempty subsets of the three nonzero
binary two-vectors for two rows. Larger examples use a fixed random seed.
The LP candidate is accepted only after exact rational verification.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random
import numpy as np
from scipy.optimize import linprog
from check_original_walks import rank


def subsets(S):
    v = tuple(S)
    for k in range(len(v) + 1):
        yield from combinations(v, k)


def flat_capacity(rows, n):
    # Flats of the restriction, including the empty flat.
    all_tokens = set(x for R in rows for x in R)
    best = min(map(len, rows))
    flats = set()
    for size in range(n):
        for B in combinations(all_tokens, size):
            if rank(B) != size:
                continue
            F = frozenset(x for x in all_tokens if rank(B + (x,)) == size)
            if F in flats:
                continue
            flats.add(F)
            counts = sorted(sum(x not in F for x in R) for R in rows)
            for s in range(size + 1, n + 1):
                best = min(best, sum(counts[:s]) // (s - size))
    return best, len(flats)


def spread_capacity(rows, n):
    # Optimize the total fractional number of disjoint independent transversals.
    reps = [
        X
        for X in product(*(range(len(R)) for R in rows))
        if rank([R[j] for R, j in zip(rows, X)]) == n
    ]
    if not reps:
        return 0, 0, False
    P = np.array(
        [[X[i] == j for X in reps] for i, R in enumerate(rows) for j in range(len(R))],
        dtype=int,
    )
    ans = linprog(
        -np.ones(len(reps)),
        A_ub=P,
        b_ub=np.ones(P.shape[0]),
        bounds=(0, None),
        method="highs",
    )
    assert ans.success
    r = [Fraction(float(a)).limit_denominator(10**6) for a in ans.x]
    dual = [Fraction(-float(a)).limit_denominator(10**6) for a in ans.ineqlin.marginals]
    assert min(r) >= 0 and min(dual) >= 0
    assert all(q <= 1 for q in P @ np.array(r, dtype=object))
    assert all(q >= 1 for q in P.T @ np.array(dual, dtype=object))
    assert sum(r) == sum(dual)
    return sum(r) // 1, len(reps), any(a.denominator > 1 for a in r)


def test_spread(rng, count):
    for n in range(2, 6):
        if n == 2:
            cases = product(list(subsets(range(1, 4)))[1:], repeat=2)
        else:
            cases = [
                tuple(
                    tuple(rng.choices(range(1, 1 << n), k=rng.randrange(1, 5)))
                    for i in range(n)
                )
                for _ in range(100)
            ]
        for rows in cases:
            k, N = flat_capacity(rows, n)
            actual, m, fractional = spread_capacity(rows, n)
            assert k == actual, (k, actual, rows)
            count["LP instances"] += 1
            count["rationally verified fractional optima"] += fractional
            count["transversals"] += m
            count["flats"] += N
            count["capacity >=2"] += k >= 2
            count["capacity zero"] += k == 0


def test_hall(rng, count):
    for u in range(2, 8):
        for v in range(u, u + 3):
            for t in range(60):
                adj = [set(rng.sample(range(v), rng.randint(1, v))) for i in range(u)]
                for S in subsets(range(u)):
                    if not S:
                        continue
                    Y = set().union(*(adj[i] for i in S))
                    if len(Y) >= len(S):
                        continue
                    # Check minimality against every proper subset.
                    if any(
                        len(set().union(*(adj[i] for i in U))) < len(U)
                        for U in subsets(S)
                        if len(U) < len(S)
                    ):
                        continue
                    assert len(Y) == len(S) - 1
                    found = {S[0]}
                    edges = []
                    targets = set()
                    while True:
                        old = len(found) + len(targets)
                        for i in sorted(found):
                            for y in sorted(adj[i] - targets):
                                edges.append((i, y))
                                targets.add(y)
                        for i in S:
                            if i not in found and (adj[i] & targets):
                                found.add(i)
                                edges.append((i, min(adj[i] & targets)))
                        if old == len(found) + len(targets):
                            break
                    assert len(edges) == 2 * len(S) - 2
                    assert len(found) == len(S) and targets == Y
                    count["minimal connected deficiencies"] += 1


def test_deletion_margin(rng, count):
    for R in range(3, 7):
        for rep in range(100):
            e = rng.randrange(2, R + 1)
            Y = [1 << i for i in range(R - e)]
            rows = [rng.sample(range(1, 1 << R), rng.randint(1, 5)) for i in range(e)]
            # Use a random coordinate contraction and discard the loop occurrences.
            projected = [tuple(x >> (R - e) for x in L if x >> (R - e)) for L in rows]
            for L in rows:
                assert rank(Y + L) == len(Y) + rank([x >> (R - e) for x in L])
            for s in range(1, min(e, 3) + 1):
                for indices in combinations(range(e), s):
                    choices = [projected[i] for i in indices]
                    # Enumerate the rank-raising columns in a small instance.
                    es = sum(choices, ())
                    if len(es) > 10:
                        continue
                    mincut = min((len(es) - len(S)) for S in subsets(es) if rank(S) < s)
                    W = set(es)
                    witness = min(
                        sum(x not in F for x in es)
                        for B in subsets(W)
                        if len(B) < s
                        for F in [{x for x in W if rank(B + (x,)) == rank(B)}]
                    )
                    assert mincut == witness
                    count["rank loss / flat counts"] += 1


if __name__ == "__main__":
    rng = Random(2362377)
    count = Counter()
    test_spread(rng, count)
    test_hall(rng, count)
    test_deletion_margin(rng, count)
    for key in count:
        print(key, count[key])

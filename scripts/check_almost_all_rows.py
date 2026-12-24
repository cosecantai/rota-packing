"""Finite identities for almost-all-rows.md, with exact arithmetic.

The tests concern the algebra, switch counting, telescoping and matroid
reduction. They do not simulate the asymptotic process or bound its tails.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from random import Random

from check_original_walks import basis, rank, supports


def solve(A):
    n = len(A)
    for j in range(n):
        s = next(i for i in range(j, n) if A[i][j])
        A[s], A[j] = A[j], A[s]
        A[j] = [x / A[j][j] for x in A[j]]
        for i in range(n):
            if i != j:
                A[i] = [x - A[i][j] * y for x, y in zip(A[i], A[j])]
    return [row[-1] for row in A]


def test_balance(rng):
    count = Counter()
    for n in range(5, 14):
        for d in range((3 * n + 3) // 4, n):
            for _ in range(12):
                miss = n - d
                J = [{(i + t) % n for t in range(miss)} for i in range(n)]
                for i in rng.sample(range(n), n // 4):
                    a = rng.choice(sorted(J[i]))
                    b = rng.choice(sorted(set(range(n)) - J[i]))
                    if (
                        sum(b in js for js in J) < miss + 1
                        and sum(a in js for js in J) >= miss
                    ):
                        J[i].remove(a)
                        J[i].add(b)
                A = [[F(j not in J[i], d) for j in range(n)] for i in range(n)]
                w = list(zip(*A))
                eta = [sum(col) - 1 for col in w]
                delta = max(map(abs, eta))
                assert delta <= F(1, d)
                # Add J, projection on the constants, to invert the full matrix.
                sys = [
                    [
                        (1 + eta[j]) * (i == j)
                        - sum(a * b for a, b in zip(w[i], w[j]))
                        + F(1, n)
                        for j in range(n)
                    ]
                    + [eta[i]]
                    for i in range(n)
                ]
                v = solve(sys)
                assert sum(v) == 0
                u = [sum(a * b for a, b in zip(row, v)) for row in A]
                P = [
                    [p * (1 - v[j] + u[i]) for j, p in enumerate(row)]
                    for i, row in enumerate(A)
                ]
                assert all(sum(arr) == 1 for arr in [*P, *zip(*P)])
                q = int(d / (1 + 4 * delta))
                assert q >= 1
                assert all(0 <= q * p <= 1 for row in P for p in row)
                count["balanced matrices"] += 1
                count["nonconstant degrees"] += bool(delta)
                # A random signed sum for the local operator identity.
                S = rng.sample(range(n), rng.randrange(n + 1))
                signs = [rng.choice([-1, 1]) if i in S else 0 for i in range(n)]
                lhs = sum(
                    sum(s * (p - F(1, n)) for s, p in zip(signs, col)) ** 2 for col in w
                )
                rhs = sum(
                    signs[i] * signs[j] * (F(n - len(J[i] | J[j]), d * d) - F(1, n))
                    for i in S
                    for j in S
                )
                assert lhs == rhs
    return count


def test_switches():
    count = Counter()
    for n in (2, 3, 4):
        for q in range(1, n + 1):
            for rows in product(list(combinations(range(n), q)), repeat=n):
                if any(sum(y in row for row in rows) != q for y in range(n)):
                    continue
                count["regular subgraphs"] += 1
                match = [
                    M
                    for M in permutations(range(n))
                    if all(y in rows[i] for i, y in enumerate(M))
                ]
                assert match
                classes = Counter()
                for M in match:
                    for b in range(2, n + 1):
                        for seq in permutations(range(n), b):
                            after = list(M)
                            pairs = list(zip(seq, seq[1:] + seq[:1]))
                            if not all(M[v] in rows[u] for u, v in pairs):
                                continue
                            for u, v in pairs:
                                after[u] = M[v]
                            x = seq[0]
                            rev = (x,) + seq[:0:-1]
                            assert all(
                                after[v] == M[u] for u, v in zip(rev, rev[1:] + rev[:1])
                            )
                            count["oriented switches"] += 1
                            for z in [-1, *sorted(set(range(n)) - set(seq))]:
                                freeze = None if z == -1 else (z, M[z])
                                classes[x, M[x], b, freeze] += 1
                                classes[x, after[x], b, freeze] -= 1
                                count["switches with conditioning"] += 1
                assert not any(classes.values())
    return count


def test_telescoping():
    count = Counter()
    for n in range(3, 61):
        a = [F(i * i + 3, i + 7) for i in range(n + 1)]
        r = [F(0)] * (n + 1)
        e = F(0)
        c = F(0)
        for d in range(n, 1, -1):
            r[d] = a[d] + sum(r[s] * F(d, s * (s - 1)) for s in range(d + 1, n + 1))
            assert r[d] == a[d] + sum(a[s] / s for s in range(d + 1, n + 1))
            assert e == sum(a[s] * F(d, s - 1) for s in range(d + 1, n + 1))
            assert c == sum(
                a[s] * F(d * (d - 1), (s - 1) * (s - 2)) for s in range(d + 1, n + 1)
            )
            e = e * F(d - 1, d) + a[d]
            c = c * F(d - 2, d) + a[d]
            count["telescoping triples"] += 1
    return count


def match(adj):
    inv = {}

    def visit(x, seen):
        for y in adj[x]:
            if y in seen:
                continue
            seen.add(y)
            if y not in inv or visit(inv[y], seen):
                inv[y] = x
                return True
        return False

    if all(visit(x, set()) for x in range(len(adj))):
        return {x: y for y, x in inv.items()}
    return None


def test_matroids(rng):
    count = Counter()
    for n in range(3, 14):
        for case in range(18):
            # Mats[x][i][y] represents the entry y of row i in column x.
            mats = [[[*basis(n, rng)] for i in range(n)] for x in range(n)]
            if case % 3 == 0:
                mats = [mats[0]] * n
            if case % 3 == 1:
                mats = [
                    [rng.sample([1 << j for j in range(n)], n) for i in range(n)]
                    for x in range(n)
                ]
            taken = [[] for x in range(n)]
            live = [[list(range(n)) for x in range(n)] for i in range(n)]
            count["matroid arrays"] += 1
            for i in range(n):
                maps = {}
                for x in range(n):
                    for j in range(i + 1, n):
                        D = taken[x] + [mats[x][j][y] for y in live[j][x]]
                        f = supports(D)
                        adj = [
                            [live[j][x][t - i] for t in f(mats[x][i][y]) if t >= i]
                            for y in live[i][x]
                        ]
                        pi = match(adj)
                        assert pi
                        psi = {y: pi[z] for z, y in enumerate(live[i][x])}
                        maps[x, j] = psi
                        for y, z in psi.items():
                            assert (
                                rank(
                                    taken[x]
                                    + [mats[x][i][y]]
                                    + [mats[x][j][w] for w in live[j][x] if w != z]
                                )
                                == n
                            )
                            count["replacement tests"] += 1
                # Any matched row tests the reduction. Greedy tie breaking
                # here is deliberately not the asymptotic random rule.
                M = match(live[i])
                if M is None:
                    count["stopped without matching"] += 1
                    break
                assert len(set(M.values())) == n
                for x, y in M.items():
                    taken[x].append(mats[x][i][y])
                    assert rank(taken[x]) == i + 1
                    for j in range(i + 1, n):
                        live[j][x].remove(maps[x, j][y])
                        assert len(live[j][x]) == n - i - 1
                        assert rank(taken[x] + [mats[x][j][w] for w in live[j][x]]) == n
                    count["independent column updates"] += 1
    return count


if __name__ == "__main__":
    rng = Random(33017071)
    print(test_balance(rng))
    print(test_switches())
    print(test_telescoping())
    print(test_matroids(rng))

"""Exact binary tests for original-column exchange walks."""

from collections import Counter
from random import Random


def rank(V):
    piv = {}
    for x in V:
        while x:
            b = x.bit_length()
            if b not in piv:
                piv[b] = x
                break
            x ^= piv[b]
    return len(piv)


def replace(col, i, x):
    return col[:i] + (x,) + col[i + 1 :]


def indices(T, i, n, rng):
    rest = [j for j in range(n) if i != j]
    rng.shuffle(rest)
    chosen = []
    for j in rest + [i]:
        if rank([T[h] for h in chosen + [j]]) > len(chosen):
            chosen.append(j)
    return chosen


def supports(B):
    basis = {}
    for i, v in enumerate(B):
        x, w = v, 1 << i
        while x:
            b = x & -x
            if b not in basis:
                basis[b] = x, w
                break
            y, z = basis[b]
            x, w = x ^ y, w ^ z
        assert x

    def decompose(x):
        w = 0
        while x:
            y, z = basis[x & -x]
            x, w = x ^ y, w ^ z
        return [i for i in range(len(B)) if (w >> i) & 1]

    return decompose


def bijection(X, t, i, rng):
    n = len(X)
    J = indices(X[t], i, n, rng)
    D = [X[t][j] for j in J]
    for j in range(n):
        if rank(D + [1 << j]) > len(D):
            D.append(1 << j)
            J.append(n + j)
    assert len(D) == n
    f = supports(D)
    neigh = [[J[j] for j in f(V[i])] for V in X]
    for A in neigh:
        rng.shuffle(A)
    rev = {}

    def add(s, seen):
        for j in neigh[s]:
            if j in seen:
                continue
            seen.add(j)
            if j not in rev or add(rev[j], seen):
                rev[j] = s
                return True
        return False

    for s in range(n):
        assert add(s, set())
    phi = [None] * n
    for j, s in rev.items():
        phi[s] = j
    assert phi[t] < n
    assert len(rev) == len(X)
    return phi


def walks(X, rng):
    n = len(X)
    r = list(map(rank, X))
    assert all(rank(V) == n for V in zip(*X))
    pi = [[bijection(X, t, i, rng) for i in range(n)] for t in range(n)]
    start = set()
    nxt = {}
    expect = 0
    for t, T in enumerate(X):
        for i in range(n):
            essential = rank(T[:i] + T[i + 1 :]) < r[t]
            if not essential:
                expect += n - r[t]
            for s, S in enumerate(X):
                if t == s:
                    continue
                j = pi[t][i][s]
                Q = replace(T, i, S[i])
                rQ = rank(Q)
                if not essential and j >= n:
                    assert rQ == r[t] + 1
                    start.add((t, s, i))
                if rQ >= r[t]:
                    continue
                assert essential and j < n and j != i
                u = pi[t][j].index(i)
                assert u != t
                assert rank(Q[:j] + Q[j + 1 :]) == r[t] - 1
                assert rank(replace(Q, j, X[u][j])) == r[t]
                nxt[s, t, i] = t, u, j
    assert len(start) == expect
    assert len(set(nxt.values())) == len(nxt)
    assert start.isdisjoint(nxt.values())
    used = set()
    for p in sorted(start):
        P = []
        pairs = set()
        while True:
            assert p not in used
            used.add(p)
            s, t, i = p
            e = (min(s, t), max(s, t), i)
            assert e not in pairs
            pairs.add(e)
            P.append(p)
            if p not in nxt:
                break
            p = nxt[p]
        yield P


def replay(X, P, unroll=False):
    orig = [s for s, t, i in P] + [P[-1][1]] if unroll else range(len(X))
    V = list(X[s] for s in orig)
    score = sum(map(rank, V))
    gains = []
    for k, (s, t, i) in enumerate(P):
        if unroll:
            s, t = k, k + 1
        V[s], V[t] = replace(V[s], i, V[t][i]), replace(V[t], i, V[s][i])
        gains.append(sum(map(rank, V)) - score)
    if unroll:
        assert all(d == 0 for d in gains[:-1]) and gains[-1] in (1, 2)
    return gains


def generate(n, rng, mode):
    if mode == 0:
        return tuple(
            zip(*(rng.sample([1 << i for i in range(n)], n) for _ in range(n)))
        )
    if mode == 1:
        return tuple(zip(*(basis(n, rng) for _ in range(n))))
    return make(n, rng)


def basis(n, rng):
    W = []
    while len(W) < n:
        x = rng.randrange(1, 1 << n)
        if rank(W + [x]) > len(W):
            W.append(x)
    return W


def make(n, rng):
    while True:
        X = [[0] * n for _ in range(n)]
        for i in range(n):
            rc = {0}
            for j in [*range(1, n), 0]:
                cc = {0}
                for z in X[j][:i]:
                    cc.update([x ^ z for x in cc])
                c = (
                    cc - rc
                    if i == n - 1 and j == 0
                    else set(range(1, 1 << n)) - rc - cc
                )
                if not c:
                    break
                z = X[j][i] = rng.choice(list(c))
                rc.update([x ^ z for x in rc])
            else:
                continue
            break
        else:
            return tuple(map(tuple, X))


if __name__ == "__main__":
    rng = Random(730499)
    count = Counter()
    bad = None
    for n in range(2, 9):
        for mode in range(3):
            for _ in range(80):
                X = generate(n, rng, mode)
                count["arrays"] += 1
                for P in walks(X, rng):
                    count["paths"] += 1
                    V = [s for s, t, i in P] + [P[-1][1]]
                    gain = replay(X, P)
                    replay(X, P, True)
                    if len(V) == len(set(V)):
                        assert gain[-1] > 0
                    else:
                        count["revisit"] += 1
                        if gain[-1] <= 0:
                            count["failed"] += 1
                            if mode == 2 and bad is None:
                                bad = X, P, gain
                    count["max length"] = max(count["max length"], len(P))
    print(count)
    print("one-defect failure", bad)

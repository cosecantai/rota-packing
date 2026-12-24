"""Exact mechanism checks for packing-full-columns.md.

Run with python3 -B.  The finite examples do not verify asymptotic estimates.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import prod
from random import Random

from check_original_walks import basis, rank, supports
from check_almost_all_rows import match


def perm_weight(W, M):
    return prod(row[y] for row, y in zip(W, M))


def weighted_checks(rng, count):
    for n in range(3, 6):
        nreal = n - 2
        for _ in range(4):
            perms = [rng.sample(range(n), n) for _ in range(4 * n)]
            W = [[sum(p[x] == y for p in perms) for y in range(n)] for x in range(n)]
            # W/(4n) is doubly stochastic. Use unnormalized weights here.
            assert all(sum(z) == 4 * n for z in [*W, *zip(*W)])
            law = {M: perm_weight(W, M) for M in permutations(range(n))}
            law = {M: w for M, w in law.items() if w}
            for M, w in law.items():
                for k in range(2, n + 1):
                    for seq in permutations(range(n), k):
                        new = list(M)
                        for a, b in zip(seq, seq[1:] + seq[:1]):
                            new[a] = M[b]
                        rev = (seq[0],) + seq[:0:-1]
                        if tuple(new) not in law:
                            continue
                        assert all(
                            new[b] == M[a] for a, b in zip(rev, rev[1:] + rev[:1])
                        )
                        fwd = prod(W[x][new[x]] for x in seq)
                        back = prod(W[x][M[x]] for x in rev)
                        assert w * fwd == law[tuple(new)] * back
                        count["weighted switches"] += 1

            # The likelihood for an ordered prefix with the clipped denominator
            # is exact, including when sampling terminates early.
            T = set(range(n - 1))
            M0 = next(iter(law))
            for frozen in [(), ((0, M0[0]),)]:
                restricted = {
                    M: w for M, w in law.items() if all(M[x] == y for x, y in frozen)
                }
                found = defaultdict(Counter)
                cap = F(3, 2)
                for M, w in restricted.items():
                    U = set(M[nreal:])
                    B = T & U
                    for a in range(3):
                        for prefix in permutations(sorted(B), a):
                            prob = F(w)
                            live = set(B)
                            for y in prefix:
                                prob /= max(cap, len(live))
                                live.remove(y)
                            found[prefix][M] = prob
                for prefix, weights in found.items():
                    direct = {}
                    for M, w in restricted.items():
                        U = set(M[nreal:])
                        if set(prefix) <= U:
                            direct[M] = F(w) / prod(
                                max(cap, len(T & U) - i) for i in range(len(prefix))
                            )
                    assert direct == weights
                    count["dummy posterior identities"] += 1


def replay_checks(count):
    # A small sequential process, with coordinate histories and dependent
    # unobserved choices. Its actual probabilities are deliberately nonuniform.
    n = 4
    active = [(0, 2), (0, 1, 2), (1, 2), (0, 1)]

    def live(j, h):
        L = list(range(n))
        for y in h:
            L.pop((y + len(L) + j) % len(L))
        return L

    def uniform_options(i, J, hist):
        seq = [live(j, hist[j]) for j in active[i] if j in J]
        return [x for x in product(*seq) if len(set(x)) == len(x)]

    def update(i, hist, m):
        return {j: (hist[j] + (m[j],) if j in m else hist[j]) for j in hist}

    for size in (1, 2, 3):
        for J in combinations(range(3), size):
            actual = Counter()

            def walk(i, hist, prob, ratios, cond, local, route):
                if i == len(active):
                    assert prob == ratios * cond * local
                    actual[route] = prob
                    count["successful likelihood identities"] += 1
                    return
                opts = uniform_options(i, (0, 1, 2), hist)
                local_opts = uniform_options(i, J, hist)
                if not opts:
                    count["dead histories"] += 1
                    return
                masses = Counter()
                # Depend on the nonlocal parts of the past too.
                for x in opts:
                    masses[x] = prod(
                        1 + (y + sum(map(sum, hist.values())) + 2 * j) % 5
                        for j, y in enumerate(x)
                    )
                tot = sum(masses.values())
                buckets = Counter()
                for x, w in masses.items():
                    short = tuple(y for y, j in zip(x, active[i]) if j in J)
                    assert short in local_opts
                    buckets[short] += w
                # Sometimes kill a history immediately, as a coin test would.
                survive = F(20 - (sum(map(sum, hist.values())) % 3), 20)
                for x, w in masses.items():
                    short = tuple(y for y, j in zip(x, active[i]) if j in J)
                    mass = buckets[short]
                    p = survive * F(w, tot)
                    L = F(1, len(local_opts))
                    r = survive * F(mass, tot) / L
                    walk(
                        i + 1,
                        update(i, hist, dict(zip(active[i], x))),
                        prob * p,
                        ratios * r,
                        cond * F(w, mass),
                        local * L,
                        route + (x,),
                    )

            walk(0, {j: () for j in range(3)}, F(1), F(1), F(1), F(1), ())
            assert 0 < sum(actual.values()) < 1
            if size == 1 and J == (0,):
                first = dict(actual)
            else:
                assert actual == first
            count["reference laws"] += 1


def binary_full(R, rng):
    return list(basis(R, rng))


def binary_checks(rng, count):
    for R in range(3, 9):
        for case in range(130):
            late = rng.randrange(1, min(4, R))
            early = R - late

            def row():
                if case % 3 == 0:
                    return rng.sample([1 << t for t in range(R)], R)
                return binary_full(R, rng)

            sets = [rng.sample(row(), rng.randrange(1, R + 1)) for i in range(early)]
            late_lists = [row() for i in range(late)]
            proposals = [rng.sample(L, rng.randrange(1, 3)) for L in late_lists]
            full = []
            accepted = []
            for i, P in enumerate(proposals):
                group = []
                for x in P:
                    if x not in late_lists[i]:
                        continue
                    for j in range(i + 1, late):
                        f = supports(full + late_lists[j])
                        adj = [
                            [k - len(full) for k in f(y) if k >= len(full)]
                            for y in late_lists[i]
                        ]
                        perm = match(adj)
                        assert perm
                        k = perm[late_lists[i].index(x)]
                        late_lists[j].pop(k)
                        assert rank(full + [x] + late_lists[j]) == R
                        count["late live updates"] += 1
                    group.append(x)
                    late_lists[i].remove(x)
                    full.append(x)
                    assert rank(full) == len(full)
                    count["accepted elements"] += 1
                accepted.append(group)
            protected = True
            for s in range(1, early + 1):
                for Q in combinations(sets, s):
                    U = sum(Q, [])
                    if 2 * s > R:
                        protected &= rank(U) >= s + late
                    else:
                        protected &= rank(U + full) >= s + len(full)

            def independent_reps(i, X):
                if i == len(sets):
                    return True
                return any(
                    rank(X + [x]) == len(X) + 1 and independent_reps(i + 1, X + [x])
                    for x in sets[i]
                )

            for choice in product(*accepted):
                Y = list(choice)
                assert rank(Y) == late
                rado = all(
                    rank(Y + sum(Q, [])) >= late + s
                    for s in range(1, early + 1)
                    for Q in combinations(sets, s)
                )
                verdict = independent_reps(0, Y)
                assert rado == verdict
                count["one-per-hole choices"] += 1
                if protected:
                    assert verdict
                    count["protected choices"] += 1
                elif not verdict:
                    count["failed rank tests"] += 1


def padding_checks(rng, count):
    # Verify the covering reduction with random partial solutions.
    for n in range(2, 10):
        for case in range(24):
            N = n + rng.randrange(1, 4)
            arrays = [[binary_full(n, rng) for i in range(n)] for j in range(N)]
            if case % 2 == 0:
                arrays = [arrays[0]] * N
            cols = [[] for j in range(N)]
            covered = set()
            chosen = [{} for j in range(N)]
            for i in range(n):
                graph = []
                for j in range(N):
                    tokens = arrays[j][i] + [1 << a for a in range(n, N)]
                    graph.append(
                        [
                            a
                            for a, x in enumerate(tokens)
                            if rank(cols[j] + [x]) == i + 1
                        ]
                    )
                    rng.shuffle(graph[-1])
                M = match(graph)
                if not M:
                    break
                for j, a in M.items():
                    if a >= n:
                        cols[j].append(1 << a)
                    else:
                        cols[j].append(arrays[j][i][a])
                        chosen[j][i] = a
                        covered.add((i, a))
            else:
                assert len(covered) == n * n
                for j, C in enumerate(chosen):
                    S = [arrays[j][i][x] for i, x in C.items()]
                    assert rank(S) == len(S)
                    for i in range(n):
                        if i in C:
                            continue
                        a = next(
                            a
                            for a, x in enumerate(arrays[j][i])
                            if rank(S + [x]) == len(S) + 1
                        )
                        S.append(arrays[j][i][a])
                        C[i] = a
                        count["covering extensions"] += 1
                    assert rank(S) == n
                assert {(i, a) for C in chosen for i, a in C.items()} == covered
                count["padded coverings"] += 1


if __name__ == "__main__":
    rng = Random(22783)
    count = Counter()
    weighted_checks(rng, count)
    replay_checks(count)
    binary_checks(rng, count)
    padding_checks(rng, count)
    for key in count:
        print(key, count[key])

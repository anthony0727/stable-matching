"""Deterministic finite checks for budget.py. Run: python3.13 -B check.py."""
from itertools import permutations
from random import Random
import sys

import budget as b


if not __debug__:
    raise RuntimeError('use an interpreter with assertions enabled')


def brute(P, R, E):
    """Perfect stable assignments by direct search, without DA or posets."""
    n = len(P)
    edges = [set() for _ in P]
    for i, j in E:
        edges[i].add(j)
    order = sorted(range(n), key=lambda i: len(edges[i]))
    w = [-1] * n
    v = [-1] * n
    answer = set()

    def go(k):
        if k == n:
            if all(P[i].index(j) >= P[i].index(w[i]) or
                   R[j].index(i) >= R[j].index(v[j]) for i, j in E):
                answer.add(tuple(w))
            return
        i = order[k]
        for j in edges[i]:
            if v[j] < 0:
                w[i], v[j] = j, i
                go(k + 1)
                v[j] = -1

    go(0)
    return answer


def perm(X):
    return tuple(j for _, j in sorted(X))


def expands_to(P, events, expected):
    """Independently recover every matching indexed by an ideal."""
    if events is None:
        assert not expected
        return
    assert events.count() == len(expected)
    choices = [perm(events.bottom)] + [perm(M) for M in events.marks]
    states = set()
    for I in range(1 << len(events.before)):
        if any(pred & ~I and I & (1 << i) for i, pred in enumerate(events.before)):
            continue
        selected = [choices[0]] + [choices[i + 1] for i in b.indices(I)]
        w = tuple(max(c, key=P[i].index) for i, c in enumerate(zip(*selected)))
        assert w not in states
        states.add(w)
    assert states == expected


def random_tests():
    rng = Random(12222026)
    posets = 0
    for t in range(12):
        for _ in range(25):
            rows = []
            for i in range(t):
                r = 0
                for j in range(i):
                    if rng.randrange(4) == 0:
                        r |= (1 << j) | rows[j]
                rows.append(r)
            expected = sum(all(not I & (1 << i) or not r & ~I
                               for i, r in enumerate(rows)) for I in range(1 << t))
            assert b.ideal_count(rows) == expected
            posets += 1
    assert b.ideal_count([0] * 120) == 2**120
    assert b.ideal_count([(1 << i) - 1 for i in range(40)]) == 41
    print('ideal recurrence:', posets, 'random posets plus 120-antichain and 40-chain')
    runs = pins = losses = 0
    for n in range(2, 7):
        F = b.pairs(n)
        for _ in range(80):
            P = [rng.sample(range(n), n) for _ in range(n)]
            R = [rng.sample(range(n), n) for _ in range(n)]
            H = {(i, j) for i in range(n) for j in range(n) if rng.randrange(4)}
            for G in (H, F):
                S = brute(P, R, G)
                expands_to(P, b.stable_events(P, R, G), S)
                lo, hi = b.da(P, R, G), b.da(P, R, G, True)
                assert (len(lo) == n and hi == lo) == (len(S) == 1)
                runs += 1
                if G:
                    e = rng.choice(sorted(G))
                    expands_to(P, b.stable_events(P, R, G, e),
                               {w for w in S if w[e[0]] == e[1]})
                    pins += 1
            x = rng.randrange(n)
            k = rng.randrange(n - 1)
            z, y = P[x][k:k + 2]
            U = [row[:] for row in P]
            U[x][k:k + 2] = [y, z]
            T = brute(U, R, F)
            for V, pinned, other, difference in ((P, z, y, S - T), (U, y, z, T - S)):
                X = b.lost(V, R, (x, pinned), other)
                assert (X is None and not difference) or (X is not None and perm(X) in difference)
                losses += 1
    print('direct permutation checks:', runs, 'markets,', pins, 'pins,', losses, 'loss tests')


def tracks():
    for words, counts in [(b.A4, [1, 2]), (b.A5, [1, 2, 4, 5]),
                          (b.A6, [1, 2, 4, 6, 8, 10, 12]), (b.B3, [1]),
                          (b.B4, [1, 2, 3]), (b.B5, [1, 2, 4, 6, 8, 10]),
                          (b.B6, [1, 2, 4, 5, 7, 14])]:
        W = b.track(words)
        assert len(W) == len(counts)
        before, moved = [], []
        for t, expected in enumerate(counts):
            P, R = b.histories(W[:t + 1])
            E = {(i, j) for i, row in enumerate(P) for j in row}
            assert len(brute(P, R, E)) == expected
            if t:
                S = {i for i, j in enumerate(W[t]) if j != W[t - 1][i]}
                assert len(S) >= 2
                row = 0
                for i, T in enumerate(moved):
                    if S & T:
                        row |= before[i] | (1 << i)
                moved.append(S)
                before.append(row)
            assert b.ideal_count(before) == expected
    for u, expected in [(1, ['1302', '2310', '3012']), (2, ['2301', '2310', '3201', '3210']),
                        (4, ['2301', '2310', '3012'])]:
        N = {i: i + 1 for i in range(u - 1)}
        N.update({i: u + (i - u + 1) % (4 - u) for i in range(u, 4)})
        assert [''.join(map(str, w)) for w in permutations(range(4))
                if all(i != j and N.get(i) != j for i, j in enumerate(w))] == expected
    print('all track prefixes: ideal counts and directly enumerated stable sets agree')
    print('size-four masks: all three lists reproduced')


def witness(n, m, direct=False):
    C = b.construct(n, m)
    A, B, R, D, e, f = C.P, C.second(), C.R, C.D, C.e, C.f
    assert len(D) == m
    M, N, Q = b.controls(C)
    a = e[0] + 1
    assert M == {(i, i) for i in range(n)}
    assert N == ({(i, i + 1) for i in range(a - 1)} |
                 {(i + 1, i) for i in range(a, n - 1)} | {e, (a, 0)})
    assert Q == (N - {(1, 2), (a, 0)}) | {f, (a, 2)}
    events = b.changing_events(C, Q)
    assert events is not None
    assert len(b.verify_certificate(C, events)) == len(events.before)
    value = events.count()
    expected = b.closed(n, m)
    assert value > 0 and (expected is None or value == expected), (n, m, value, expected)
    if direct:
        # Check all projected lists and both DA orientations again in B.
        H = b.pairs(n) - D
        for G in [H - {e}, H] + [H | {h} for h in D]:
            assert [[j for j in row if (i, j) in G] for i, row in enumerate(A)] == [
                [j for j in row if (i, j) in G] for i, row in enumerate(B)]
            assert b.da(A, R, G) == b.da(B, R, G) == b.da(B, R, G, True)
        old = brute(A, R, D)
        assert old == brute(B, R, D) == brute(B, R, b.blockers(B, R, Q))
        assert brute(A, R, b.blockers(A, R, Q)) == set()
        expands_to(B, events, old)
        if n == 7:
            assert brute(A, R, b.pairs(n)) == brute(B, R, b.pairs(n))
    return value


def budgets():
    total = 0
    for n in range(1, 10):
        peak = 0
        table = {7: [1] * 2 + [2] * 12,
                 8: [1, 1, 2, 2, 4, 4, 5] + [6] * 14 + [5],
                 9: [1, 1, 2, 2, 4, 4, 8, 8, 12, 12, 16, 16] + [20] * 18 + [12, 12]}.get(n, [])
        for m in range(n * n + 1):
            i = m - n - 1
            expected = table[i] if 0 <= i < len(table) else 0
            peak = max(peak, expected)
            assert b.closed(n, m) == expected and b.closed(n, m, True) == peak
            if expected:
                witness(n, m, True)
                total += 1
    print('n <= 9: all exact/at-most table entries,', total, 'positive witnesses with direct counts')
    total = extras = 0
    for n in range(10, 21):
        end = 2 * n + 4 + n % 2
        peak = 0
        for m in range(n + 1, end + 1):
            value = witness(n, m, direct=n <= 12)
            peak = max(peak, value)
            assert b.closed(n, m, True) == peak == value
            total += 1
        cap = n * n - 6 * n + 14
        assert b.closed(n, cap + 1) == 0 and b.closed(n, cap + 1, True) is None
        for m in (end + 1, (end + 1 + cap) // 2, cap):
            assert b.closed(n, m) is None
            value = witness(n, m)
            assert value == (12 << ((n - 9) // 2) if n % 2 else 5 << ((n - 8) // 2))
            extras += 1
    print('10 <= n <= 20:', total, 'explicit positive budgets and', extras, 'additional lower witnesses')
    for n, m in [(7, 21), (8, 29), (8, 30), (9, 39), (9, 40), (9, 41),
                 (10, 21), (10, 23), (11, 24), (11, 26), (100, 200), (100, 201)]:
        value = witness(n, m)
        print(f'n={n:3} m={m:3}  exact={value:<15} at-most={b.closed(n, m, True)}')


def rejection_tests():
    def rejected(fun, *args):
        try:
            fun(*args)
        except ValueError:
            return
        raise AssertionError('invalid input accepted')

    rejected(b.closed, 2, 5)
    rejected(b.construct, 7, 22)
    rejected(b.histories, b.track('2301 2301'))
    rejected(b.ideal_count, [1])
    rejected(b.ideal_count, [0, 1, 2])
    C = b.construct(11, 24)
    ev = b.changing_events(C, b.controls(C)[-1])
    ev.before = [0] * len(ev.before)  # the actual comparable events must not separate
    rejected(b.verify_certificate, C, ev)
    C.D.remove(C.g)
    rejected(b.controls, C)
    print('invalid budgets, tracks, orders, certificate and control data rejected')


if __name__ == '__main__':
    print('Python', sys.version.split()[0])
    random_tests()
    tracks()
    budgets()
    rejection_tests()
    print('All finite checks passed.')

"""Forbidden-pair budgets: witnesses, DA checks, event posets and ideal counts.

Zero-based proposer rows, receiver columns. No third-party imports. Normalize a
changed receiver to a proposer by transposing the whole problem. Run with -h
for the command-line interface. Run check.py for reproducible checks.
"""
from argparse import ArgumentParser
from collections import deque
from dataclasses import dataclass
from functools import cache


def require(condition, what):
    if not condition:
        raise ValueError(what)


@dataclass
class Market:
    P: list    # full proposer lists, first profile (f before g)
    R: list    # full receiver lists, common
    D: set
    e: tuple
    f: tuple   # the opening on the changed list
    g: tuple   # the other pair on that list

    def second(self):
        x, z = self.f
        q, y = self.g
        P = [list(row) for row in self.P]
        i = P[x].index(z)
        require(x == q and P[x][i + 1:i + 2] == [y], 'not an adjacent swap')
        P[x][i:i + 2] = [y, z]
        return P


def pairs(n):
    return {(i, j) for i in range(n) for j in range(n)}


def ranks(rows):
    return [{j: k for k, j in enumerate(row)} for row in rows]


def transpose(E):
    return {(j, i) for i, j in E}


def da(P, R, H, reverse=False):
    """One extremal stable matching, also on incomplete graphs."""
    if reverse:
        return transpose(da(R, P, transpose(H)))
    held = {}
    work = deque(range(len(P)))
    rr = ranks(R)
    left = [iter(row) for row in P]
    while work:
        i = work.popleft()
        for j in left[i]:
            if (i, j) not in H:
                continue
            h = held.get(j)
            if h is not None:
                if rr[j][h] < rr[j][i]:
                    continue
                work.append(h)
            held[j] = i
            break
    return {(i, j) for j, i in held.items()}


def blockers(P, R, X):
    n = len(P)
    pr, rr = ranks(P), ranks(R)
    left, right = dict(X), dict(transpose(X))
    require(len(X) == len(left) == len(right), 'not a matching')
    return {(i, j) for i in range(n) for j in range(n)
            if pr[i][j] < pr[i].get(left.get(i), n)
            and rr[j][i] < rr[j].get(right.get(j), n)}


def pin(H, pr, rr, edge):
    """Delete the fixed couple and enforce all induced outsider cutoffs."""
    x, w = edge
    require(edge in H, 'pinned couple must be allowed')
    return {(i, j) for i, j in H if i != x and j != w
            and ((x, j) not in H or pr[x][j] > pr[x][w] or rr[j][i] < rr[j][x])
            and ((i, w) not in H or rr[w][i] > rr[w][x] or pr[i][j] < pr[i][w])}


def lost(P, R, pinned, other):
    """A full stable matching lost by lowering the pinned name, or None."""
    n = len(P)
    x, _ = pinned
    rr = ranks(R)
    H = pin(pairs(n), ranks(P), rr, pinned)
    X = da(P, R, H)  # worst for all remaining receivers
    if len(X) == n - 1 and rr[other][x] < rr[other][dict(transpose(X))[other]]:
        return X | {pinned}
    return None


def controls(market):
    """Validate all controls for a normalized candidate. Return M, N, Q."""
    P, R, D = market.P, market.R, market.D
    e, f, g = market.e, market.f, market.g
    n = len(P)
    require(n and len(R) == n and all(sorted(r) == list(range(n)) for r in P + R),
            'need complete strict lists')
    H = pairs(n) - D
    require(e in H and {f, g} <= D <= pairs(n), 'invalid control edges')
    S = market.second()
    require(lost(P, R, f, g[1]) is None and lost(S, R, g, f[1]) is None,
            'full stable sets differ')

    def unique(E):
        # Projections agree as at most one swapped pair is present.
        X = da(P, R, E)
        require(len(X) == n and X == da(P, R, E, True),
                'restricted outcome not uniquely perfect')
        return X

    M = unique(H - {e})
    N = unique(H)
    for U in (P, S):
        require(blockers(U, R, M) == {e} and blockers(U, R, N) == D,
                'wrong blocker sets')
    for h in sorted(D):
        X = unique(H | {h})
        require(h in X, 'unused opening')
        if h == f:
            Q = X
    return M, N, Q


def indices(bits):
    while bits:
        x = bits & -bits
        yield x.bit_length() - 1
        bits ^= x


def successors(before):
    """Check the strict partial order and transpose its predecessor masks."""
    full = (1 << len(before)) - 1
    after = [0] * len(before)
    for i, row in enumerate(before):
        require(0 <= row <= full and not row & (1 << i), 'not irreflexive')
        for j in indices(row):
            require(not before[j] & ~row, 'not transitively closed')
            after[j] |= 1 << i
    return after


def ideal_count(before):
    """Count ideals. before[i] is the bit mask of *all* strict predecessors."""
    full = (1 << len(before)) - 1
    after = successors(before)
    near = [a | b for a, b in zip(before, after)]

    @cache
    def count(V):
        if not V:
            return 1
        # First split comparability components, especially isolated events.
        rem, answer = V, 1
        while rem:
            C = 0
            front = rem & -rem
            while front:
                x = front & -front
                C |= x
                front = (front | (near[x.bit_length() - 1] & V)) & ~C
            if C == V:
                break
            answer *= 2 if C.bit_count() == 1 else count(C)
            rem ^= C
        if not rem:
            return answer
        j = max(indices(V), key=lambda i: (near[i] & V).bit_count())
        rest = V ^ (1 << j)
        return count(rest & ~before[j]) + count(rest & ~after[j])

    return count(full)


@dataclass
class Events:
    bottom: set
    marks: list     # least stable matchings attaining the indicated thresholds
    before: list    # strict predecessor masks

    def count(self):
        return ideal_count(self.before)


def verify_certificate(market, events):
    """Polynomial poset test, not an ideal count. Return separating rows.

    The labels bottom and marks need not be actual lattice extrema or events
    for this lower certificate. Its claim is at least events.count().
    """
    _, _, Q = controls(market)
    P, R = market.second(), market.R
    n = len(P)
    t = len(events.before)
    require(len(events.marks) == t and n + 2 * t <= len(market.D) - 1,
            'invalid event or mark count')
    after = successors(events.before)
    E, pr = blockers(P, R, Q), ranks(P)
    rows = []
    for T in events.marks + [events.bottom]:
        require(market.g in T and T <= E and len(T) == n and not blockers(P, R, T),
                'mark not in the changing family')
        rows.append([pr[i][j] for i, j in sorted(T)])
    witnesses = []
    for i in range(t):
        excluded = after[i] | (1 << i)
        for x in range(n):
            if all(rows[i][x] > rows[j][x] for j in range(t + 1)
                   if not excluded & (1 << j)):
                witnesses.append(x)
                break
        else:
            raise ValueError('no separating coordinate')
    return witnesses


def stable_events(P, R, H, fixed=None):
    """Exact event poset of perfect stable matchings on H, optionally pinned.

    None means no such matching. An empty poset otherwise means one matching.
    Only polynomially many DA runs and comparisons, not a stable-set listing.
    """
    n = len(P)
    pr, rr = ranks(P), ranks(R)
    base = set()
    if fixed is not None:
        if fixed not in H:
            return None
        H = pin(H, pr, rr, fixed)
        base = {fixed}
    bottom = da(P, R, H) | base
    if len(bottom) != n:
        return None
    marks = []
    seen = {frozenset(bottom)}
    for edge in sorted(H - bottom):
        X = da(P, R, pin(H, pr, rr, edge)) | base | {edge}
        if len(X) == n and frozenset(X) not in seen:
            marks.append(X)
            seen.add(frozenset(X))
    vectors = [tuple(pr[i][j] for i, j in sorted(X)) for X in marks]
    before = [sum(1 << j for j, u in enumerate(vectors)
                  if i != j and all(a <= b for a, b in zip(u, v)))
              for i, v in enumerate(vectors)]
    return Events(bottom, marks, before)


def changing_events(market, Q):
    """Actual event poset for a candidate whose controls have been verified."""
    P, R = market.second(), market.R
    return stable_events(P, R, blockers(P, R, Q), market.g)


def unanimous(P, R, edges):
    """Count unanimous alternatives given the full blocker graph edges."""
    ev = stable_events(P, R, edges)
    return 0 if ev is None else ev.count()


def gap(market):
    """Exact gap for a fixed normalized candidate, with controls checked."""
    _, _, Q = controls(market)
    ev = changing_events(market, Q)
    return 0 if ev is None else ev.count()


def ceiling(n):
    return n * n - 6 * n + 14 if n >= 7 else 0


def closed(n, m, at_most=False):
    """Sharp value in the explicit regions; None is not a zero bound."""
    require(n >= 1 and 0 <= m <= n * n, 'require n >= 1 and 0 <= m <= n^2')
    if n <= 6 or m <= n:
        return 0
    if at_most and n <= 9:
        m = min(m, {7: 21, 8: 29, 9: 39}[n])
    if not at_most and m > ceiling(n):
        return 0
    k = (m - n - 1) // 2
    if n == 7:
        return min(1 << k, 2)
    if n == 8:
        if m <= 14:
            return 1 << k
        return 5 if m in (15, 30) else 6
    if n == 9:
        if m <= 17:
            return 1 << k
        if m <= 19 or m >= 40:
            return 12
        return 16 if m <= 21 else 20
    d = 2 * k - (n - 1)
    if d <= 0:
        return 1 << k
    if d == 1:
        return 3 << (k - 2)
    if d == 2:
        return 5 << (k - 3)
    if d == 3:
        return 1 << (k - 1)
    if d == 4:
        return 7 << (k - 4)
    return None


# A word lists the loser indices of the winners. Prefix length = moves + 1.
A4 = '2301 2310'
A5 = '24013 34012 34102 34120'
A6 = '230514 530214 531204 534201 534021 435021 435120'
B3 = '201'
B4 = '2301 2310 3012'
B5 = '20413 24013 34012 34102 43102 43120'
B6 = '201534 501234 531204 351204 351024 354021'


def track(words, moves=None):
    return [tuple(map(int, w)) for w in words.split()[:None if moves is None else moves + 1]]


def extend(states, size):
    """Append independent squares without creating diagonal or shift edges."""
    while len(states[0]) < size:
        s = len(states[0])
        rename = {s - 1: s, s - 2: s + 1}
        states = [tuple(rename.get(j, j) for j in w) + (s - 1, s - 2) for w in states]
        states.append(states[-1][:-2] + (s - 2, s - 1))
    require(len(states[0]) == size, 'bad extension parity')
    return states


def squares(s, moves):
    w = tuple((i - 2) % s for i in range(s))
    L = [w]
    for x in range(0, 2 * moves, 2):
        w = w[:x] + (w[x + 1], w[x]) + w[x + 2:]
        L.append(w)
    return L


def layout(n, m):
    """Return tracks in the two winner--loser blocks."""
    k = (m - n - 1) // 2
    if n == 7:
        return track(A4, k), track(B3)
    if n == 8:
        if m in (15, 30):
            return track(A5), track(B3)
        return track(A4, k), track(B4, max(0, k - 1))
    if n == 9:
        if m >= 40:
            return track(A6), track(B3)
        return track(A4, k), track(B5, max(0, k - 1))
    d = 2 * k - (n - 1)
    if d <= 0:
        a = 4 + n % 2
        return track(A5 if a == 5 else A4, min(k, a - 3)), squares(n - a, max(0, k - a + 3))
    if d in (1, 3):
        return track(A5, 2), extend(track(B5, 3 if d == 1 else 4), n - 5)
    if d == 2:
        return track(A5), squares(n - 5, (n - 5) // 2)
    if d == 4:
        return track(A5, 2), extend(track(B6), n - 5)
    # Positive lower witness only. No optimality claim here.
    return extend(track(A6 if n % 2 else A5), n - 3), track(B3)


def histories(states):
    s = len(states[0])
    W, L = [[] for _ in range(s)], [[] for _ in range(s)]
    for t, w in enumerate(states):
        require(not t or w != states[t - 1], 'empty track step')
        require(sorted(w) == list(range(s)), 'not a permutation')
        for i, j in enumerate(w):
            if not W[i] or W[i][-1] != j:
                require(j not in W[i] and j not in (i, i + 1), 'bad track edge')
                W[i].append(j)
                L[j].insert(0, i)
    return W, L


def construct(n, m):
    """Exact-budget witness, sharp where closed(n,m) gives a positive value.

    Elsewhere in the positive range this returns a lower-bound example only.
    """
    require(closed(n, m) != 0, 'no positive witness')
    A, B = layout(n, m)
    a, b = len(A[0]), len(B[0])
    WA, LA = histories(A)
    WB, LB = histories(B)
    P = WA + [[a + i for i in row] for row in LB]
    R = LA + [[a + i for i in row] for row in WB]
    require(a + b == n and len(P[1]) == 1 and P[2][0] == 0, 'bad pin or protector')
    f, g, e = (1, 0), (1, P[1][0]), (a - 1, n - 1)
    P[1].insert(0, 0)
    R[0].append(1)
    N = ({(i, i + 1) for i in range(a - 1)} |
         {(j + 1, j) for j in range(a, n - 1)} | {e, (a, 0)})
    M = {(i, i) for i in range(n)}
    D = {(i, j) for i in range(n) for j in P[i]}
    require(D == {(i, j) for j in range(n) for i in R[j]}, 'asymmetric tracks')
    # Leave the roots and the n-4 required loser--loser spares available.
    pads = [(a + j, i) for i in range(a) for j in range(b)
            if (i and j) or i + j == 1]
    pads += [(i, j) for i in range(n) for j in range(n) if (i < a) == (j < a)]
    for i, j in pads:
        if len(D) == m:
            break
        if (i, j) not in D and (i, j) not in M and (i, j) not in N:
            P[i].append(j)
            R[j].append(i)
            D.add((i, j))
    require(len(D) == m and not D & (M | N), 'incorrect budget')
    for side, shift, winner in [(P, dict(N), lambda i: i < a),
                                (R, dict(transpose(N)), lambda i: i >= a)]:
        for i, row in enumerate(side):
            top = row + [shift[i], i] if winner(i) else [i] + row + [shift[i]]
            side[i] = top + [j for j in range(n) if j not in top]
    return Market(P, R, D, e, f, g)


if __name__ == '__main__':
    cli = ArgumentParser(description=__doc__)
    cli.add_argument('n', type=int)
    cli.add_argument('m', type=int)
    cli.add_argument('--check', action='store_true', help='check the displayed exact-budget witness')
    cli.add_argument('--show', action='store_true', help='print lists and distinguished pairs')
    args = cli.parse_args()
    n, m = args.n, args.m
    exact = closed(n, m)
    for name, value in [('exact', exact), ('at most', closed(n, m, True))]:
        print(name + ':', value if value is not None else 'not evaluated by the explicit formulas')
    if exact != 0 and (args.show or args.check):
        market = construct(n, m)
        if args.show:
            for key, obj in vars(market).items():
                print(key + ':', sorted(obj) if key == 'D' else obj)
        if args.check:
            _, _, Q = controls(market)
            events = changing_events(market, Q)
            print('witness:', len(events.before), 'events, gap', events.count(),
                  '(lower bound)' if exact is None else '(sharp)')

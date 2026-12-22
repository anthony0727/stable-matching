"""Exact-budget optimization by poset certificates and deferred acceptance.

Rows (P) propose; columns (R) receive. Names are zero based. Matchings list
partners by row, with -1 for a single. Smaller ranks are better. See EXACT.md.
"""

import argparse
from collections import deque
from dataclasses import asdict, dataclass
import json
from math import isfinite
import sys
from time import monotonic

import z3


# A topological numbering represents the strict predecessors of i by mask p[i].
Poset = tuple[int, ...]
Edge = tuple[int, int]
Match = tuple[int, ...]
Lists = tuple[tuple[int, ...], ...]
F, G = (0, 1), (0, 2)


def validate_poset(p: Poset):
    for i, mask in enumerate(p):
        if not 0 <= mask < 1 << i or any(
            mask & (1 << j) and p[j] & ~mask for j in range(i)
        ):
            raise ValueError('Expected transitive strict predecessor masks in topological order')


def ideal_count(p: Poset) -> int:
    """Split at a maximal element: omit it, or include its entire downset."""
    validate_poset(p)

    # Evaluate the recurrence with an explicit stack, memoizing repeated masks.
    full = (1 << len(p)) - 1
    memo, stack = {0: 1}, [full]
    while stack:
        mask = stack[-1]
        if mask in memo:
            stack.pop()
            continue
        i = mask.bit_length() - 1
        omit = mask ^ (1 << i)
        include = omit & ~p[i]
        if omit not in memo:
            stack.append(omit)
        elif include not in memo:
            stack.append(include)
        else:
            memo[mask] = memo[omit] + memo[include]
    return memo[full]


def extensions(p: Poset):
    """Add one maximal element. Nondecreasing masks suffice up to relabeling."""
    mask = p[-1] if p else 0
    while mask < 1 << len(p):
        yield p + (mask,)
        mask += 1
        # Close the increment under predecessors. It cleared all low bits;
        # restoring just the forced ones gives the next admissible mask.
        for i, pred in enumerate(p):
            if mask & (1 << i):
                mask |= pred


# Concrete part. None of the checks here use symbolic rankings.

def inverse(order):
    rev = [-1] * len(order)
    for i, j in enumerate(order):
        if j != -1:
            rev[j] = i
    return tuple(rev)


def ranks(rows):
    return tuple(map(inverse, rows))


def edges(n):
    return {(i, j) for i in range(n) for j in range(n)}


def da(P, R, allowed, reverse=False) -> Match:
    """One extreme of the stable set on an incomplete graph."""
    if reverse:
        return inverse(da(R, P, {(j, i) for i, j in allowed}))
    rr = ranks(R)
    remaining = list(map(iter, P))
    free = deque(range(len(P)))
    held = [-1] * len(R)
    while free:
        i = free.popleft()
        for j in remaining[i]:
            if (i, j) not in allowed:
                continue
            k = held[j]
            if k == -1 or rr[j][i] < rr[j][k]:
                if k != -1:
                    free.append(k)
                held[j] = i
                break
    return inverse(held)


def blockers(P, R, X):
    pr, rr, Y = ranks(P), ranks(R), inverse(X)
    return {(i, j) for i, j in edges(len(P))
            if (X[i] == -1 or pr[i][j] < pr[i][X[i]])
            and (Y[j] == -1 or rr[j][i] < rr[j][Y[j]])}


def lost(P, R, pinned, other):
    """Find a stable completion lost when x demotes w below other, if any."""
    x, w = pinned
    pr, rr = ranks(P), ranks(R)
    residual = {(i, j) for i, j in edges(len(P))
                if i != x and j != w
                and (pr[x][j] > pr[x][w] or rr[j][i] < rr[j][x])
                and (rr[w][i] > rr[w][x] or pr[i][j] < pr[i][w])}
    X = list(da(P, R, residual))  # worst partners for the residual receivers
    X[x] = w
    if -1 not in X and rr[other][x] < rr[other][inverse(X)[other]]:
        return tuple(X)
    return None


@dataclass(frozen=True)
class Market:
    P: Lists                    # profile A, f immediately before g
    R: Lists
    D: frozenset[Edge]
    e: Edge
    f: Edge = F
    g: Edge = G

    def second(self):
        x, z = self.f
        v, y = self.g
        row = list(self.P[x])
        k = row.index(z)
        if x != v or row.index(y) != k + 1:
            raise ValueError('Require f immediately before g on one P list')
        row[k:k+2] = [y, z]
        return self.P[:x] + (tuple(row),) + self.P[x+1:]


def check_shape(a, n, m):
    names = list(range(n))
    if any(len(side) != n or any(sorted(row) != names for row in side)
           for side in (a.P, a.R)):
        raise ValueError('Expected two n by n arrays of permutations')
    if (len(a.D) != m or not {a.f, a.g} <= a.D or a.e in a.D
            or not (a.D | {a.e}) <= edges(n)):
        raise ValueError('Require |D|=m, f,g in D and e outside D')
    a.second()


def normalize(market, n, m) -> Market:
    """Accept a Market-like object (including budget.Market) in arbitrary labels."""
    a = Market(tuple(map(tuple, market.P)), tuple(map(tuple, market.R)),
               frozenset(map(tuple, market.D)), tuple(market.e), tuple(market.f), tuple(market.g))
    check_shape(a, n, m)
    M = da(a.P, a.R, edges(n) - a.D - {a.e})
    if -1 in M:
        raise ValueError('Cannot normalize: DA on H-e is imperfect')
    x, z = a.f
    first = [M[x], z, a.g[1]]
    cols = first + [j for j in a.P[x] if j not in first]
    mate = inverse(M)
    rows = [mate[j] for j in cols]
    row_label, col_label = inverse(rows), inverse(cols)

    def rename(edge):
        i, j = edge
        return row_label[i], col_label[j]

    return Market(tuple(tuple(col_label[j] for j in a.P[i]) for i in rows),
                  tuple(tuple(row_label[i] for i in a.R[j]) for j in cols),
                  frozenset(map(rename, a.D)), rename(a.e))


@dataclass(frozen=True)
class Certificate:
    market: Market
    N: Match
    Q: Match
    pred: Poset
    marks: tuple[Match, ...]  # T0, then one per event in order


@dataclass(frozen=True)
class Violation:
    kind: str
    X: Match
    h: Edge | None = None
    Y: Match | None = None


def violations(c: Certificate):
    """DA counterexamples. A and B have identical projections on the restricted graphs."""
    a = c.market
    H = edges(len(a.P)) - a.D
    M = tuple(range(len(a.P)))
    for name, graph, target in [('M', H - {a.e}, M), ('N', H, c.N), ('Q', H | {F}, c.Q)]:
        X, Y = da(a.P, a.R, graph), da(a.P, a.R, graph, True)
        for Z in dict.fromkeys((X, Y)):
            if Z != target:
                yield Violation(name, Z)
    for h in sorted(a.D - {F}):
        graph = H | {h}
        X, Y = da(a.P, a.R, graph), da(a.P, a.R, graph, True)
        if -1 in X or -1 in Y:
            for Z in dict.fromkeys((X, Y)):
                if -1 in Z:
                    yield Violation('opening', Z, h)
        elif X != Y:
            yield Violation('opening', X, h, Y)
    for P, pin, other in [(a.P, F, G[1]), (a.second(), G, F[1])]:
        X = lost(P, a.R, pin, other)
        if X is not None:
            yield Violation('full', X)


def verify(c: Certificate, *, n=None, m=None) -> tuple[int, ...]:
    """Check a normalized positive certificate; return one separating row per event."""
    a, p = c.market, c.pred
    n = len(a.P) if n is None else n
    check_shape(a, n, len(a.D) if m is None else m)
    validate_poset(p)
    M = tuple(range(n))
    if ((a.f, a.g) != (F, G) or len(c.marks) != len(p) + 1 or
            any(tuple(sorted(X)) != M for X in (c.N, c.Q, *c.marks))):
        raise ValueError('Bad labels, mark count or permutation')
    if (a.D.intersection(enumerate(M)) or blockers(a.P, a.R, M) != {a.e}
            or blockers(a.P, a.R, c.N) != a.D or c.Q[0] != F[1]
            or (a.D - {F}).intersection(enumerate(c.Q))
            or blockers(a.P, a.R, c.Q) - (a.D - {F})):
        raise ValueError('Bad M, N or Q')
    bad = next(violations(c), None)
    if bad is not None:
        raise ValueError(f'DA counterexample: {bad}')
    B = a.second()
    pr, rr = ranks(B), ranks(a.R)
    rev = inverse(c.Q)
    for T in c.marks:
        if (T[0] != G[1] or blockers(B, a.R, T) or
                any(pr[i][j] >= pr[i][c.Q[i]] or rr[j][i] >= rr[j][rev[j]]
                    for i, j in enumerate(T))):
            raise ValueError('Mark not in the changed fiber')
    rows = []
    for i, T in enumerate(c.marks[1:]):
        others = [c.marks[0]] + [c.marks[j+1] for j in range(len(p))
                                if j != i and not p[j] & (1 << i)]
        u = next((u for u in range(n) if all(pr[u][T[u]] > pr[u][S[u]] for S in others)), None)
        if u is None:
            raise ValueError(f'No separating row for event {i}')
        rows.append(u)
    return tuple(rows)


# Incremental search. Only poset-dependent assumptions are temporary. In
# particular, a DA cut must be valid for every future D, e, N and Q.

@dataclass
class Assignment:
    left: list                 # P ranks of partners
    right: list                # R ranks of partners
    uses: dict                 # edge -> Bool
    blocks: dict               # full-market blocker predicates


class Unknown(Exception):
    """The search has not decided the current feasibility question."""


class Search:
    """One solver for all posets at fixed n,m, optionally on a fixed market."""

    def __init__(self, n, m, *, fixed=None, seconds=None, max_checks=None):
        if n < 3 or not 0 <= m <= n*n:
            raise ValueError('Search needs n >= 3 and 0 <= m <= n^2')
        if seconds is not None and (not isfinite(seconds) or seconds < 0):
            raise ValueError('Time limit must be finite and nonnegative')
        if max_checks is not None and max_checks < 0:
            raise ValueError('Check limit must be nonnegative')
        self.deadline = None if seconds is None else monotonic() + seconds
        self.max_checks = max_checks
        self.checks = self.cuts = 0
        self.n, self.m = n, m
        self.names = range(n)
        self.edges = sorted(edges(n))
        self.smt = z3.SolverFor('QF_FD')
        self.A, self.R = self._lists('P'), self._lists('R')
        self.B = [row[:] for row in self.A]
        self.B[0][1], self.B[0][2] = self.A[0][2], self.A[0][1]
        self.smt.add(self.A[0][1] + 1 == self.A[0][2])
        for j in range(3, n-1):  # residual simultaneous relabeling
            self.smt.add(self.A[0][j] < self.A[0][j+1])

        self.N = self._assignment('N', self.A)
        self.Q = self._assignment('Q', self.A)
        self.D = self.N.blocks
        self.e = {(i, j): z3.And(self.A[i][j] < self.A[i][i], self.R[j][i] < self.R[j][j])
                  for i, j in self.edges}
        self.smt.add(z3.PbEq([(x, 1) for x in self.e.values()], 1),
                     z3.PbEq([(x, 1) for x in self.D.values()], m),
                     self.D[F], self.D[G], self.Q.uses[F])
        # The endpoints preferring N over M are exactly those preferring
        # Q over M. Each diagonal pair contains one such winner (EXACT.md).
        self.win = [self.N.left[i] < self.A[i][i] for i in self.names]
        for h in self.edges:
            i, j = h
            two_winners = z3.And(self.win[i], z3.Not(self.win[j]))
            self.smt.add(z3.Implies(self.e[h], self.N.uses[h]),  # else N stable on H-e
                         z3.Implies(self.e[h], two_winners),
                         z3.Implies(self.D[h], z3.Not(two_winners)))
            if h != F:
                self.smt.add(z3.Implies(self.Q.uses[h], z3.Not(self.D[h])))
            self.smt.add(z3.Implies(self.Q.blocks[h], self.D[h]))
        for i in self.names:
            self.smt.add(z3.Not(self.D[i, i]))
            self.smt.add(self.win[i] == (self.Q.left[i] < self.A[i][i]))
            for X in (self.N, self.Q):
                self.smt.add(z3.Not(X.uses[i, i]), self.win[i] == (X.right[i] > self.R[i][i]))
        if fixed is not None:
            a = normalize(fixed, n, m)
            pr, rr = ranks(a.P), ranks(a.R)
            for i, j in self.edges:
                self.smt.add(self.A[i][j] == pr[i][j], self.R[j][i] == rr[j][i],
                             self.D[i, j] == ((i, j) in a.D))
            self.smt.add(self.e[a.e])

        self.base_mark = self._mark('T0')
        self.events = []
        self.active = []
        self.axes = []
        self.unordered = {}

    def _vector(self, name):
        v = [z3.Int(f'{name}_{i}') for i in self.names]
        for x in v:
            self.smt.add(0 <= x, x < self.n)
        return v

    def _lists(self, name):
        rows = [self._vector(f'{name}_{i}') for i in self.names]
        for row in rows:
            self.smt.add(z3.Distinct(row))
        return rows

    def _assignment(self, name, P):
        """Every rank selects one name; mutual selection gives a permutation."""
        u, v = self._vector(name + 'p'), self._vector(name + 'r')
        uses, blocks = {}, {}
        for i, j in self.edges:
            uses[i, j] = P[i][j] == u[i]
            self.smt.add(uses[i, j] == (self.R[j][i] == v[j]))
            blocks[i, j] = z3.And(P[i][j] < u[i], self.R[j][i] < v[j])
        return Assignment(u, v, uses, blocks)

    def _mark(self, name):
        T = self._assignment(name, self.B)
        self.smt.add(T.uses[G])
        for i, j in self.edges:
            self.smt.add(z3.Not(T.blocks[i, j]), z3.Implies(T.uses[i, j], self.D[i, j]),
                         z3.Implies(T.uses[i, j], self.win[i] == self.win[j]))
        for i in self.names:
            # Q uses F. Its P rank in B is one worse at row 0 only.
            self.smt.add(T.left[i] < self.Q.left[i] + int(i == 0), T.right[i] < self.Q.right[i])
        return T

    def _event(self):
        i = len(self.events)
        T = self._mark(f'T{i+1}')
        on = z3.Bool(f'active_{i}')
        axis = [z3.Bool(f'axis_{i}_{u}') for u in self.names]
        self.smt.add(z3.Implies(on, z3.Or(axis)))
        for u in self.names:
            self.smt.add(z3.Implies(axis[u], T.left[u] > self.base_mark.left[u]))
        for j, S in enumerate(self.events):  # j < i in the numbering
            inc = z3.Bool(f'unordered_{j}_{i}')
            self.unordered[j, i] = inc
            for u in self.names:
                self.smt.add(z3.Implies(axis[u], T.left[u] > S.left[u]),
                             z3.Implies(z3.And(inc, self.axes[j][u]), S.left[u] > T.left[u]))
        self.events.append(T)
        self.active.append(on)
        self.axes.append(axis)

    def _read(self, model, p):
        def nums(row):
            return tuple(model.eval(v).as_long() for v in row)

        def partners(X, lists):
            return tuple(row[k] for row, k in zip(lists, nums(X.left)))

        P, R = (tuple(inverse(nums(row)) for row in side) for side in (self.A, self.R))
        D = frozenset(h for h in self.edges if z3.is_true(model.eval(self.D[h])))
        e = next(h for h in self.edges if z3.is_true(model.eval(self.e[h])))
        a = Market(P, R, D, e)
        B = a.second()
        marks = tuple(partners(T, B) for T in [self.base_mark, *self.events[:len(p)]])
        return Certificate(a, partners(self.N, P), partners(self.Q, P), p, marks)

    def _stable(self, X, kind, h=None, second=False):
        """Concrete (possibly partial) X, symbolic ranks AND symbolic graph."""
        P, R, Y = self.B if second else self.A, self.R, inverse(X)
        u = [P[i][j] if j != -1 else self.n for i, j in enumerate(X)]
        v = [R[j][i] if i != -1 else self.n for j, i in enumerate(Y)]
        terms = []
        for i, j in self.edges:
            edge = (i, j)
            if kind == 'full' or (kind == 'Q' and edge == F) or edge == h:
                allowed = True
            elif kind == 'M':
                allowed = z3.Not(z3.Or(self.D[edge], self.e[edge]))
            else:
                allowed = z3.Not(self.D[edge])
            if X[i] == j:
                terms.append(allowed)
            else:
                terms.append(z3.Implies(allowed, z3.Or(P[i][j] >= u[i], R[j][i] >= v[j])))
        return z3.And(terms)

    def cut(self, bad: Violation):
        kind, X, h = bad.kind, bad.X, bad.h
        stable = self._stable(X, kind, h)
        if kind == 'full':
            return stable == self._stable(X, kind, second=True)
        if kind == 'opening':
            both = stable if bad.Y is None else z3.And(stable, self._stable(bad.Y, kind, h))
            return z3.Implies(self.D[h], z3.Not(both))
        if kind == 'M' or -1 in X:  # X differs from M, or cannot be perfect
            return z3.Not(stable)
        target = {'N': self.N, 'Q': self.Q}[kind]
        return z3.Implies(stable, z3.And([target.uses[e] for e in enumerate(X)]))

    def _time_left(self):
        if self.deadline is not None:
            left = self.deadline - monotonic()
            if left <= 0:
                raise Unknown('time limit')
            return left

    def feasible(self, p: Poset) -> Certificate | None:
        """Return a certificate, None on UNSAT, or raise Unknown. Reusable."""
        validate_poset(p)
        while len(self.events) < len(p):
            self._time_left()
            self._event()
        # Unassumed flags may all be false. Inactive marks can copy T0.
        assumptions = self.active[:len(p)]
        for i, pred in enumerate(p):
            for j in range(i):
                if not pred & (1 << j):
                    assumptions.append(self.unordered[j, i])
        while True:
            left = self._time_left()
            if self.max_checks is not None and self.checks >= self.max_checks:
                raise Unknown('check limit')
            if left is not None:
                self.smt.set(timeout=max(1, int(1000 * left)))
            self.checks += 1
            status = self.smt.check(*assumptions)
            if status == z3.unsat:
                return None
            if status != z3.sat:
                raise Unknown(self.smt.reason_unknown())
            model = self.smt.model()
            c = self._read(model, p)
            failures = list(violations(c))
            if not failures:
                verify(c, n=self.n, m=self.m)
                return c
            for bad in failures:
                self._time_left()
                clause = self.cut(bad)
                if not z3.is_false(model.eval(clause)):
                    raise RuntimeError(f'Non-separating DA cut: {bad}')
                self.smt.add(clause)
                self.cuts += 1


@dataclass(frozen=True)
class Result:
    lower: int
    upper: int
    witness: Certificate | None
    checks: int
    cuts: int
    reason: str | None = None

    @property
    def status(self):
        return 'exact' if self.reason is None else 'unknown'


def maximize(n, m, *, fixed=None, seconds=None, max_checks=None) -> Result:
    """Optimize at exactly m. A stopped search returns rigorous, possibly loose bounds."""
    if n < 1 or not 0 <= m <= n*n:
        raise ValueError('Require n >= 1 and 0 <= m <= n^2')
    # Positivity needs M and N disjoint outside D, plus n marked edges in D - f.
    if n < 3 or m < n+1 or m > n*(n-2):
        return Result(0, 0, None, 0, 0)
    solver = Search(n, m, fixed=fixed, seconds=seconds, max_checks=max_checks)
    k = (m - n - 1) // 2
    best, witness = 0, None

    def probe(p, d):
        nonlocal best, witness
        c = solver.feasible(p)
        if c is not None and d > best:
            best, witness = d, c
        return c is not None

    try:
        # Every accepted poset of size >= t certifies a t-chain: restrict
        # to a prefix and add all forward relations (weakens separation).
        chain = ()
        for t in range(k+1):
            if not probe(chain, t+1):
                if t == 0:  # Even T0 alone is impossible.
                    return Result(0, 0, None, solver.checks, solver.cuts)
                k = t - 1
                break
            chain += ((1 << t) - 1,)

        # Depth-first branch and bound. Every prefix of a feasible poset
        # is feasible; each additional element at most doubles the count.
        stack = [extensions(())] if k >= 2 else []
        while stack and best < 1 << k:
            solver._time_left()
            p = next(stack[-1], None)
            if p is None:
                stack.pop()
                continue
            d = ideal_count(p)
            if (d << (k - len(p))) <= best:
                continue
            if p != chain[:len(p)] and not probe(p, d):
                continue
            if len(p) < k:
                stack.append(extensions(p))
    except Unknown as exc:
        return Result(best, 1 << k, witness, solver.checks, solver.cuts, str(exc))
    return Result(best, best, witness, solver.checks, solver.cuts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('n', type=int)
    parser.add_argument('m', type=int)
    parser.add_argument('--fixed', action='store_true', help='pin a Market JSON object from stdin')
    parser.add_argument('--show', action='store_true', help='include a normalized lower certificate')
    limit = parser.add_mutually_exclusive_group()
    limit.add_argument('--seconds', type=float, default=10, help='soft time limit (default: 10)')
    limit.add_argument('--unlimited', action='store_true', help='disable the time limit')
    parser.add_argument('--max-checks', type=int, help='also cap solver calls')
    args = parser.parse_args()
    try:
        fixed = Market(**json.load(sys.stdin)) if args.fixed else None
    except (TypeError, ValueError) as exc:
        parser.error(f'Invalid market JSON: {exc}')
    try:
        ans = maximize(args.n, args.m, fixed=fixed, seconds=None if args.unlimited else args.seconds,
                       max_checks=args.max_checks)
    except ValueError as exc:
        parser.error(str(exc))
    summary = dict(n=args.n, m=args.m, fixed=args.fixed, status=ans.status,
                   lower=ans.lower, upper=ans.upper, checks=ans.checks, cuts=ans.cuts)
    if ans.reason is not None:
        summary['reason'] = ans.reason
    if args.show and ans.witness is not None:
        summary['witness'] = asdict(ans.witness)
        summary['separating_rows'] = verify(ans.witness)
    print(json.dumps(summary, default=sorted))
    return 0 if ans.status == 'exact' else 2


if __name__ == '__main__':
    sys.exit(main())

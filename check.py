"""Self-contained finite checks for the frontier, individual counts, and alternatives."""

import csv
import json
from itertools import permutations, product
from pathlib import Path

from alternatives import certify_squares, disjoint, square_assignment, two_missing
from compare import comparison, select_blockers
from frontier import interval
from frontier import witness as joint_witness
from one_edge import Market, bound, da, square, witness

EXAMPLES = Path(__file__).resolve().parent / "examples"


def forced(P, R, allowed):
    """A uniqueness certificate, not a general solver: iteratively peel mutual firsts."""
    edges = allowed.copy()
    chosen = set()
    while edges:
        best = [next((j for j in row if (i, j) in edges), None) for i, row in enumerate(P)]
        pairs = {
            (i, j)
            for i, j in enumerate(best)
            if j is not None and i == next(k for k in R[j] if (k, j) in edges)
        }
        assert pairs, "cannot certify this instance by mutual first choices"
        chosen |= pairs
        left, right = zip(*pairs, strict=True)
        edges = {(i, j) for i, j in edges if i not in left and j not in right}
    return chosen


def direct_score(market, matching):
    """Check both endpoints separately for every pair, independently of the solver."""
    left = dict(matching)
    right = {j: i for i, j in matching}
    assert len(matching) == len(left) == len(right)
    return {
        (i, j)
        for i, j in square(len(market.P))
        if (i not in left or market.P[i].index(j) < market.P[i].index(left[i]))
        and (j not in right or market.R[j].index(i) < market.R[j].index(right[j]))
    }


def verify(market):
    n = len(market.P)
    assert len(market.R) == n and market.e in market.H <= square(n)
    assert all(sorted(row) == list(range(n)) for row in market.P + market.R)
    M, N = market.run()
    assert len(M) == n and market.score(M) == {market.e}
    for graph, result in ((market.G, M), (market.H, N)):
        assert result <= graph and not market.score(result) & graph
        assert market.score(result) == direct_score(market, result)
        assert forced(market.P, market.R, graph) == result
        reverse = da(market.R, market.P, {(j, i) for i, j in graph})
        assert {(j, i) for i, j in reverse} == result
    return M, N


def examples():
    for name in ("four", "unused"):
        data = json.loads((EXAMPLES / f"{name}.json").read_text())
        e = tuple(data["added_pair"])
        G = set(map(tuple, data["allowed_before"]))
        assert e not in G
        market = Market(data["proposer_lists"], data["receiver_lists"], G | {e}, e)
        assert json.loads(json.dumps(market.record())) == data
        M, N = market.run()
        assert market.score(M) == {e} and not market.score(N) & market.H
        if name == "unused":
            assert e not in N and dict(M)[e[0]] == dict(N)[e[0]]
        else:
            assert market == witness(4, 8)
            verify(market)
    print("Both JSON examples replayed, including the unused added pair.")


def budgets():
    cases = 0
    for n in range(2, 13):
        for lost in (0, 1):
            low, high = n + 2 - lost, n * n - lost
            for h in (low - 1, high + 1):
                try:
                    witness(n, h, lost)
                except ValueError:
                    continue
                raise AssertionError("infeasible budget accepted")
            maxima = []
            for h in range(low, high + 1):
                market = witness(n, h, lost)
                assert len(market.H) == h
                M, N = verify(market)
                assert M == {(i, i) for i in range(n)} and len(N) == n - lost
                b = len(market.score(N))
                assert b == bound(n, h, lost), (n, h, lost, b)
                maxima.append(b)
                cases += 1
            assert max(maxima) == (n - 1) * (n - 2) + lost
    print(f"{cases:,} extremal witnesses verified for every feasible budget at n=2..12.")


def census():
    """All 3x3 cases up to relabeling. Also solve each graph by brute force."""
    M = {(0, 0), (1, 1), (2, 2)}
    e = (0, 1)
    candidates = sorted(square(3) - M - {e})
    graphs = [
        M | {p for k, p in enumerate(candidates) if bits & (1 << k)}
        for bits in range(1 << len(candidates))
    ]
    # Include partial assignments: -1 denotes being single.
    matchings = []
    for partners in product(range(-1, 3), repeat=3):
        pairs = {(i, j) for i, j in enumerate(partners) if j != -1}
        if len(pairs) == len({j for _, j in pairs}):
            matchings.append(pairs)
    assert len(matchings) == 34
    counts = {h: [0] * 5 for h in range(4, 10)}
    maximum = {}
    unused = 0

    def brute(mask, scored):
        """First stable matching in increasing order of total proposer cost."""
        return next((pairs, bad) for _, pairs, bad in scored if pairs <= mask and not bad & mask)

    for rows in product(permutations(range(3)), repeat=6):
        P, R = rows[:3], rows[3:]
        market = Market(P, R, set(), e)
        if direct_score(market, M) != {e}:
            continue
        # Proposer optimality means the DA result uniquely minimizes total
        # proposer rank among stable assignments. Single has rank 3.
        scored = []
        for pairs in matchings:
            cost = 3 * (3 - len(pairs)) + sum(P[i].index(j) for i, j in pairs)
            scored.append((cost, pairs, direct_score(market, pairs)))
        scored.sort(key=lambda row: row[0])

        for G in graphs:
            incumbent, _ = brute(G, scored)
            assert incumbent == da(P, R, G)
            if incumbent != M:
                continue
            H = G | {e}
            h = len(H)
            N, bad = brute(H, scored)
            assert N == da(P, R, H) and bad == market.score(N)
            b, lost = len(bad), 3 - len(N)
            assert lost <= 1
            if e not in N:
                unused += 1
                assert not lost and (0, 0) in N
            maximum[h, lost] = max(maximum.get((h, lost), -1), b)
            # Six choices for the labeled M, then six for the off-diagonal e.
            counts[h][min(2, b)] += 36
            counts[h][3] += 36 * lost
            counts[h][4] += 36 * (not lost and b > 1)
    assert maximum == {(h, L): bound(3, h, L) for L in (0, 1) for h in range(5 - L, 10 - L)}
    with (EXAMPLES / "census-3.csv").open(newline="") as f:
        saved = list(csv.DictReader(f))
    assert [int(row["allowed_after"]) for row in saved] == list(range(4, 10))
    for row in saved:
        h = int(row["allowed_after"])
        assert counts[h] == [
            int(row[k])
            for k in (
                "after_0",
                "after_1",
                "after_more_than_1",
                "post_imperfect",
                "worse_and_post_perfect",
            )
        ]
        total = sum(counts[h][:3])
        assert int(row["perfect_before_sole_blocker_added"]) == total
        assert abs(100 * counts[h][2] / total - float(row["worse_percent"])) < 1e-7
        assert int(row["max_after"]) == max(b for (k, _), b in maximum.items() if k == h)
    assert unused == 740
    print("3x3 exhaustive census: DA agrees with brute force; all maxima and counts match.")
    print(f"Unused added pair: {unused} cases with M and e fixed by relabeling.")


def unanimous(market, N):
    """Enumerate perfect matchings contained in the graph of blockers of N."""
    better = market.score(N)
    options = [sorted(j for k, j in better if k == i) for i in range(len(market.P))]

    def visit(i, taken, pairs):
        if i == len(options):
            yield pairs
        else:
            for j in options[i]:
                if j not in taken:
                    yield from visit(i + 1, taken | {j}, pairs | {(i, j)})

    return list(visit(0, set(), set()))


def alternatives():
    for n in (12, 16, 20, 40, 80, 100):
        market = two_missing(n)
        _, N = verify(market)
        count = certify_squares(market)
        assert count == 2 ** (n // 2) and market.e in N
        if n <= 20:
            choices = unanimous(market, N)
            assert len(choices) == count and all(not direct_score(market, X) for X in choices)
            assert {frozenset(X) for X in choices} == {
                frozenset(square_assignment(n, i)) for i in range(count)
            }
        else:
            for i in (0, 1, count // 3, count // 2, count - 1):
                X = square_assignment(n, i)
                assert len(X) == n and X <= market.score(N) and not direct_score(market, X)
        print(f"n={n}: {len(market.score(N))} blockers, {count:,} stable unanimous alternatives.")
    for n in (*range(6, 21), 100):
        for d in range(1, n // 2 - 1) if n <= 20 else (48,):
            market, layers = disjoint(n, d)
            _, N = verify(market)
            assert len(set.union(*layers)) == n * d
            for X in layers:
                assert len(X) == n and X <= market.score(N) and not direct_score(market, X)
            if n == 10 and d == 3:
                choices = unanimous(market, N)
                assert len(choices) == 169
                assert sum(not direct_score(market, X) for X in choices) == 9
    print("Edge-disjoint constructions verified for n=6..20 and n=100 (48 alternatives).")


def same_lists(A, B):
    assert A.H == B.H and A.e == B.e
    for i in range(len(A.P)):
        assert [j for j in A.P[i] if (i, j) in A.H] == [j for j in B.P[i] if (i, j) in B.H]
        assert [j for j in A.R[i] if (j, i) in A.H] == [j for j in B.R[i] if (j, i) in B.H]


def intermediate_scores():
    for loss in (0, 1):
        market = witness(4, 8 - loss, loss)
        old, new = verify(market)
        forced_pair = {(3, 0)} if loss else set()
        optional = sorted(market.score(new) - forced_pair)
        assert len(optional) == 6
        for flags in product((False, True), repeat=len(optional)):
            keep = forced_pair | {q for q, take in zip(optional, flags, strict=True) if take}
            other = select_blockers(market, keep)
            same_lists(market, other)
            assert verify(other) == (old, new)
            assert other.score(new) == keep
        if loss:
            try:
                select_blockers(market, set())
            except ValueError:
                pass
            else:
                raise AssertionError("the two singles must block")
    print("n=4: all 64 choices of optional blockers verified for each loss case.")


def joint():
    # The designated shift precedes the extra blockers, even on a losing row.
    # Checking only the number of blockers cannot detect this order changing.
    example, _ = joint_witness(6, 12, 1, 13)
    assert example.P[3] == [3, 5, 0, 1, 2, 4]

    def test(n, h, d, targets):
        reference = None
        for b in targets:
            market, shifts = joint_witness(n, h, d, b)
            M, N = verify(market)
            assert len(market.H) == h and market.e in N
            assert M == {(i, i) for i in range(n)}
            assert N == {(i, (i + 1) % n) for i in range(n)}
            B = direct_score(market, N)
            assert len(B) == b and len(shifts) == d
            assert len(set.union(*shifts)) == n * d
            for X in shifts:
                assert len(X) == n and X <= B and not direct_score(market, X)
            if reference is None:
                reference = market, shifts
            else:
                same_lists(reference[0], market)
                assert shifts == reference[1]

    count = 0
    for n in range(6, 11):
        for d in range(1, n // 2 - 1):
            for h in range(2 * n, n * n - n * d + 1):
                lo, hi = interval(n, h, d)
                assert lo <= hi
                test(n, h, d, range(lo, hi + 1))
                count += hi - lo + 1
    assert count == 8985
    print(f"Joint frontier: {count:,} witnesses, every feasible (n,h,d,b) at n=6..10.")
    for d, maximum in [(1, 9510), (2, 9417), (48, 7301)]:
        assert interval(100, 200, d) == (100 * d, maximum)
        for h in {200, 10000 - maximum, 10000 - 100 * d}:
            test(100, h, d, sorted(set(interval(100, h, d))))
        print(f"n=100, d={d}: peak {maximum:,} attained.")
    for args in [
        (5, 10, 1),
        (6, 11, 1),
        (6, 31, 1),
        (6, 12, 0),
        (6, 12, 1, 5),
        (6, 12, 1, 17),
        (100, 200, 1, 9511),
    ]:
        try:
            joint_witness(*args)
        except ValueError:
            continue
        raise AssertionError(f"Invalid parameters accepted: {args}")


def prior_art():
    for n in (*range(2, 21), 50, 100):
        A, B = comparison(n)
        same_lists(A, B)
        M, N = verify(A)
        assert M == {(i, (i - 1) % n) for i in range(n)} and N == {(i, i) for i in range(n)}
        assert (M, N) == verify(B)
        assert not A.score(N) and len(B.score(N)) == (n - 1) * (n - 2)
    print("Prior-art comparison verified for n=2..20, 50 and 100.")


def main() -> None:
    if not __debug__:
        raise RuntimeError("Use Python without -O: verification requires assertions.")
    examples()
    budgets()
    census()
    alternatives()
    joint()
    prior_art()
    intermediate_scores()
    print("PASS")


if __name__ == "__main__":
    main()

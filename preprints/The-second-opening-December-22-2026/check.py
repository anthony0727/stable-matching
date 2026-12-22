"""Check the second repair with no third-party libraries. See README.md."""

from collections import Counter
from itertools import permutations
from math import prod

N = 100
SIDE = range(N)
E = (49, 50)
F = (2, 0)
OLD = {(i, i) for i in SIDE}
SHIFT = {(i, (i + 1) % N) for i in SIDE}


def profile(case="original"):
    """Complete rankings, and the bans D immediately after the first edit."""
    p, r = {}, {}
    for i in SIDE:
        base = i // 50 * 50
        a = base + (i - 2) % 50
        # The two partners below are in straight, crossed order.
        p[i] = [a, a ^ 1]
        r[a] = [i, i ^ 1]
    # Gains under SHIFT accrue to the first half of P and second half of R.
    for i in range(50):
        p[i + 50].reverse()
        r[i].reverse()

    if case == "swap":
        p[2].reverse()  # a single adjacent comparison in a single list
    elif case == "runner":
        # Replace squares on rows 0,1 and 6,7 with a 3x3 and a forced edge.
        a, b, c, d = 48, 49, 4, 5
        p.update({0: [a, b, c], 1: [b, a], 6: [c, b], 7: [d]})
        r.update({a: [1, 0], b: [6, 0, 1], c: [0, 6], d: [7]})
    elif case != "original":
        raise ValueError(case)

    missing = {(i, j) for i in SIDE for j in p[i]}
    assert missing == {(i, j) for j in SIDE for i in r[j]}
    assert len(missing) == 200 and not missing & (OLD | SHIFT)

    def complete(i, hidden, new, winner):
        top = hidden + [new, i] if winner else [i] + hidden + [new]
        return top + [j for j in SIDE if j not in top]

    P = [complete(i, p[i], (i + 1) % N, i < 50) for i in SIDE]
    R = [complete(j, r[j], (j - 1) % N, j >= 50) for j in SIDE]
    assert all(sorted(row) == list(SIDE) for row in P + R)
    return P, R, missing


def da(P, R, missing):
    """Deferred acceptance by rows, skipping unavailable pairs."""
    free = list(SIDE)
    proposals = [iter(row) for row in P]
    held = {}
    while free:
        i = free.pop()
        for j in proposals[i]:
            if (i, j) in missing:
                continue
            if j in held:
                other = held[j]
                if R[j].index(other) < R[j].index(i):
                    continue
                free.append(other)
            held[j] = i
            break
    return {(i, j) for j, i in held.items()}


def blockers(P, R, outcome):
    left = dict(outcome)
    right = {j: i for i, j in outcome}
    assert len(left) == len(right) == len(outcome)
    result = set()
    for i in SIDE:
        for j in P[i]:
            if j == left.get(i):
                break
            if j not in right or R[j].index(i) < R[j].index(right[j]):
                result.add((i, j))
    return result


def run(P, R, missing):
    """In these examples both sides' optimal stable outcomes coincide."""
    result = da(P, R, missing)
    reverse = da(R, P, {(j, i) for i, j in missing})
    assert result == {(i, j) for j, i in reverse}
    assert len(result) == N and not result & missing
    B = blockers(P, R, result)
    assert B <= missing
    return result, B


def counts(P, R, B):
    """Count unanimous assignments and stable ones, component by component."""
    if len(dict(B)) < N or len({j for i, j in B}) < N:
        return 0, 0  # isolated vertex
    all_counts, stable_counts = [], []
    todo = set(B)
    while todo:
        rows, cols = {next(iter(todo))[0]}, set()
        while True:
            cols = {j for i, j in todo if i in rows}
            linked = {i for i, j in todo if j in cols}
            if linked == rows:
                break
            rows = linked
        if len(rows) != len(cols):
            return 0, 0
        edges = {(i, j) for i, j in todo if i in rows}
        todo -= edges
        num = stable = 0
        for order in permutations(sorted(cols)):
            x = dict(zip(sorted(rows), order))
            if not set(x.items()) <= edges:
                continue
            num += 1
            y = {j: i for i, j in x.items()}
            if not any(
                P[i].index(j) < P[i].index(x[i]) and R[j].index(i) < R[j].index(y[j])
                for i, j in edges
            ):
                stable += 1
        all_counts.append(num)
        stable_counts.append(stable)
    # A blocker of an improvement must also block the restricted outcome.
    return prod(all_counts), prod(stable_counts)


def visible(P, R, missing):
    return (
        [[j for j in P[i] if (i, j) not in missing] for i in SIDE],
        [[i for i in R[j] if (i, j) not in missing] for j in SIDE],
    )


def fixtures():
    P, R, D = profile()
    X, Y, D2 = profile("swap")
    assert D == D2 and Y == R and P[:2] + P[3:] == X[:2] + X[3:]
    assert P[2][:2] == [0, 1] and X[2] == [1, 0] + P[2][2:]
    print("Only P2's first two choices differ: 0,1 -> 1,0.")
    print("Open (49,50), then (2,0). Rankings within each case are fixed.")
    print("allowed    same visible lists/outcome    blockers      stable unanimous")
    for missing in (D | {E}, D, D - {F}):
        assert visible(P, R, missing) == visible(X, Y, missing)
        U, B = run(P, R, missing)
        V, C = run(X, Y, missing)
        assert U == V
        raw, stable = counts(P, R, B)
        alt, swapped = counts(X, Y, C)
        if E in missing:
            assert U == OLD and B == C == {E}
            assert raw == stable == alt == swapped == 0
        elif F in missing:
            assert U == SHIFT and B == C == D
            assert raw == stable == alt == 2**50 and swapped == 2**49
        else:
            assert U == (SHIFT - {(2, 3), (99, 0)}) | {F, (99, 3)}
            assert B == D - {F, (2, 1)} and C == D - {F}
            assert raw == stable == 0 and alt == swapped == 2**49
        print(
            f"{N * N - len(missing):>7}    yes                           "
            f"{len(B):3} / {len(C):3}     {stable:,} / {swapped:,}"
        )

    # Verify each possible individual opening, with no assumption on which
    # (if any) improvement survived. Do not select only the two-pair example.
    hist = Counter()
    for f in sorted(D):
        Q, B = run(P, R, D - {f})
        assert f in Q and counts(P, R, B) == (0, 0)
        hist[len(B), len(Q - SHIFT)] += 1
    print(f"Original: all {hist.total()} single openings give unique perfect outcomes,")
    print(
        "each using the opened pair, with zero strict improvements even ignoring stability."
    )
    print(
        f"Full blockers: {min(hist)[0]} to {max(hist)[0]}; "
        f"{hist[198, 2]} cases change only two couples and leave 198 blockers."
    )

    p, r, bans = profile("runner")
    assert D - bans == {(6, 5), (7, 4)} and bans - D == {(0, 4), (6, 49)}
    assert run(p, r, bans | {E}) == (OLD, {E})
    assert run(p, r, bans) == (SHIFT, bans)
    assert counts(p, r, bans) == (3 * 2**48, 3 * 2**48)
    print(f"Runner-up: {3 * 2**48:,}. Gap from peak: {2**48:,}.")


def twins():
    """Same stable matchings, same old alternatives, same single-opening outcomes."""
    P, R, D = profile()
    X, Y, _ = profile("swap")
    P[3][:2] = X[3][:2] = [0, 1]
    assert P[2][:2] == [0, 1] and X[2] == [1, 0] + P[2][2:]
    assert P[:2] + P[3:] == X[:2] + X[3:] and R == Y
    assert P[3][0] == 0 and R[0][:3] == [0, 3, 2]
    for bans in (D | {E}, D):
        assert visible(P, R, bans) == visible(X, Y, bans)
        assert run(P, R, bans) == run(X, Y, bans)
    assert run(P, R, D | {E}) == (OLD, {E}) and run(P, R, D) == (SHIFT, D)
    assert counts(P, R, D) == counts(X, Y, D) == (2**50, 2**49)
    g = (3, 1)
    survivors = []
    for f in sorted(D):
        bans = D - {f}
        # At most one of R0 and R1 is visible to P2.
        assert visible(P, R, bans) == visible(X, Y, bans)
        Q, B = run(P, R, bans)
        T, C = run(X, Y, bans)
        assert Q == T and f in Q
        assert counts(P, R, B) == (0, 0)
        if f == F:
            assert Q == (SHIFT - {(2, 3), (99, 0)}) | {F, (99, 3)}
            assert B == D - {F, (2, 1)} and C == D - {F}
        if f == g:
            assert (0, 0) in Q
        alt = counts(X, Y, C)
        if alt != (0, 0):
            survivors.append((f, alt))
    assert survivors == [(F, (2**49, 2**49))]
    # Check the two non-favorites in the second twin together too.
    Q, B = run(X, Y, D - {F, g})
    assert (0, 0) in Q and counts(X, Y, B) == (0, 0)
    print("Twins: all 200 allowed single-opening inputs and unique outcomes agree.")
    print("Both start at half. Openings preserving alternatives: none vs (2,0) only.")


def no_uniqueness():
    """Same proposer side; if the intermediate stable outcome is not unique."""

    def full(row):
        return row + [k for k in SIDE if k not in row]

    P = [full([i, i ^ 1, (i + 2) % N]) for i in SIDE]
    R = [full([j ^ 1, j, (j - 2) % N]) for j in SIDE]
    P[98], P[2] = full([98, 99, 0, 4]), full([2, 3, 4, 0])
    R[0], R[4] = full([1, 2, 0, 98]), full([5, 4, 98, 2])
    D = {(i, j) for i in SIDE for j in (i, i ^ 1)}
    H0 = {(i, (i + 2) % N) for i in SIDE}
    H1 = (H0 - {(98, 0), (2, 4)}) | {(98, 4), (2, 0)}
    fewer = D - {(0, 0)}
    assert da(P, R, D) == H0 and blockers(P, R, H0) == D
    assert not H1 & D and blockers(P, R, H1) == fewer
    assert da(P, R, fewer) == H1
    assert counts(P, R, D) == (2**50, 2**50)
    assert counts(P, R, fewer) == (2**49, 2**49)
    print(
        "Nonunique intermediate market: same-side DA goes from peak to half, not zero."
    )


def nonunique_after_repair():
    """Unique M, same first repair; only the intermediate uniqueness fails."""
    P, R, D = profile()

    def before(lists, owner, new, old):
        row = lists[owner]
        row.remove(new)
        row.insert(row.index(old), new)

    before(P, 0, 2, 0)
    before(P, 1, 8, 1)
    before(P, 7, 2, 7)
    before(R, 2, 7, 4)
    before(R, 2, 0, 7)
    before(R, 8, 1, 7)
    f = (4, 2)
    Q = (SHIFT - {(1, 2), (7, 8)}) | {(1, 8), (7, 2)}
    assert run(P, R, D | {E}) == (OLD, {E})
    assert da(P, R, D) == SHIFT and blockers(P, R, SHIFT) == D
    assert not Q & D and blockers(P, R, Q) == D - {f}
    assert da(P, R, D - {f}) == Q
    assert counts(P, R, D) == (2**50, 2**50)
    assert counts(P, R, D - {f}) == (2**49, 2**49)
    print("Even starting from unique M with just one blocker: 0 -> peak -> half.")


def local_orders():
    """Run a separate exhaustive local stability test on the seven-edge component."""
    from itertools import product

    # Columns a, b, c and rows 0, 1, 6 are relabelled 0, 1, 2.
    rows = ((0, 1, 2), (1, 0), (2, 1))
    cols = ((1, 0), (2, 0, 1), (0, 2))
    edges = {(i, j) for i in range(3) for j in rows[i]}
    assignments = [
        set(enumerate(p)) for p in permutations(range(3)) if set(enumerate(p)) <= edges
    ]
    assert len(assignments) == 3
    profiles = set()
    tested = 0
    for orders in product(*(permutations(options) for options in rows + cols)):
        tested += 1
        P, R = orders[:3], orders[3:]
        for pairs in assignments:
            x, y = dict(pairs), {j: i for i, j in pairs}
            if any(
                P[i].index(j) < P[i].index(x[i]) and R[j].index(i) < R[j].index(y[j])
                for i, j in edges - pairs
            ):
                break
        else:
            profiles.add(orders)
    assert tested == 576
    assert profiles == {rows + cols, tuple(row[::-1] for row in rows + cols)}
    print(
        "Seven-edge component: exactly 2 of 576 local profiles stabilize all 3 choices."
    )


def two_at_once():
    """At the half threshold a batch of two can preserve every alternative."""
    P, R, squares = profile()
    core = squares - {F, (3, 1)}
    batch = {F, (2, 5)}
    D = core | batch

    def pref(top):
        return top + [i for i in SIDE if i not in top]

    P[2] = pref([1, 0, 5, 3, 2])
    P[3] = pref([0, 4, 3])
    R[1] = pref([1, 2, 0])
    R[5] = pref([5, 6, 7, 2, 4])
    assert len(D) == 200 and not D & (OLD | SHIFT)
    assert {i for i, j in D if j == 1} == {2}
    assert run(P, R, D | {E}) == (OLD, {E})
    assert run(P, R, D) == (SHIFT, D)
    Q = (SHIFT - {(2, 3), (99, 0)}) | {F, (99, 3)}
    assert run(P, R, core) == (Q, core)
    assert counts(P, R, D) == counts(P, R, core) == (2**49, 2**49)
    print("Redesigned batch: opening (2,0) and (2,5) together preserves all 2^49.")


def graph_sweep():
    """Independently enumerate perfect matchings of every graph through 4+4."""
    total = 0
    for n in range(5):
        terms = [
            sum(1 << (i * n + j) for i, j in enumerate(cols))
            for cols in permutations(range(n))
        ]
        for mask in range(1 << (n * n)):
            total += 1
            matches = [p for p in terms if p & mask == p]
            if not matches:
                continue
            r = mask.bit_count() - n
            bound = 1 << (r // 2)
            assert len(matches) <= bound
            if r % 2 == 0:
                if len(matches) > bound // 2:
                    union = 0
                    for p in matches:
                        union |= p
                    assert union == mask
                neighbors = [(mask >> (n * i)) & ((1 << n) - 1) for i in range(n)]
                simple = all(
                    s.bit_count() <= 2 and neighbors.count(s) == s.bit_count()
                    for s in neighbors
                )
                if simple:
                    assert len(matches) == bound
                else:
                    assert 4 * len(matches) <= 3 * bound
    print(
        f"Perfect matching bounds and coverage: {total:,} labelled graphs (0..4 per side)."
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O: assertions are part of the checks.")
    fixtures()
    twins()
    no_uniqueness()
    nonunique_after_repair()
    local_orders()
    two_at_once()
    graph_sweep()
    print("PASS")

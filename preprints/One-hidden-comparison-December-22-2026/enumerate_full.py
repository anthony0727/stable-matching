"""Cross-check all constructed examples of sizes 7 to 13 in the full repository.

Run from the manuscript directory with PYTHONPATH=../.. python3.13 -B enumerate_full.py
Uses the first paper's DA and scoring functions, not the new DA, pinning,
poset or solver implementations. Exhaustive for each supplied pair of profiles,
not an enumeration of all markets.
"""

from one_edge import blockers, da, square
from budget import closed, construct


def full(P, R):
    """Enumerate all full stable permutations by pruning blocked partial ones."""
    n = len(P)
    # Bit i*n+j records that the endpoint on this side would prefer (i,j).
    left = [[sum(1 << (i*n + j) for j in row[:row.index(y)]) for y in range(n)]
            for i, row in enumerate(P)]
    right = [[sum(1 << (i*n + j) for i in row[:row.index(x)]) for x in range(n)]
             for j, row in enumerate(R)]
    stable = set()

    def visit(i, used, prefix, want_left, want_right):
        if i == n:
            stable.add(prefix)
            return
        for j in range(n):
            if used & (1 << j):
                continue
            a = want_left | left[i][j]
            b = want_right | right[j][i]
            # Two already assigned people would block every completion.
            if not a & b:
                visit(i + 1, used | (1 << j), prefix + (j,), a, b)

    visit(0, 0, (), 0, 0)
    return stable


def case(n, m):
    z = construct(n, m)
    alt = z.second()
    H = square(n) - z.D

    def outcome(G):
        opposite = {(j, i) for i, j in G}
        X = da(z.P, z.R, G)
        assert len(X) == n
        for P in (z.P, alt):
            assert da(P, z.R, G) == X
            assert {(i, j) for j, i in da(z.R, P, opposite)} == X
        return X

    M, N = outcome(H - {z.e}), outcome(H)
    for P in (z.P, alt):
        assert blockers(P, z.R, M) == {z.e}
        assert blockers(P, z.R, N) == z.D
    openings = {h: outcome(H | {h}) for h in z.D}
    Q = openings[z.f]

    def compare(P):
        S = full(P, z.R)

        def improvements(X):
            E = blockers(P, z.R, X)
            return {t for t in S if set(enumerate(t)) <= E}

        return S, improvements(N), improvements(Q)

    SA, A, after_a = compare(z.P)
    SB, B, after_b = compare(alt)
    assert SA == SB and A == B == after_b and B and not after_a
    expected = closed(n, m)
    if expected is not None:
        assert len(B) == expected


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run with assertions enabled')
    total = 0
    for n in range(7, 14):
        budgets = range(n + 1, n*n - 6*n + 15)
        for m in budgets:
            case(n, m)
        total += len(budgets)
        print(f'n={n}: {len(budgets)} budgets')
    print(f'{total} constructed pairs of profiles verified.')

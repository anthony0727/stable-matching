"""Blocking pairs vs. simultaneous alternatives: the exact range and witnesses.

Python 3.10+, no dependencies. See FRONTIER.md for the proof and
lean/OneEdge/Frontier.lean for the joint interval theorem.
"""

import argparse

from one_edge import Edges, Market, square


def interval(n: int, h: int, d: int) -> tuple[int, int]:
    """Both outcomes perfect, h allowed pairs after, at least d disjoint alternatives."""
    if d < 1 or n < 2*d + 4:
        raise ValueError("require d >= 1 and n >= 2*d + 4")
    if not 2*n <= h <= n*n - n*d:
        raise ValueError(f"allowed pairs must be in [{2*n}, {n*n - n*d}]")
    return n*d, min(n*n - h, (n-1)**2 - (d+2)*(n-d-2))


def witness(n: int, h: int, d: int, b: int | None = None) -> tuple[Market, list[Edges]]:
    """Fix the allowed lists first. Only the positions of forbidden edges vary with b."""
    low, high = interval(n, h, d)
    if b is None:
        b = high
    if not low <= b <= high:
        raise ValueError(f"blocker count must be in [{low}, {high}]")

    a = d + 2
    M = {(i, i) for i in range(n)}
    N = {(i, (i+1) % n) for i in range(n)}
    base = M | N
    off = square(n) - base
    eligible = {(i, j) for i, j in off if i >= a or j < a}
    shifts = []
    for k in range(1, d+1):
        layer = set()
        for start, size in ((0, a), (a, n-a)):
            layer.update((start+i, start+(i-k) % size) for i in range(size))
        shifts.append(layer)
    levels = {q: k for k, layer in enumerate(shifts, 1) for q in layer}
    # Reserve the maximal set of blockers, then pad H outside that set.
    optional = sorted(eligible - levels.keys())[:high-low]
    H = base | set(sorted(off - levels.keys() - set(optional))[:h-2*n])
    extra = set(optional[:b-low])

    def tier(i, j, winner):
        q = (i, j)
        if q in M:
            return d+3 if winner else 0
        if q in N:
            return d+2
        if q in levels:
            return levels[q] if winner else d+1-levels[q]
        return d+1 if q in extra else d+4

    P = [sorted(range(n), key=lambda j: tier(i, j, i < a)) for i in range(n)]
    R = [sorted(range(n), key=lambda i: tier(i, j, j >= a)) for j in range(n)]
    return Market(P, R, H, (a-1, a)), shifts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("-n", type=int, default=100, help="people per side")
    parser.add_argument("-d", type=int, default=1, help="required edge-disjoint alternatives")
    parser.add_argument("--allowed", type=int, help="allowed after insertion (default 2n)")
    parser.add_argument("--blockers", type=int, help="target score (default maximum)")
    args = parser.parse_args()
    n, d = args.n, args.d
    h = 2*n if args.allowed is None else args.allowed
    try:
        lo, hi = interval(n, h, d)
        market, family = witness(n, h, d, args.blockers)
    except ValueError as exc:
        parser.error(str(exc))
    old, new = market.run()
    B = market.score(new)
    if (len(old) != n or len(new) != n or market.score(old) != {market.e}
            or market.e not in new or B & market.H or len(market.H) != h
            or len(B) != (hi if args.blockers is None else args.blockers)
            or len(set.union(*family)) != n*d
            or any(len(X) != n or not X <= B or market.score(X) for X in family)):
        raise RuntimeError("witness failed validation")
    print(f"n={n}, h={h}, d={d}: attainable blocker counts {lo:,} to {hi:,}.")
    print(f"Added {market.e}. Full blockers: 1 -> {len(B):,}.")
    print(f"Verified stable, unanimous alternatives with no repeated pair: {d}.")

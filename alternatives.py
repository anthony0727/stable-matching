"""Two complementary constructions for unanimous alternatives. See ALTERNATIVES.md."""

import argparse
from itertools import product

from one_edge import Edges, Market, neighbors, rankings, ranks, square


def _cycle(n: int, layers: list[Edges]) -> Market:
    mid = n // 2
    M = {(i, i) for i in range(n)}
    N = {(i, (i + 1) % n) for i in range(n)}
    winners = {(int(i >= mid), i) for i in range(n)}
    P, R = rankings(n, M, N, winners, layers)
    return Market(P, R, square(n).difference(*layers), (mid - 1, mid))


def square_assignment(n: int, choice: int) -> Edges:
    """Bit r crosses the square of proposers 2r and 2r+1. No earlier choices are built."""
    if n < 12 or n % 4:
        raise ValueError("n must be a multiple of 4 and at least 12")
    if not 0 <= choice < 2 ** (n // 2):
        raise ValueError(f"choice must be between 0 and {2 ** (n // 2) - 1}")
    half = n // 2
    pairs = set()
    for base in (0, half):
        for k in range(0, half, 2):
            u, v = base + k, base + (k - 2) % half
            cross = (choice >> (u // 2)) & 1
            pairs.update(((u, v + cross), (u + 1, v + 1 - cross)))
    return pairs


def two_missing(n: int) -> Market:
    """Only two forbidden partners per person after insertion, n/2 hidden squares."""
    straight = square_assignment(n, 0)
    crossed = square_assignment(n, 2 ** (n // 2) - 1)
    return _cycle(n, [straight, crossed])


def shift_layers(n: int, split: int, d: int) -> list[Edges]:
    """Shift back 1 through d places separately in [0, split) and [split, n).

    Both blocks leave room for the diagonal and forward shift. The
    independent construction splits at n // 2; the frontier uses d + 2.
    """
    if not 1 <= d <= min(split, n - split) - 2:
        raise ValueError("each block needs at least d + 2 people")
    blocks = (range(split), range(split, n))
    return [
        {(i, block[k - shift]) for block in blocks for k, i in enumerate(block)}
        for shift in range(1, d + 1)
    ]


def disjoint(n: int, d: int) -> tuple[Market, list[Edges]]:
    """Return d unanimous alternatives that do not share even one couple."""
    if not 1 <= d <= n // 2 - 2:
        raise ValueError("require 1 <= d <= floor(n/2) - 2")
    layers = shift_layers(n, n // 2, d)
    return _cycle(n, layers), layers


def certify_squares(market: Market) -> int:
    """Recover the squares from the observed blockers and check all local states."""
    n = len(market.P)
    M, N = market.run()
    outside = market.score(N)
    if (
        len(M) != n
        or len(N) != n
        or market.score(M) != {market.e}
        or outside != square(n) - market.H
    ):
        raise ValueError("not a complete single repair with every missing edge blocking")
    # A unanimous alternative must use only blocking edges.
    opt, rev = neighbors(n, outside)
    if any(len(row) != 2 for row in opt + rev):
        raise ValueError("not exactly two blocking partners per person")
    if any(opt[i] != opt[k] for i in range(n) for j in opt[i] for k in rev[j]):
        raise ValueError("blockers do not form disjoint squares")
    # For an edge inside one square: either the endpoints marry, or both take
    # their other options. Between squares all four choices are independent.
    pr, rr = ranks(market.P), ranks(market.R)
    for i, j in product(range(n), repeat=2):
        for x, y in product(opt[i], rev[j]):
            if (x == j) != (y == i):
                continue
            if pr[i][j] < pr[i][x] and rr[j][i] < rr[j][y]:
                raise ValueError(f"pair {(i, j)} blocks an alternative")
    return 2 ** (n // 2)


def main() -> None:
    parser = argparse.ArgumentParser(description="Verify all combinations of independent squares.")
    parser.add_argument("-n", type=int, default=100)
    parser.add_argument("--choice", type=int, help="show and check one zero-based alternative")
    args = parser.parse_args()
    try:
        market = two_missing(args.n)
        if args.choice is not None:
            selected = square_assignment(args.n, args.choice)
    except ValueError as exc:
        parser.error(str(exc))
    print(f"n={args.n}, add {market.e}, allowed pairs: {len(market.G)} -> {len(market.H)}")
    print(f"Unanimous alternatives stable in the full market: {certify_squares(market):,}")
    if args.choice is not None:
        _, after = market.run()
        if len(selected) != args.n or not selected <= market.score(after) or market.score(selected):
            raise ValueError("selected matching failed the unanimity or full-stability check")
        print(f"Choice {args.choice}: all {2 * args.n} strictly prefer it, 0 full-market blockers.")
        print("Receiver for each proposer in order:", [j for i, j in sorted(selected)])


if __name__ == "__main__":
    main()

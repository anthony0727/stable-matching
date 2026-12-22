"""Apply identical masks to different preference completions. See PROOF.md §5."""

from one_edge import Edges, Market


def comparison(n: int) -> tuple[Market, Market]:
    """Proposition 2.1(b) of Gonczarowski et al. (2019), then our modification.

    Neither mask is part of the original proposition. Indices start at zero.
    """
    if n < 2:
        raise ValueError("n must be at least 2")
    ids = list(range(n))
    P = [[0, n - 1] + ids[1:-1]] + [ids.copy() for _ in ids[1:]]
    R = [ids.copy() for _ in ids]
    old = {(i, (i - 1) % n) for i in ids}
    new = {(i, i) for i in ids}
    allowed = old | new
    edge = (0, 0)

    # Reposition the omitted partners without reversing the two allowed options.
    P2 = [P[0].copy()] + [[i - 1] + [j for j in ids if j not in (i - 1, i)] + [i] for i in ids[1:]]
    R2 = [[i for i in ids if i not in (j, j + 1)] + [j, j + 1] for j in ids[:-1]] + [R[-1].copy()]
    return Market(P, R, allowed, edge), Market(P2, R2, allowed.copy(), edge)


def select_blockers(market: Market, keep: Edges) -> Market:
    """Keep precisely these later blockers without changing either allowed list."""
    _, new = market.run()
    left = dict(new)
    right = {j for _, j in new}
    blockers = market.score(new)
    forced = {(i, j) for i, j in blockers if i not in left and j not in right}
    if not forced <= keep <= blockers:
        raise ValueError("select a subset of the later blockers including all pairs of singles")
    retained = market.H | keep
    # Stable sorts keep every allowed comparison, including the inserted pair.
    P = [sorted(row, key=lambda j: (i, j) not in retained) for i, row in enumerate(market.P)]
    R = [sorted(row, key=lambda i: (i, j) not in retained) for j, row in enumerate(market.R)]
    return Market(P, R, market.H.copy(), market.e)


def main() -> None:
    for n in (3, 10, 100):
        for label, market in zip(
            ("published rankings", "modified rankings"), comparison(n), strict=True
        ):
            M, N = market.run()
            print(
                f"n={n}, {label}, full blockers: {len(market.score(M))} -> {len(market.score(N))}"
            )


if __name__ == "__main__":
    main()

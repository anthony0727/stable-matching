"""Deferred acceptance, full-market scoring, and sharp single-repair witnesses."""

import argparse
import json
from dataclasses import dataclass
from itertools import product

Pair = tuple[int, int]
Edges = set[Pair]
Lists = list[list[int]]


def square(n: int) -> Edges:
    return set(product(range(n), repeat=2))


def ranks(rows: Lists) -> list[dict[int, int]]:
    """Invert each ordered list once. A smaller rank means a better partner."""
    return [{partner: k for k, partner in enumerate(row)} for row in rows]


def neighbors(n: int, edges: Edges) -> tuple[Lists, Lists]:
    """Index both ends of an edge set in numerical, not preference, order."""
    left = [[] for _ in range(n)]
    right = [[] for _ in range(n)]
    for i, j in sorted(edges):
        left[i].append(j)
        right[j].append(i)
    return left, right


def da(P: Lists, R: Lists, allowed: Edges) -> Edges:
    """Run proposer-side deferred acceptance from scratch on allowed pairs."""
    rank = ranks(R)
    remaining = [iter(row) for row in P]
    held = {}
    free = list(range(len(P)))
    while free:
        i = free.pop()
        for j in remaining[i]:
            if (i, j) not in allowed:
                continue
            if j in held:
                other = held[j]
                if rank[j][other] < rank[j][i]:
                    continue
                free.append(other)
            held[j] = i
            break
    return {(i, j) for j, i in held.items()}


def blockers(P: Lists, R: Lists, matching: Edges) -> Edges:
    """Return all full-market blockers, including forbidden pairs, in O(n²).

    A proposer need only scan up to the current partner. A single proposer
    scans the whole row, and a single receiver accepts any partner.
    """
    left = dict(matching)
    right = {j: i for i, j in matching}
    if len(left) != len(matching) or len(right) != len(matching):
        raise ValueError("a participant has two partners")
    rank = ranks(R)
    result = set()
    for i, row in enumerate(P):
        for j in row:
            if left.get(i) == j:
                break
            if j not in right or rank[j][i] < rank[j][right[j]]:
                result.add((i, j))
    return result


@dataclass
class Market:
    """P[i], R[j] are full preference lists (best first); H is the new graph."""

    P: Lists
    R: Lists
    H: Edges
    e: Pair

    @property
    def G(self) -> Edges:
        return self.H - {self.e}

    def run(self) -> tuple[Edges, Edges]:
        return da(self.P, self.R, self.G), da(self.P, self.R, self.H)

    def score(self, matching: Edges) -> Edges:
        return blockers(self.P, self.R, matching)

    def record(self) -> dict:
        """Serialize the inputs and independently calculated DA outputs."""
        M, N = self.run()
        return {
            "n": len(self.P),
            "proposer_lists": self.P,
            "receiver_lists": self.R,
            "allowed_before": sorted(self.G),
            "added_pair": self.e,
            "matching_before": sorted(M),
            "matching_after": sorted(N),
            "full_blockers_before": sorted(self.score(M)),
            "full_blockers_after": sorted(self.score(N)),
        }


def bound(n: int, h: int, lost: int = 0) -> int:
    """Maximum full-market blocker count after the repair, for feasible inputs."""
    if n < 2 or lost not in (0, 1):
        raise ValueError("n must be at least 2 and lost must be 0 or 1")
    low, high = n + 2 - lost, n * n - lost
    if not low <= h <= high:
        raise ValueError(f"allowed must be in [{low}, {high}] for n={n}, lost={lost}")
    t = min(n, h - n + lost)
    return min(n * n - h, (n - 3) * t + 2 + lost)


def rankings(
    n: int, M: Edges, N: Edges, winners: set[Pair], layers: list[Edges]
) -> tuple[Lists, Lists]:
    """Build full lists with hidden layers. Winners are (side, index), P side 0."""
    before, after = neighbors(n, M), neighbors(n, N)
    indexed = [neighbors(n, layer) for layer in layers]

    def side_lists(side: int) -> Lists:
        old, new = before[side], after[side]
        rows = []
        for i in range(n):
            x = [j for layer in indexed for j in layer[side][i]]
            if (side, i) in winners or old[i] == new[i]:
                top = x + new[i] + old[i]
            else:
                top = old[i] + x[::-1] + new[i]
            rows.append(list(dict.fromkeys(top + list(range(n)))))
        return rows

    return side_lists(0), side_lists(1)


def witness(n: int, h: int, lost: int = 0) -> Market:
    """An extremal instance for every feasible (n,h,lost), as in PROOF.md."""
    bound(n, h, lost)  # Reject impossible budgets before constructing a market.
    t = min(n, h - n + lost)
    M = {(i, i) for i in range(n)}
    N = {(i, (i + 1) % t) for i in range(t - lost)} | {(i, i) for i in range(t, n)}
    winners = {(0, 0)} | {(1, j) for j in range(1, t)}
    spare = square(n) - (M | N)
    marked = {(i, j) for i, j in spare if 1 <= i < t or j == 0}
    # With a broken cycle, the two singles must stay forbidden to each other.
    order = sorted(marked, key=lambda pair: (pair != (t - 1, 0), pair))
    order += sorted(spare - marked)
    H = square(n) - set(order[: n * n - h])
    P, R = rankings(n, M, N, winners, [marked - H])
    return Market(P, R, H, (0, 1))


def main():
    parser = argparse.ArgumentParser(description="Construct and replay a worst-case repair.")
    parser.add_argument("-n", type=int, default=10, help="people on each side (default 10)")
    parser.add_argument(
        "--allowed", type=int, help="pairs allowed AFTER insertion (default 2n - lost)"
    )
    parser.add_argument(
        "--lost", type=int, choices=(0, 1), default=0, help="number of lost matches"
    )
    parser.add_argument("--json", action="store_true", help="print full lists, graphs and outcomes")
    args = parser.parse_args()
    n, lost = args.n, args.lost
    h = 2 * n - lost if args.allowed is None else args.allowed
    try:
        market = witness(n, h, lost)
    except ValueError as exc:
        parser.error(str(exc))
    record = market.record()
    before = len(record["full_blockers_before"])
    after = len(record["full_blockers_after"])
    if (
        record["full_blockers_before"] != [market.e]
        or len(record["matching_before"]) != n
        or len(record["matching_after"]) != n - lost
        or after != bound(n, h, lost)
    ):
        raise RuntimeError("generated instance failed its claimed bound")
    if args.json:
        print(json.dumps(record, indent=2))
    else:
        print(f"n={n}, add {market.e}, allowed pairs: {h - 1} -> {h}")
        print(f"Matches: {n} -> {n - lost}")
        print(f"Full-market blocking pairs: {before} -> {after} (sharp bound: {bound(n, h, lost)})")


if __name__ == "__main__":
    main()

# Examples and finite checks

[Overview](../overview.pdf) · [Joint theorem](../FRONTIER.md) · [Benchmark](../PROOF.md) · [Unanimous alternatives](../ALTERNATIVES.md) · [Expected output](../results.txt)

## Run it

These first-opening examples use only the Python 3.10+ standard library.
For checks across all three papers, see [the full suite](../README.md#reproduce-the-examples).

```sh
git clone https://github.com/anthony0727/stable-matching.git
cd stable-matching

python3 frontier.py -n 6 --allowed 12 -d 1 --blockers 13  # any score from 6 to 16
python3 frontier.py -n 100 -d 1 --allowed 200             # upper endpoint 9,510
python3 compare.py                            # same matches: 1 -> 0 vs. 1 -> 9,702
python3 alternatives.py -n 100                # 50 squares, each with two choices
python3 alternatives.py -n 100 --choice 1125899906842623  # last of 2^50, all crossed
python3 one_edge.py                           # 10 per side: 1 -> 72
python3 one_edge.py -n 10 --allowed 19 --lost 1   # 1 -> 73
python3 one_edge.py -n 4 --json               # rankings, allowed pairs, outcomes and blockers
python3 check.py                              # first-opening checks
```

The default budget is $2n-L$. JSON pairs use zero-based indices
`[proposer, receiver]`. Matchings omit singles. The generator returns a
[Market](../one_edge.py); you can also [load your own rankings](#replay-a-single-market).

```python
from one_edge import witness

market = witness(n=10, h=20, lost=0)
before, after = market.run()
assert market.score(before) == {(0, 1)}
assert len(market.score(after)) == 72
assert not (market.score(after) & market.H)
```

## Fix the allowed lists, change only forbidden comparisons

The six-by-six [worked example](../FRONTIER.md#six-per-side) has
eleven attainable blocker counts. Here are both endpoints.

```python
from frontier import interval, witness

assert interval(6, 12, 1) == (6, 16)
lo, S = witness(6, 12, 1, 6)
hi, T = witness(6, 12, 1, 16)
assert (lo.H, lo.e, lo.run(), S) == (hi.H, hi.e, hi.run(), T)
for market, b in ((lo, 6), (hi, 16)):
    M, N = market.run()
    assert market.score(M) == {market.e} and len(market.score(N)) == b
    assert S[0] <= market.score(N) and not market.score(S[0])
```

## Trace four couples by hand

Entries are partner indices, best first. The last column lists the only
pairs proposers may use initially. [Machine-readable example](four.json)

| $i$ | Proposer $P_i$ ranks receivers | Receiver $R_i$ ranks proposers | Initially allowed for $P_i$ |
|:--:|:--|:--|:--|
| 0 | 1, 0, 2, 3 | 0, 2, 1, 3 | 0 |
| 1 | 1, 3, 0, 2 | 2, 3, 0, 1 | 1, 2 |
| 2 | 2, 1, 0, 3 | 3, 1, 2, 0 | 2, 3 |
| 3 | 3, 2, 1, 0 | 1, 2, 3, 0 | 0, 3 |

**Before:** the four diagonal pairs are matched. Only $(P_0,R_1)$ would
both prefer to switch. **Allow that pair.** They are now mutual first
choices among allowed options. This forces $P_1$ to $R_2$, $P_2$ to $R_3$,
and $P_3$ to $R_0$.

| Proposer | Old partner | New partner | Receivers who now block with this proposer |
|:--:|:--:|:--:|:--|
| 0 | 0 | 1 | none |
| 1 | 1 | 2 | 0, 3 |
| 2 | 2 | 3 | 0, 1 |
| 3 | 3 | 0 | 1, 2 |

That is **1 → 6**, the maximum at $n=4,h=8,L=0$. For example, $P_1$
now prefers $R_0$ to $R_2$, and $R_0$ prefers $P_1$ to $P_3$. Before the
change both had their first choices.

## Choose the blockers

Keep just two of the six blocking pairs above. Moving other forbidden
partners to the end of the lists changes neither restricted outcome.
Run this from the repository root:

```python
from compare import select_blockers
from one_edge import witness

original = witness(4, 8)
old, new = original.run()
keep = {(1, 3), (3, 2)}
other = select_blockers(original, keep)
assert other.run() == (old, new)
assert other.score(old) == {original.e}
assert other.score(new) == keep
```

The checker replays all 64 subsets, then all 64 choices with one match
lost and the pair of singles retained. The [Lean proof](../lean/OneEdge/Comparison.lean)
works for every feasible market size, budget and loss.

## Replay a single market

Both JSON files use integer indices from 0. Each row in `proposer_lists`
or `receiver_lists` is a complete ranking, best first. Each pair is
`[proposer, receiver]`. Add `added_pair` to `allowed_before` to get the
second graph. Matchings omit singles. Both lists of blockers score all
pairs, even those absent from the graph.

- [four.json](four.json) is the worked example: **1 → 6**. Rebuild with
  `python3 one_edge.py -n 4 --json` from the repository root.
- [unused.json](unused.json) exercises the unused-edge lemma: **1 → 0**.
  The added pair (0,1) blocks the original diagonal. Let proposers 1 and 2 go
  first. Receiver 1 then accepts proposer 0, displacing proposer 1. Proposer 1 displaces proposer
  2 at receiver 2. Receiver 1 then trades up to proposer 2, so proposer
  0 returns to receiver 0. The new edge changes the outcome without
  appearing in it.

To load either file from the repository root:

```python
import json
from pathlib import Path
from one_edge import Market

data = json.loads(Path("examples/unused.json").read_text())
e = tuple(data["added_pair"])
G = set(map(tuple, data["allowed_before"]))
case = Market(data["proposer_lists"], data["receiver_lists"], G | {e}, e)
M, N = case.run()
print(sorted(M), "->", sorted(N))
print(sorted(case.score(M)), "->", sorted(case.score(N)))
```

## What is checked?

- For the [joint theorem](../FRONTIER.md), **8,985** witnesses cover
  every predicted feasible $(n,h,d,b)$ for $6\le n\le10$, $d\ge1$.
  The checker compares allowed lists and designated alternatives
  across scores, and tests the endpoints for $n=100$, $d=1,2,48$.
  This tests the construction, not the impossibility of larger scores.
- [The checker](../check.py) verifies **1,122** extremal witnesses over all
  feasible budgets for $2\le n\le12$. It also checks uniqueness by removing
  mutual first choices and runs deferred acceptance in both directions.
- The [3-by-3 census](census-3.csv) covers every qualifying
  preference profile and allowed graph up to relabeling. It compares DA
  against all 34 partial or perfect assignments. [Method and column definitions](#what-the-3-by-3-rows-count)
- For the [two-market comparison](../compare.py), the checker verifies that the
  allowed rankings and both matchings agree at $n=2$ through $20$, $50$ and $100$.
- For the [50 squares](../ALTERNATIVES.md), the checker verifies every
  possible choice of partners at each edge without looping through
  $2^{50}$ assignments. It also enumerates all the alternatives directly
  at $n=12,16,20$ and compares them with the [indexed choices](../ALTERNATIVES.md#verification).
  The separate edge-disjoint construction is checked through $n=20$ and
  at $n=100$ with 48 alternatives. [See the output](../results.txt)

## What the 3-by-3 rows count

[The CSV](census-3.csv) covers labeled preference profiles and allowed
graphs, not simulation runs. It conditions on the original DA outcome
being perfect and the inserted edge being its only full-market blocker.

The [checker](../check.py) fixes the old matching to the diagonal and the
added pair to (0,1). It enumerates all 6⁶ = 46,656 strict profiles and,
for profiles passing the sole-blocker condition, all 2⁵ = 32 possible
old graphs containing the diagonal but not (0,1). It retains only cases
where DA actually returns that diagonal. For each graph it also computes
the proposer-optimal stable solution by enumerating **all 34 matchings**,
including partial ones, and minimizing the sum of proposer ranks over
feasible stable outcomes. Being single ranks last.

To restore labels, multiply each count by 36: six choices for the old
matching, then six off-diagonal choices for the added pair. The initial
matching and the sole blocking pair are determined in every qualifying
case, so this does not double count. The 740 unused-edge cases in the
checker output are **before** this multiplication.

| Column | Definition |
|---|---|
| `allowed_after` | Number of allowed edges after insertion |
| `perfect_before_sole_blocker_added` | Number of qualifying labeled transitions |
| `after_0`, `after_1`, `after_more_than_1` | Counts by full-market blocker count after insertion |
| `worse_percent` | 100 times the last count divided by the qualifying count |
| `post_imperfect` | Count that lost one match |
| `worse_and_post_perfect` | Count where blockers increased and all participants remained matched |
| `max_after` | Largest full-market blocker count, combining both outcomes |

For example, with six pairs allowed after insertion, 182,412 of 906,048
qualifying transitions got worse. Just 3,600 of those regressions left
everyone matched. These fractions are specific to this enumeration,
not estimates of prevalence in larger markets.

## Interactive studies

[Explore all five studies](https://anthony0727.github.io/stable-matching/).
To work offline, open [docs/index.html](../docs/index.html) from a complete
checkout. No build or server is required. The first tab replays the
construction. Use the second tab to inspect the numbers, run the examples
or change the parameters. Space pauses the replay; the left and right
arrows step through it. The information button links to the proofs.
The older self-contained
[demo.html](../demo.html) also works as a single download.

From the repository root, with Python 3.13 and Node.js 22 on PATH:

```sh
python3.13 -B check_visuals.py
# PASS: 65852 visual checks
# PASS: 65 replay cases
```

[The checker](../check_visuals.py) compares the JavaScript with the
manuscripts’ Python constructions, using only the standard libraries.

| Interactive study | Reference and scope |
|:--|:--|
| [Frontier](https://anthony0727.github.io/stable-matching/#frontier) | [frontier.py](../frontier.py): both endpoints at small sizes and selected larger budgets |
| [Second opening](https://anthony0727.github.io/stable-matching/#opening) | [check.py](../preprints/The-second-opening-December-22-2026/check.py): assignments, blocker counts and unanimous alternatives for all 200 choices in all three profiles |
| [Hidden comparison](https://anthony0727.github.io/stable-matching/#budgets) | [budget.py](../preprints/One-hidden-comparison-December-22-2026/budget.py): all budgets for sizes 1–12, 99 and 100, including unknown versus zero |
| [Cascade](https://anthony0727.github.io/stable-matching/#cascade) | [one_edge.py](../one_edge.py): rankings, both outcomes and full blocker sets for the two loss cases |
| [Squares](https://anthony0727.github.io/stable-matching/#squares) | [alternatives.py](../alternatives.py): five selected assignments against both restricted outcomes |

The [player](../docs/replay.js) records proposals directly from the
[deferred-acceptance routine](../docs/engine.js) that computes the outcome.
The [replay checks](../tests/visuals.cjs) compare eligible preference
lists, proposals and held assignments in the three displayed cascades
against independent Python computations. They also check every layer of
the disjoint alternatives for 12, 24 and 100 per side. The animations show particular
constructions, not the whole space of markets.

These are comparisons of implementations, not independent theorem proofs.

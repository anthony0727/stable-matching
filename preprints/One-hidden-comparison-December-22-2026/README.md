# One hidden comparison under a forbidden-pair budget

**Anthony W. Jung · December 22, 2026 · AI-assisted research preprint**

[Compare exact and capped budgets ↗](https://anthony0727.github.io/stable-matching/#budgets) · [PDF](paper.pdf) · [Research index](../../README.md)

[LaTeX source](build/main.tex) · [Constructions and event counts](budget.py) · [Checks](check.py) · [Results](results.txt)

Two profiles differ in one adjacent comparison between forbidden partners. They have the same full stable set and the same observed lists and unique perfect outcomes before and after every individual opening. How much can they differ in the number of full stable matchings *everyone* prefers to one of those outcomes? The paper specifies the initial two markets and all controls.

[Which observations matter?](OBSERVATIONS.md) · [Exact search](EXACT.md) · [Partial AnTT checks](antt/README.md)

## Results

With `n` people on each side and **exactly** `m` forbidden pairs, a positive gap is possible if and only if

```
n >= 7    and    n + 1 <= m <= n² - 6n + 14.
```

Within this range set `k = floor((m - n - 1)/2)` and `d = 2k - (n - 1)`. For `n >= 10`, the following sharp values are explicit:

| `d` | at most 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| Gap divided by `2^k` | 1 | 3/4 | 5/8 | 1/2 | 7/16 |

For smaller sizes the entire positive range is explicit:

| `n` | Exact budgets | Sharp gaps, in order |
|---|---|---|
| 7 | 8–9; 10–21 | 1; 2 |
| 8 | 9–14; 15; 16–29; 30 | `2^k`; 5; 6; 5 |
| 9 | 10–17; 18–19; 20–21; 22–39; 40–41 | `2^k`; 12; 16; 20; 12 |

For **at most** `m` forbidden pairs, take the running maximum, not the last entry. For example, with `n=9, m=40`, the exact answer is 12 and the at-most answer is 20. At `n=100, m=200` both answers are `2^49`.

For every `n,m`, Theorem 3 gives a finite sharp optimization over partial orders: check a polynomial-size feasibility witness and count order ideals by a deletion recurrence. It does **not** turn the entire dense region into an elementary formula or a polynomial-time optimization. The main checker verifies certificates and evaluates individual candidates. The separate [exact search](EXACT.md) uses Z3 to optimize over feasible orders. It can be expensive: a timeout is reported as an interval, **not** as a sharp value. Where the explicit formulas do not evaluate the optimum, a positive construction is labelled only as a lower bound.

The paper also classifies the maximizing event orders for `d <= 2` and
derives supplementary dense-budget upper estimates from
[Xu's Theorems 1.1 and 1.2](https://arxiv.org/abs/2612.30765).
These estimates are not needed for the sharp formulas.

## Reproduce

Python 3.13, standard library only. From this directory:

```sh
python3.13 -B budget.py 9 40 --check
python3.13 -B budget.py 11 24 --check --show
python3.13 -B budget.py 100 200 --check
python3.13 -B check.py
```

`--show` prints the first profile (proposer and receiver lists), forbidden pairs and distinguished pairs. All indices start at zero. The second profile interchanges the two adjacent partners on the row of `f` and `g`. `--check` runs the control tests and counts the changing family for the constructed example at the **exact** budget. `check.py` tests every positive small-size budget, a range of larger instances, direct permutation counts, pinned completions, full stable-set comparisons, ideal counts, and rejection of invalid data. Compare with [results.txt](results.txt). These finite checks supplement, rather than replace, the proofs.

With the whole repository checked out there is also an independent
[full-market enumeration](enumerate_full.py), using the first paper's
deferred acceptance and blocker routines. It checks both profiles, both
sides of every single opening, and the complete stable sets for all
336 constructed examples of sizes 7 through 13 at positive exact budgets.
This enumerates stable outcomes for those examples, not all possible profiles.

```sh
PYTHONPATH=../.. python3.13 -B enumerate_full.py
```

To rebuild the PDF with Tectonic:

```sh
cd build
tectonic --untrusted main.tex
cp main.pdf ../paper.pdf
```

## Python interface

```python
import budget as b

C = b.construct(11, 24)
M, N, Q = b.controls(C)
P = b.changing_events(C, Q)
assert P is not None and P.count() == 40
rows = b.verify_certificate(C, P)
assert b.gap(C) == b.closed(11, 24) == 40
assert b.closed(9, 40, at_most=True) == 20
```

- `closed(n,m,at_most=False)` returns a proved explicit value or `None` for a region not evaluated explicitly. Zero is a proved value, not a placeholder.
- `construct(n,m)` works throughout the positive exact range. Its gap is optimal when `closed(n,m)` returns a number. `Market(P,R,D,e,f,g)` also accepts other normalized candidates. Put the changed person on the proposing side and the designated opening first in the adjacent pair. Matchings and edge sets are sets of `(row,column)` pairs.
- `controls(C)` checks the full stable-set equality by pinning rather than listing matchings, and uses both deferred-acceptance extremes for every restricted graph. Invalid controls raise `ValueError`.
- `stable_events(P,R,H,fixed=None)` computes the actual event poset for perfect stable matchings on `H`, optionally with a designated pair fixed. `changing_events(C,Q)` applies it to the relevant blocker graph. `None` means no matching; an empty poset has one ideal.
- `Events(bottom,marks,before)` stores permutations as edge sets and each strict predecessor set as an integer bit mask. `verify_certificate(C,events)` checks the polynomial lower certificate and returns separating proposer indices. An accepted certificate can understate the gap. For the actual poset, `events.count()` is exact; `ideal_count(before)` implements the same recurrence directly. Counting may take exponential time.

## Related manuscripts

The [first opening](../One-more-pair-December-21-2026/README.md) changes
the comparison outcome. The [second opening](../The-second-opening-December-22-2026/README.md)
gives the original 100-by-100 example and a collapse theorem for batches.
Here the controls concern single openings, not every simultaneous batch.
The Lean project for the first opening does not cover this paper.

## Citation

```bibtex
@misc{jung2026hiddencomparison,
  author = {Jung, Anthony W.},
  title  = {One Hidden Comparison under a Forbidden-Pair Budget},
  year   = {2026},
  month  = dec,
  note   = {Research preprint, December 22},
  url    = {https://github.com/anthony0727/stable-matching/tree/main/preprints/One-hidden-comparison-December-22-2026}
}
```

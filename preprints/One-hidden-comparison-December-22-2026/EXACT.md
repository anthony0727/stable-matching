# Exact search by poset certificates

`exact.py` maximizes the absolute change in the number of **full-market stable**
matchings unanimously strictly preferred to the outcome `Q` of opening one
hidden pair. The budget is **exactly** `m`. Zero means no positive witness; it
does not assert that the controls themselves are infeasible. No closed-form
values, construction routines, or tables of stable matchings are used.

## Running it

From the directory containing these files, with Python 3.13 and the indicated
Z3 package. Add `--offline` after `uv run` to use only cached packages:

```sh
uv run --with z3-solver==5.5.0 python3.13 -B exact.py 6 14 --seconds 5
uv run --with z3-solver==5.5.0 python3.13 -B test_exact.py
uv run --with z3-solver==5.5.0 python3.13 -B - <<'PY'
from exact import maximize, verify
from test_exact import SEVEN, FORK
for a, limit in [(SEVEN, None), (FORK, None), (SEVEN, 1)]:
    n, m = len(a.P), len(a.D)
    r = maximize(n, m, fixed=a, max_checks=limit)
    c = r.witness
    print('fixed', n, m, r.status, (r.lower, r.upper), 'pred', c.pred,
          'rows', verify(c, n=n, m=m), 'reason', r.reason)
PY
```

See `exact-output.txt` for a run. `fixed` means the value for **that market**,
not an upper bound for other profiles at the same budget. The one-check run
illustrates a partial result. `checks` counts solver calls, `cuts` counts DA
constraints learned; these and the selected witnesses can vary.

* `exact.py N M` outputs JSON. `--show` includes the best positive certificate
  found, in normalized labels. `--fixed` reads one market JSON object from
  standard input. Fields: `P,R` are arrays of strict lists, best first; `D` is
  an array of edges; `e,f,g` are edges. Names start at zero. Supply profile A,
  with `f,g` consecutive in that order on a P list. A fixed input must admit
  a perfect DA outcome on `H-e` for normalization. Uniqueness is still tested.
* `maximize(n, m, fixed=a)` also accepts a `budget.Market` directly if available.
  Without `fixed`, the search is unrestricted. `Search(n,m).feasible(pred)`
  tests one poset for `n >= 3`: certificate on success, `None` on UNSAT,
  `Unknown` exception on an undecided check. `verify(c, n=n, m=m)` checks a
  normalized positive certificate by concrete comparisons and DA, returning
  separating rows. It does not certify an upper bound.
* CLI default: 10 seconds; use `--seconds S`, `--unlimited`, or `--max-checks K`.
  The API limits `seconds` and `max_checks` default to `None`. Time limits are
  soft: they bound solver calls and are polled between steps, not during every
  Python operation. A completed answer has `status=exact` and exits 0. A limit
  or solver `unknown` gives `status=unknown`, a reason, and a valid interval
  `[lower,upper]` (CLI exit 2). Never use the lower endpoint alone as an exact
  answer. For an at-most budget, take prefix maxima of the two endpoints
  separately over the exact budgets, including zero.

## Why this objective is exact

Let `D` be the hidden pairs and `H` their complement. The only altered
comparison is the adjacent swap. A positive change requires the swapping
agent's `Q` partner to be one of the two names, hence their edge is the
opened `f`. Transpose if necessary and orient the profiles so B ranks `g`
above `f`. Label the unique perfect outcome `M` on `H-e` diagonally, with
`f=(0,1), g=(0,2)`. Neither is in `M`; number the remaining diagonal pairs
in the order of row 0's list. This fixes labels, not preferences.

With identical full stable sets, the absolute change counts exactly the fiber
`C` of full stable matchings through `g` strictly beating `Q` for everyone in
B. Every edge of such a matching blocks `Q` and thus belongs to `D - {f}`.
In particular each edge also blocks `N`, the outcome on `H`.

Use the poset certificate theorem with proposer deterioration as the order.
`C` is closed under stable join and meet (coordinatewise worse and better
partners for proposers, respectively). In `pred[i]`, bit `j` means `j < i`
in the poset, **including** transitive predecessors. A certificate gives
`T0 = marks[0]` and `S_i = marks[i+1]` in `C`. For each event `i` some row
gets a strictly worse partner in `S_i` than in `T0` and in **every** `S_j`
with `i` not below or equal to `j`. Rows can repeat.

* For an ideal, join `T0` and its marked events. An event belonging to one
  ideal but not another separates the two joins in its witness row. Thus a
  certificate guarantees **at least** the number of ideals, not equality.
* Conversely, a nonempty `C` is a finite distributive lattice. Take its bottom
  and its nonbottom join-irreducibles. Join-primality gives the required
  separation, and the ideals of their order count `C` exactly. A maximal chain
  starts with `n` distinct edges and each step adds at least two new ones:
  permutations change at least two rows and partners deteriorate monotonically.
  Hence the number of events is at most `k = floor((m-n-1)/2)`.

The maximum ideal count is therefore sharp. `ideal_count` splits on a maximal
item: omit it, or include its downset and count on the remainder. It memoizes
induced subproblems. `maximize` first probes chains: restricting to an initial
segment and then adding forward relations only relaxes separation. A failed
chain probe rules out all orders at that size or larger. Depth-first search
then prunes infeasible prefixes and prefixes whose ideal count, even doubled
for every remaining event, cannot improve the incumbent.

`extensions` adds a maximal event with an ideal as predecessor mask. Requiring
nondecreasing masks still covers every isomorphism type: repeatedly number an
available event with smallest mask. Newly available events have the new high
bit, and previously available masks do not change. This need not remove all
isomorphic copies. Incrementing a mask clears its low bits; restoring the
forced predecessors gives the next admissible mask by transitivity.

## Feasibility and refinement

Z3 uses bounded integer ranks, distinct within each list. Matching variables
are partner ranks on both sides; mutual selection of each pair forces a
permutation. Full blockers of `N` **define** `D`, of size `m` containing `f,g`.
`M` avoids `D` and has exactly one full blocker `e`. It must be used by `N`
(otherwise `N` would also be stable on `H-e`), so `e` is outside `D`. `Q` uses
`f` and is stable on `H+f`. All marks must be full stable in B through `g`
and beat `Q`. Assumptions activate separating rows and comparisons for a given
order. Unused marks can copy `T0` and unneeded flags can be false.

A redundant propagation rule explains the `win` variables and the early
`m > n(n-2)` rejection. For `X=N,Q`, at most one endpoint of each `M` edge
prefers `M` to `X` (no such edge blocks `X`). Each marked edge strictly beats
`X` at both ends yet cannot block `M`, since it lies in `D`. Thus at least one
endpoint per marked edge prefers `M` even to that mark. Counting forces exactly
`n` such people, exactly one on every `M` edge, the same people against both
`N` and `Q`. Both outcomes avoid `M`; in particular `M,N` use `2n` edges outside
`D`. Call the other people winners. `e` joins two winners, no `D` edge does,
and each marked edge has one winner. `win[i]` records whether row `i` wins.

Both profiles project identically on every observed graph: at most one of
`f,g` occurs. Thus two-sided deferred acceptance (DA) once per graph suffices.
Equality of the two extremes at a perfect matching is equivalent to the
required unique perfect stable outcome. Stability of a **concrete** matching
in a learned cut always includes membership of its edges in the **symbolic**
graph, with unmatched agents ranked last. In particular neither `D` nor `e`
is frozen at its current value.

| Counterexample | Permanent necessary constraint |
| --- | --- |
| Unexpected stable `X` on `H-e`, `H`, or `H+f` | If still stable there, `X` must equal the corresponding `M`, `N`, or `Q`. |
| Imperfect stable `X` on another `H+h` | If `h` is hidden, `X` cannot be stable there. |
| Distinct perfect stable `X,Y` there | If `h` is hidden, they cannot both be stable there. |
| `X` stable in only one full market | Full stability of `X` in A and B must be equivalent. |

For the last row, an A loss must use `f`; a B loss must use `g`. Pin that
couple in its source profile, isolate its endpoints, and require every outsider
preferred by a fixed member to get a partner strictly above that member. Prune
edges failing these cutoffs. Perfect residual stable matchings are exactly
completions: the cutoffs prevent blocks with the couple, and a deleted edge
cannot block at a constrained endpoint. By invariance of matched agents, an
imperfect residual DA rules out a perfect completion. Otherwise P-proposing
DA gives the other swapped receiver her worst possible partner. A loss exists
exactly if she prefers row 0 to this partner. Once full sets agree, unanimity
against `N` agrees too: `N` uses neither swapped edge.

Each failed model violates its new cut, checked before insertion. The rank
and matching domains are finite. This is an exact algorithm given completed
solver decisions, **not** a practical runtime guarantee for dense inputs.
Each candidate certificate has polynomial size in `n,t`; the number of cuts,
orders and ideal-count subproblems can be enormous. Upper conclusions rely
on solver UNSAT decisions, not independently checked proof logs.

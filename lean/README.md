# Lean 4 proofs · Stable matching after one edge insertion

[Joint theorem](../FRONTIER.md) · [Blocking pairs](../PROOF.md) · [Unanimous improvements](../ALTERNATIVES.md) · [Theorem statements and axiom report](audit.txt)

**9,510 is the exact ceiling** at 100 people per side if everyone
stays matched and there is even one stable matching everyone prefers.
[`hundred_incompatible`](OneEdge.lean) rules out any such alternative
above that ceiling. [`hundred_frontier`](OneEdge.lean) includes
attainment, plus the ceilings at two and 48 disjoint alternatives.

**From zero to $2^{50}$ unanimous alternatives by admitting one pair.**
[`hundred_unanimous`](OneEdge.lean) constructs one market with 100
participants per side. The two restricted matchings are unique.
The alternatives are distinct assignments, stable with all pairs
allowed, that all 200 people strictly prefer to the new assignment.

The [same file](OneEdge.lean) gives the sharp individual blocker counts:
0 through 9,702 under identical allowed lists at 200 allowed pairs with
no match lost, and a maximum of 9,703 if one match is lost. The numerical
cases follow from the general theorems. No solver output, census or
Python computation is assumed.

## Reproduce

With [elan](https://github.com/leanprover/elan) on your path, from the repository root:

```sh
cd lean
./check.sh --fetch
```

The [toolchain](lean-toolchain) pins Lean 4.37.0-rc1; the
[manifest](lake-manifest.json) pins Mathlib and its dependencies.
The first run downloads dependencies and retrieves the cache for the
Mathlib imports in [OneEdge](OneEdge/). On subsequent runs use
`./check.sh` without `--fetch`. The script runs:

```sh
lake build OneEdge
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker --fresh --verbose OneEdge
```

- The build treats warnings as errors. [Audit.lean](Audit.lean) prints
  the main statements and checks the transitive axiom dependencies of
  43 declarations. Any dependency other than `propext`, `Classical.choice`
  or `Quot.sound` fails the audit. [Expected audit output](audit.txt).
- The last command replays the library and its imports in a fresh Lean
  kernel environment. It uses Lean's own kernel, not a different verifier.

## What is being proved?

[Model.lean](OneEdge/Model.lean) fixes both sides to `Fin n`. Each person
has a strict ordering given by injective natural-number ranks. Smaller
is better, gaps are immaterial, and being unmatched is worst.
An `Outcome` requires a proposal run from the empty state and a proof
that it halted. [Repair](OneEdge/Counting.lean) requires two such
outcomes for **one profile** on graphs $G$ and $G\cup\{e\}$, a perfect
old assignment and the singleton full-market blocker set $\{e\}$.

### Joint theorem

In the [combined paper](../preprints/One-more-pair-December-21-2026/paper.pdf),
Theorem 1 fixes a positive number $d$ of required pairwise edge-disjoint
unanimous alternatives. Both restricted outcomes must be perfect. No
assumption of uniqueness or use of the inserted pair is made for the
upper bound.

| Lean declarations | What is checked |
|:--|:--|
| [`jointFeasible`, `jointMax`](OneEdge/FrontierBase.lean), [upper bound](OneEdge/DisjointUpper.lean) | The two winner counts sum to $n$ and each is at least $d+2$. Their rectangle excludes pairs from blocking. |
| [`layers_exist`](OneEdge/FrontierShifts.lean), [`choose_graph`](OneEdge/FrontierBudget.lean), [`force_layers`](OneEdge/FrontierForce.lean) | Designate the shifts, reserve enough blockers, fill the allowed budget, and force the outcomes and alternatives. |
| [`joint_iff`, `joint_spectrum`, `joint_sharp`, `joint_peak`](OneEdge/Frontier.lean) | All feasible quadruples, the exact interval for each budget, its maximum, and the maximum over budgets. |
| [`joint_shared`](OneEdge/Frontier.lean) | Choose the graphs, allowed rank labels, outcomes and $d$ alternatives **before** choosing the desired blocker count. Each restricted outcome is uniquely stable. |
| [`no_alternative_above`](OneEdge/Frontier.lean) | Exceed the one-alternative ceiling and no unanimous alternative exists. |

The theorem numbers in the next two sections refer to the respective
[component notes](../CONTENTS.md#component-notes).

### Blocking pairs

The [sets of scores](OneEdge/Sharp.lean) quantify over these experiments.
The number of allowed pairs after insertion is $h$, and $L$ is the
deficit in the size of the second matching. The budget is feasible
exactly when $L\le 1$ and $n+2\le h+L\le n^2$, for $n\ge 2$.
Writing $t=\min(n,h+L-n)$, the bound is

$$
\min\{n^2-h,\ nt+2+L-3t\}.
$$

This order of operations avoids subtracting 3 from 2 in the naturals.
The two terms are nonnegative on the feasible range.

| Result | Lean declaration | What the proof must establish |
|:--|:--|:--|
| DA | [`SampledDA.S03_proof`](OneEdge/DA.lean) | The proposing side gets its best stable partners on any graph. |
| Lemma 2 | [`unused_keeps`](OneEdge/Unused.lean) | If the new edge is unused, its proposer keeps the old partner. |
| Upper bound | [`Repair.upper`](OneEdge/Counting.lean), [`count_bound`](OneEdge/Limits.lean) | Count the union of the two matchings and the rectangle of nonlosers, accounting for overlap. |
| Construction | [`choose_budget`](OneEdge/Budget.lean), [`force_cycle`](OneEdge/Forcing.lean) | Choose an eligible graph and strict rankings that force the [two assignments](OneEdge/Cycle.lean), with exactly the stated blockers. |
| Theorem 1 | [`feasible_iff`, `sharp`, `sharp_overall`](OneEdge/Sharp.lean) | The exact feasible triples, both fixed-budget maxima and the maximum over budgets. `IsGreatest` includes attainment. |
| Corollary 3 | [`select_blockers`, `shared_trace`, `spectrum`](OneEdge/Comparison.lean) | Every count from $L$ to the bound occurs. Even the available proposal steps can be fixed across all these scores. |

The quantifier order in `shared_trace` matters. First choose both graphs,
the added edge, both assignments and the allowed ranks. **Then** choose
the target score. Only ranks of still-forbidden options may vary between
instances. The theorem preserves possible next steps for any common
proposal history; it does not impose an arbitrary scheduling order.

### Unanimous improvements

The [definition](OneEdge/Alts.lean) counts assignments stable in the
**full** market whose every edge blocks the restricted outcome.
[`alternative_iff`](OneEdge/Unanimity.lean) proves that this is exactly
strict improvement for each proposer **and** each receiver when the
benchmark is perfect. [`Repair.none_before`](OneEdge/Unanimity.lean)
shows why the initial count is zero: a perfect alternative needs $n$
distinct blockers, and the initial outcome has only one.

| Result | Lean declarations | Argument |
|:--|:--|:--|
| Theorem 1, upper bound | [`perfect_missing_bound`, `degree_bound`](OneEdge/Degree.lean) | Each binary choice fixes at least two proposers. Even dropping full stability leaves at most $2^{\lfloor n/2\rfloor}$ possibilities. |
| Both constructions | [`force_hidden`](OneEdge/Split.lean), [`hidden_repair`](OneEdge/Companion.lean) | Force the two unique restricted outcomes. One fixed profile supports every compatible selection of forbidden pairs. |
| Theorem 1, equality | [`Squares.distinct`, `Squares.many`](OneEdge/Squares.lean), [`degree_sharp`](OneEdge/Companion.lean) | For every multiple of four $n\ge12$, a subset of the $n/2$ squares specifies which to cross. Reading each even proposer's partner recovers the subset. |
| All choices work | [`saturation`](OneEdge/Unanimity.lean) | At equality every perfect matching on the forbidden graph is one of the alternatives. |
| Theorem 2 | [`disjoint_bound`](OneEdge/DisjointUpper.lean), [`Shifts.disjoint`](OneEdge/Shifts.lean), [`disjoint_sharp`](OneEdge/Companion.lean) | With no degree limit, the largest family sharing no pair has size $\max(0,\lfloor n/2\rfloor-2)$. Backward shifts attain it. |

At $n=100$, [`hundred_unanimous`](OneEdge.lean) includes the budgets
9,799 and 9,800, use of the new pair, both uniqueness assertions, exactly
two missing partners per person, and all 200 missing pairs blocking.
The count is the cardinality of a finite set of assignments. The proof
does **not** run through 1,125,899,906,842,624 candidates.
[`hundred_disjoint`](OneEdge.lean) gives 48 in the separate problem
where no two alternatives can share a pair.

## Scope

The deterministic DA definitions, run invariants and proposer-optimality
proof are adapted from the author's earlier SampledDA development.
All source needed beyond the pinned dependencies is here. The Lean
proof of Lemma 2 follows proposals that meet the old receiver threshold
in the original run rather than explicitly building a truncated market.

This library does not certify the implementation in Python, the published
rankings used in the comparison table, or a claim of priority.

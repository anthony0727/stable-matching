# Manuscript map

Anthony W. Jung · December 22, 2026 edition

[First opening: overview (PDF)](overview.pdf) · [Source](overview.tex) · [Lean 4](lean/README.md) · [Examples and checks](examples/README.md) · [Release history](history.md)

## Stable matching after one edge insertion

Take a perfect deferred-acceptance matching on an allowed graph. Exactly
one pair blocks it in the full market. Admit only that pair and repeat
deferred acceptance with the same strict preferences and proposing side.
How many individual pairs can block the second outcome if those pairs
must also support complete stable matchings that everyone prefers?

### [One more pair: Blocking pairs versus unanimous improvements in stable matching](preprints/One-more-pair-December-21-2026/paper.pdf)

**Main paper.** If both outcomes are perfect and at least $d\ge1$
unanimous alternatives must share no couple, the exact feasible range is

$$
n\ge2d+4,\qquad 2n\le h\le n^2-nd,\qquad
nd\le b\le\min\{n^2-h,(n-1)^2-(d+2)(n-d-2)\}.
$$

Here $n$ is the size of each side, $h$ the number of allowed pairs
after insertion and $b$ the full-market blocker count afterward.
Theorem 1 fixes the allowed lists, outcomes and designated alternatives
before choosing a count. At $n=100$, the unconstrained peak of 9,702
falls to 9,510 for $d=1$, then 9,417 for $d=2$ and 7,301 for $d=48$.

[Source, build and citation](preprints/One-more-pair-December-21-2026/README.md) · [Proof sketch](FRONTIER.md) · [Lean](lean/OneEdge/Frontier.lean) · [Construction](frontier.py) · [Offline demo](demo.html)

## After the second opening

### [The second opening: One hidden preference and a sharp welfare gap](preprints/The-second-opening-December-22-2026/paper.pdf)

Let $m$ count forbidden pairs on $n$ people per side, $m>n$.
At a unique restricted stable outcome, more than
$2^{\lfloor(m-n-1)/2\rfloor}$ unanimous alternatives force zero at every
stable outcome after any nonempty expansion. At (100,200), equality
allows a gap of $2^{49}$ even with the full stable set, the pre-expansion
alternatives and all single-opening inputs and outcomes held fixed.

[Source, build and citation](preprints/The-second-opening-December-22-2026/README.md) · [Checker](preprints/The-second-opening-December-22-2026/check.py) · [Output](preprints/The-second-opening-December-22-2026/results.txt). Mathematical proofs and finite checks; not covered by the first paper's Lean proofs.

### [One hidden comparison under a forbidden-pair budget](preprints/One-hidden-comparison-December-22-2026/paper.pdf)

How large can the gap in the two-profile experiment be at **exactly**
$m$ forbidden pairs? It is positive precisely for $n\ge7$ and
$n+1\le m\le n^2-6n+14$. Theorem 1 gives all values through size
nine and, for $n\ge10$, through $2n+4$ forbidden pairs for even $n$
and $2n+5$ for odd $n$. For example, at $n=100$ the sharp values at
$m=200,201,203$ are $2^{49},3\cdot2^{48},2^{50}$ respectively.
Theorem 3 gives an exact finite optimization for every budget.
Checking a candidate's feasibility does not require listing the full
stable set. Finding the optimum can still take exponential time.

[Source, build and citation](preprints/One-hidden-comparison-December-22-2026/README.md) · [Which observations matter?](preprints/One-hidden-comparison-December-22-2026/OBSERVATIONS.md) · [Counting and construction](preprints/One-hidden-comparison-December-22-2026/budget.py) · [Optional Z3 search](preprints/One-hidden-comparison-December-22-2026/EXACT.md) · [Partial arithmetic checks in AnTT](preprints/One-hidden-comparison-December-22-2026/antt/README.md)

## Component notes

The first paper, *One more pair*, incorporates the following two notes. Their original
files and theorem numbering remain available for reference.

### [Blocking pairs after one edge insertion](preprints/Blocking-pairs-after-one-edge-insertion-December-21-2026/paper.pdf)

Write $n$ for the number of participants per side, $h$ for the number of
allowed pairs after insertion and $L$ for the number of matches lost.
Only $L=0$ and $L=1$ are possible. For $n\ge 2$ and
$n+2-L\le h\le n^2-L$, the maximum number of full-market blocking pairs
after insertion is

$$
\min\bigl\{n^2-h,\ (n-3)\min(n,h-n+L)+2+L\bigr\}.
$$

| Outcome | Maximum over $h$ | $n=10$ | $n=100$ |
|:--|:--|--:|--:|
| Everyone stays matched | $(n-1)(n-2)$ | 72 | 9,702 |
| One match is lost | $(n-1)(n-2)+1$ | 73 | 9,703 |

The upper bound includes the case where the added pair does not end up
together. Each bound is attained even if both allowed graphs must have
a unique stable matching. The proof counts participants who prefer the
new outcome: a pair of people who are both at least as well off cannot
become a new blocker.

The [Lean proof](lean/OneEdge/Sharp.lean) covers all feasible parameters.
In fact the [set of attainable scores](lean/OneEdge/Comparison.lean)
is the entire integer interval from $L$ to this maximum. One choice of
allowed lists and both assignments works for every score in the interval.

[Source, build and citation](preprints/Blocking-pairs-after-one-edge-insertion-December-21-2026/README.md) · [Proof in Markdown](PROOF.md) · [Construction](one_edge.py) · [Comparison with prior work](RELATED.md) · [Unused edge](examples/unused.json)

### [Unanimous improvements after one edge insertion](preprints/Unanimous-improvements-after-one-edge-insertion-December-21-2026/paper.pdf)

Suppose both outcomes are perfect. How many matchings stable in the full
market does every participant strictly prefer to the new outcome?
Each of their edges must be a forbidden pair. With at most two forbidden
partners per person after insertion, there are at most
$2^{\lfloor n/2\rfloor}$ such matchings. For every multiple of four
$n\ge 12$, a single insertion attains the bound. The full-market stable
matchings already existed; none was a unanimous improvement before.

If no two alternatives may share a pair, the maximum over all allowed
graphs, without the two-partner restriction, is
$\max(0,\lfloor n/2\rfloor-2)$. The two maxima use different constructions.

The [Lean proofs](lean/README.md#unanimous-improvements) cover both bounds
and their attainment. At 100 people per side, the [formal examples](lean/OneEdge.lean)
give $2^{50}$ alternatives in the first problem and 48 in the second.

[Source, build and citation](preprints/Unanimous-improvements-after-one-edge-insertion-December-21-2026/README.md) · [Diagram and proof](ALTERNATIVES.md) · [Constructions](alternatives.py) · [Verification output](results.txt)

## Rebuilding the PDFs

Run `tectonic overview.tex` in the repository root for the one-page
overview. Each manuscript directory has its own build instructions and
BibTeX entry. None of the LaTeX sources requires Python.

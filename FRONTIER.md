# Why 9,510, not 9,702?

[Paper, Theorem 1](preprints/One-more-pair-December-21-2026/paper.pdf) · [Lean](lean/OneEdge/Frontier.lean) · [Generate an example](frontier.py)

A **blocking pair** would both rather be together. A **unanimous
alternative** is a matching stable when all pairs are allowed, which
every person strictly prefers to the new outcome. The distinction is
between *two people* who can agree on a switch and *everyone* being
able to switch at once.

With 100 people per side, one blocker can become 9,702 while everyone
stays matched. Require even one unanimous alternative and **192 of
those possible blockers disappear from the bound**. Here is why.

## Six per side

Run proposer-side deferred acceptance on the allowed pairs. The old
outcome $M$ has just one blocker $e$ among **all** pairs. Admit $e$
and rerun from scratch, obtaining $N$. Both assignments are perfect.
Strict preferences stay fixed and everyone ranks all partners above
being single.

Suppose there is a unanimous alternative. Call someone a *winner* if
they prefer $N$ to $M$. We will see that everyone changes partner and
there are at least three winners on each side. At $n=6$ there have to
be exactly three on each side.

| Pairs that cannot block $N$ | Count |
|:--|--:|
| Old or new couples, all allowed | 6 + 6 |
| Pairs of two winners | 3 × 3 |
| Subtract the overlap: the newly admitted couple | −1 |
| Total excluded | 20 |

That leaves **16** of 36 pairs. At 12 allowed pairs, every count from
6 to 16 is attainable. Without a unanimous alternative requirement the
maximum would be 20.

```sh
python3 frontier.py -n 6 --allowed 12 -d 1 --blockers 16
```

## Why the winners matter

1. **No couple stays together.** If $q$ couples stay together, each
   of the $n-q$ broken old couples must have a winner, or it blocks
   $N$ on an allowed edge. Including unchanged people gives at least
   $n+q$ nonlosers. Yet each couple in a unanimous alternative needs
   a loser. Otherwise it would have blocked $M$ too, and the only
   such pair $e$ is now allowed. An alternative uses only forbidden
   pairs since all its edges block $N$. So there are at least $n$
   losers. With $2n$ people, $q=0$, and each old couple and each
   alternative couple has one winner and one loser.
2. **The added couple is together.** If $e$ went unused, its proposer
   would keep the old partner by the [unused-edge lemma](PROOF.md).
   This contradicts $q=0$. The two people in $e$ are winners, and
   no other new couple can have two winners: that would give a
   second blocker of $M$.
3. **There are winners besides those two.** The added proposer's old
   partner is a loser and must get a different winning proposer in
   an alternative. This other proposer has two distinct losing
   partners in $M,N$. With $d$ pairwise edge-disjoint alternatives
   they need $d$ *more* distinct losing partners. Hence there are
   at least $d+2$ losing receivers and, by looking at $M$, as many
   winning proposers. Exchange sides for the other inequality.

Let $x,y$ count winners on the two sides. Then $x+y=n$, with each
at least $d+2$. No pair of winners blocks $N$, since it would also
have blocked $M$ and the only such pair $e$ is already together.
The smallest possible rectangle of winners has size
$(d+2)(n-d-2)$. At $n=100,d=1$ this is $3\times97$, excluding
$200+291-1=490$ pairs in all. **10,000 − 490 = 9,510.**

## Exact interval

Let $h$ count allowed pairs after insertion and $b$ count full-market
blockers of $N$. For **at least** $d\ge1$ unanimous alternatives that
share no couple, the exact conditions are

$$
n\ge 2d+4,\qquad 2n\le h\le n^2-nd,
$$

$$
nd\le b\le\min\{n^2-h,\ (n-1)^2-(d+2)(n-d-2)\}.
$$

Indeed $M,N$ use $2n$ allowed pairs. The alternatives use $nd$
distinct forbidden blockers. The other upper bound is the rectangle
count above. This argument would fail without an alternative; use
the [separate benchmark](PROOF.md), not $d=0$ in the formula.

## Getting every integer, with the same allowed lists

Number both sides from 0 and split each at $a=d+2$. Winners are the
first $a$ proposers and the last $n-a$ receivers. Use the diagonal
for $M$, shift forward one cyclically for $N$, and add $(a-1,a)$.
For each $k=1,\ldots,d$, let $S_k$ shift backward by $k$ **within**
each group. Neither group has fewer than $d+2$ indices, so these
shifts avoid both assignments and each other.

Outside $M,N$, mark pairs with at least one loser. Reserve as many
marked pairs as the upper endpoint, including every shift. Extend
$M\cup N$ to $h$ allowed pairs outside the reserve. Now select any
$b-nd$ extra reserved pairs $E$ outside the shifts. Rank incident
partners in this order, breaking ties by index:

| Person | Best → worst |
|:--|:--|
| Winner | $S_1,\ldots,S_d$ · $E$ · $N$ · $M$ · others |
| Loser | $M$ · $S_d,\ldots,S_1$ · $E$ · $N$ · others |

Before insertion, the diagonals at $a-1$ and $a$ are mutual first
choices among allowed partners. Removing them forces the remaining
diagonals outwards. After insertion the new pair is forced first;
working outwards forces the forward shift, ending with the wraparound.
Thus both restricted stable matchings are unique.

Only the new pair blocks $M$: each other candidate has a loser who
ranks $M$ first or an endpoint who ranks it below $M$. Precisely
the shifts and $E$ block $N$. Each shift is fully stable: winners
and losers order the shifts oppositely, and every old couple has a
winner who prefers the shift. Everyone prefers the shift to all
other options outside $M$ and the shifts.

Only $E$ varies across examples. The same graphs, allowed orders,
possible proposal steps, outcomes and $d$ designated alternatives
work for **every** score. [Formal statement](lean/OneEdge/Frontier.lean) · [Finite checks](examples/README.md#what-is-checked)

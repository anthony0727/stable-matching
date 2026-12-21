# A sharp bound for a single eligibility change

[Paper (PDF)](preprints/Blocking-pairs-after-one-edge-insertion-December-21-2026/paper.pdf) · [Four couples](examples/README.md#trace-four-couples-by-hand) · [Constructions](one_edge.py) · [Finite checks](check.py)

[Lean 4 development](lean/README.md) · [Exact theorem](lean/OneEdge/Sharp.lean) · [Axiom audit](lean/audit.txt)

## Statement

There are $n\ge 2$ people on each side, proposers and receivers. Preferences
are strict, complete and fixed, with being single last. A matching on a
graph is a set of mutually disjoint allowed edges. A pair blocks if both
endpoints would strictly prefer to match with each other. A matching is
stable on the graph if no **allowed** pair blocks it. Write $B(X)$ for the
number of blockers of $X$ in the **complete** bipartite graph.

Let $M$ be proposer-side deferred acceptance (DA) on $G$. Suppose $M$ is
perfect and has just one full-market blocker $e$. Necessarily $e$ is not
in $G$. Run proposer-side DA again on $H=G\cup\{e\}$ to get $N$. Define

$$
h=|H|,\qquad L=n-|N|,\qquad T=\min(n,h-n+L).
$$

**Theorem.** Only the following parameters are possible:

- $L=0$ and $n+2\le h\le n^2$;
- $L=1$ and $n+1\le h\le n^2-1$.

For each such triple $(n,h,L)$, the maximum over all qualifying graphs and
rankings is

$$
\max B(N)=\min\bigl(n^2-h,\ (n-3)T+2+L\bigr).
$$

Each maximum is attainable even if **both** restricted markets are required
to have unique stable matchings. Maximizing also over $h$ gives
$(n-1)(n-2)+L$, attained at $h=2n-L$.

## DA facts used below

Initially everyone is free. A free proposer with an untried allowed
partner proposes to the most preferred such partner. A receiver keeps
the best proposal so far and rejects the rest, including any displaced
incumbent. Stop when no free proposer can make a proposal.

The procedure terminates since no proposal repeats. Its outcome is stable:
any allowed partner a proposer prefers to the outcome already rejected
that proposer and only trades up.

It is also **proposer-optimal** among stable matchings on that graph.
Suppose there were a first rejection of a pair in some stable matching
$S$. At that moment the receiver prefers the proposer held instead.
That proposer prefers this receiver to their partner in $S$, since any
better partner in $S$ would already have rejected them. The same argument
holds if the proposer is single in $S$. This would block $S$, a
contradiction. Thus every proposer obtains their best stable partner,
independently of the proposal order.

## 1. Count the people who gain

A **winner** strictly prefers the outcome in $N$; a **loser** strictly
prefers the outcome in $M$. Write $q=|M\cap N|$ for unchanged pairs,
$t=n-q$ for broken old pairs, and $a,b$ for the numbers of winning
proposers and receivers.

Each broken old pair contains at least one winner, since otherwise it
would block $N$ on $H$. Each of the $t-L$ new pairs contains at most
one winner except possibly $e$, since otherwise it would block $M$.
Consequently

$$
t\ \le\ a+b\ \le\ t-L+\mathbf{1}_{e\in N}.
$$

In particular $L\le1$. The union of the matchings has size
$n+t-L\le h$, so $t\le T$. Since $e$ blocks $M$, the outcome changes.
Two perfect matchings cannot differ in just one pair, giving $h\ge n+2$
if $L=0$. If $L=1$, the unmatched proposer and receiver cannot have an
allowed edge between them, giving $h\le n^2-1$. In all cases $h\ge n+1$.

For $n=2$, adding the sole blocker as the third edge forces its two
endpoints together and leaves the other two single. Only that missing
pair blocks. With four edges there are no blockers. Both cases are
attainable by the construction in §4. Below take $n\ge3$.

## 2. Upper bound when the added pair is matched

Both endpoints of $e$ win, so $a,b\ge1$. Put $k=a+b-t$. By §1,
$0\le k\le1-L$. Exactly $k$ old pairs have two winning endpoints.

There are $(a+q)(b+q)$ pairs between people who did not lose. None can
block $N$: such a pair would also have blocked $M$, and the only such
blocker $e$ is now matched. No edge of $M\cup N$ can block $N$ either.
The overlap of these two excluded sets is precisely:

- the $q$ unchanged pairs;
- the $k$ broken old pairs with two winners;
- the added edge $e$, the only new pair with two winners.

Since $(a-1)(b-1)\ge0$, we have
$(a+q)(b+q)\ge(q+1)(n+k-1)$. Subtracting the two excluded sets gives

$$
\begin{aligned}
B(N)&\le n^2-(2n-q-L)-(a+q)(b+q)+q+k+1\\
    &\le (n-1)(n-2)+L-q(n+k-3)\\
    &\le (n-3)t+2+L\\
    &\le (n-3)T+2+L.
\end{aligned}
$$

## 3. Upper bound when the added pair is not matched

This case [actually occurs](examples/unused.json). Now $N$ is feasible
and stable on $G$. By proposer optimality of $M$, every changed proposer
loses. Hence every changed receiver wins, and §1 gives $L=0$.

**Lemma.** The proposer $p$ of $e$ keeps the old partner $r$.

*Proof.* Delete from $H$ every edge that its receiver ranks below their
partner in $M$. All receivers weakly improved in $N$, so $N$ remains a
perfect stable matching on this smaller graph. Run DA on it. Proposer
optimality relative to $N$ ensures a perfect outcome. It is stable on
$H$ too, since each receiver prefers the resulting partner to every
deleted option.

On the smaller graph, each proposer's best remaining partner is their
old one, except that $p$ ranks the new option first and $r$ second.
Any other option above an old partner would have been a second blocker
of $M$. Let everyone except $p$ propose once, then let $p$ propose.
The only vacant receiver is $r$. If someone claims $r$ the matching
is complete and the process stops. If $p$ is displaced before that
happens, $p$ immediately claims $r$. Thus some stable outcome on $H$
gives $p$ either $e$ or the old partner. Proposer optimality on $H$
prevents a loss, and proposer optimality on $G$ prevents a gain. ∎

Therefore $t\le n-1$. The unused edge $e$ consumes a slot beyond the
union of the matchings, so $t+1\le T$. Only changed proposers can
participate in blockers of $N$, since receivers weakly improved and
$e$ cannot block $N$. Each changed proposer has at most $n-2$ partners
outside the union. Thus

$$
B(N)\le t(n-2)\le (n-3)(t+1)+2\le(n-3)T+2.
$$

In both cases $B(N)\le n^2-h$ by stability on $H$. This completes the
upper bound.

## 4. A witness for every budget

Use indices $0,\ldots,n-1$. Set $t=T$ and $M$ to the identity matching.
For the first $t$ proposers, let $N$ send $i$ to $i+1$ modulo $t$.
When $L=1$, omit the last edge $(t-1,0)$, leaving its two endpoints
single. Keep all other proposers on the diagonal. Set $e=(0,1)$.
The budget conditions ensure $2\le t\le n$ and $|M\cup N|\le h$.

**Choose the missing edges.** Designate proposer 0 and receivers
$1,\ldots,t-1$ as winners. The losers are proposers $1,\ldots,t-1$ and
receiver 0. Mark every edge outside $M\cup N$ that touches a loser.
There are

$$
(t-1)(n-2)+L+(n-t)=(n-3)t+2+L
$$

marked edges: count those incident to losing proposers first, then
those between unchanged proposers and receiver 0. To form $H$, leave
$n^2-h$ edges outside the union forbidden, marked edges first. When
$L=1$, leave $(t-1,0)$ forbidden first. Let $D$ be the set of marked
edges still forbidden. Set $G=H\setminus\{e\}$.

**Set the full rankings once.** Each entry refers to incident partners
in that set, best tier first. Within a tier use any fixed strict order.
Skip missing entries and repeated partners.

| Person | First | Second | Third | Last |
|---|---|---|---|---|
| Winner or unchanged | $D$ | $N$ | $M$ | all others |
| Loser | $M$ | $D$ | $N$ | all others |

**Before insertion.** On $G$, $(0,0)$ is a mutual first choice. Removing
it forces $(1,1)$, then $(2,2)$, and so on. The unchanged pairs are
also forced. The only full blocker is $e$: every $D$ edge touches a
loser who prefers $M$, and apart from $e$ every changed $N$ edge does too.

**After insertion.** On $H$ the forced chain pairs $i$ with $i+1$
for $0\le i\le t-2$, followed by $(t-1,0)$ if $L=0$. If $L=1$ the two remaining
endpoints cannot match. Mutual first choices are compulsory in every
stable matching, including partial matchings. Both outcomes are therefore
unique. Every edge of $D$ blocks $N$ and every other forbidden edge
joins two nonlosers who prefer their assignments. Hence $B(N)=|D|$,
the stated minimum. ∎

## 5. Every intermediate count with the same allowed lists

**Corollary.** For each feasible triple, the possible final scores are
exactly the integers from $L$ to the maximum in the theorem. A single
choice of graphs, allowed rankings, old matching and new matching
suffices for this entire interval, with both outcomes uniquely stable.

Take a maximizing instance from §4. If $L=1$, the two singles necessarily
block and their pair must remain forbidden. Choose any subset $D$ of the
final blockers that includes this pair when present. Keep the rankings
of all pairs in $H$ and in $D$. Move all other options below all retained
ones on both sides, preserving strict order within the two groups.
This defines a new full profile **before either run**.

Neither proposal process sees a change. The old and new partners are
retained, as is $e$. The old matching is perfect, so none of the demoted
pairs blocks it. Every demoted pair also has at least one matched endpoint
in the new matching. That person prefers their assigned partner. The
retained pairs compare exactly as before, so the new blocker set is $D$.
The allowed lists determine stability on each graph; both outcomes remain
unique. Choosing $D$ by size gives every score claimed. ∎

[Lean proof](lean/OneEdge/Comparison.lean) · [Run the construction](one_edge.py) · [Choose the blockers](examples/README.md#choose-the-blockers)

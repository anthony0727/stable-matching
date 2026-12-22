# Which observations matter for the upper bound?

The main experiment fixes the entire full-market stable set and the
initial set of unanimous alternatives. These make the examples stronger,
but we can separate their roles in the proof. Write $U_i(X)$ for the
**set** of full stable matchings unanimously preferred to $X$ in
profile $i$. The post-opening outcome $Q$ is common to both.

## Initial alternatives are enough for the exact difference

Suppose $B_A(N)=B_B(N)=D$ and $U_A(N)=U_B(N)=V$, without requiring
the other full stable matchings to agree. Every edge used by a member
of $U_i(Q)$ must still be forbidden, so $U_i(Q)\subseteq V$.
Thus we can perform both unanimity tests on the same set $V$.

Let $x$ be the only person to reverse two adjacent names. Unless
$Q(x)$ is one of them, the difference is zero. Otherwise call the
assigned name $z$, the other $y$, and let B prefer $y$ to $z$. Then

$$
U_B(Q)\setminus U_A(Q)
=\{T\in V:T(x)=y,\ T(v)\succ_v Q(v)\text{ for all }v\ne x\},
\qquad U_A(Q)\subseteq U_B(Q).
$$

Only one comparison changed. The name $z$ must be the partner made
available by the opening, since both swapped names were forbidden.

## For the numerical bounds, even the initial sets can differ

Write $a\succ_A b$ and $b\succ_B a$ at $x$. The opening need not
involve $x$. In A define $F_A$ to be those members of $U_A(Q)$
matching $x$ to $a$; define $F_B$ using $b$ in B. Then

$$
U_A(Q)\setminus U_B(Q)\subseteq F_A,\qquad
U_B(Q)\setminus U_A(Q)\subseteq F_B.
$$

In fact, if $x$ gets neither name in a matching, all comparisons to its
assigned partners are unchanged. If $x$ gets $b$, promoting $b$ can
neither introduce a blocker nor destroy a strict improvement over the
common outcome. Exchange A and B for the other inclusion. Hence the
absolute count difference is at most $\max(|F_A|,|F_B|)$.

Each nonempty family separately is closed under the two stable-matching
lattice operations, fixes one pair, and uses only the $m-1$ remaining
forbidden edges. The event count and movable-proposer arguments of the
[paper](paper.pdf) therefore give the same powers of two and all four
first-deficit bounds without either equality of sets.
Where the paper attains these bounds, the stronger original examples
also attain them in this relaxed experiment. This argument does not
assert that the two experiments have identical optima for every budget.

## Requiring zero versus the entire original set

A difference in counts does not by definition mean one set is empty.
One can impose the stronger condition
$U_A(Q)=\varnothing$ and $U_B(Q)=U_B(N)$ directly on the paper's
all-budget poset test. In addition to the original controls, do the
following in B, for a positive certificate:

1. Run deferred acceptance from both sides on $D=B_B(N)$. Require both
   outputs perfect and both containing the pinned edge $g=xy$.
2. Require both outputs to improve strictly on $Q$ for everybody.

These tests are necessary and sufficient. A perfect stable matching
on $D$ is exactly a member of $U_B(N)$. A positive certificate already
gives one, so all stable outcomes there are perfect. Every person's
partner lies between their partners in the two extreme outcomes.
Thus the tests mean that all old alternatives contain $g$ and improve
on $Q$ in B. The signed identity then excludes them all in A and
$B_A(N)=D$ excludes any new ones. Conversely, under complete survival
versus zero every old alternative must contribute to the difference,
so must contain $g$ and pass both tests.

The same proof of the poset formula now applies to this smaller
class, using the extra tests in its witness condition. This does not
assume the two maxima always coincide. The explicit constructions in
the paper attain the displayed positive values with zero versus
complete survival. The general-purpose search code optimizes the
original difference, without these extra tests.

### Example: one common survivor and one changing survivor

Start from the paper's construction at $(7,10)$, in block notation. In
the four-block make $W_1$ prefer $L_3$ to $L_0$ in **both** profiles.
Move the hidden comparison to $L_0$: after the diagonal $W_0$, rank
the forbidden partners as $W_3,W_1,W_2$ in A and $W_3,W_2,W_1$ in B.
The opening is still $W_1 L_0$. All projected lists and all outcomes
of single openings are unchanged.

Now $W_1$ ranks $L_3$ first. If they are apart in a full stable
matching, $L_3$ must have $W_3$. Then $W_3$ wants $L_0$, forcing
$L_0$ to have $W_0$. Thus $W_1 L_0$ can never occur. If $W_1$ has
$L_3$ he rejects $L_0$; otherwise $L_0$ rejects him. The comparison
cannot affect full stability.

In the two old alternatives $L_0$ gets either $W_3$ or $W_2$.
Against the new assignment $W_1$, the former is preferred in both
profiles, the latter only in B. The rest of the participants prefer
both alternatives. Here is the check, transposing to put the changed
person on the proposing side:

```python
import budget as b

z = b.construct(7, 10)
z.P[1][:2] = [3, 0]
z.R[0][1:4] = [3, 1, 2]
c = b.Market(z.R, z.P, b.transpose(z.D), z.e[::-1], (0, 1), (0, 2))
M, N, Q = b.controls(c)
for P in (c.P, c.second()):
    print([b.unanimous(P, c.R, b.blockers(P, c.R, X)) for X in (N, Q)])
# [2, 1]
# [2, 2]
```

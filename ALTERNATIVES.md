# When do the blockers let everyone switch at once?

[Companion paper (PDF)](preprints/Unanimous-improvements-after-one-edge-insertion-December-21-2026/paper.pdf) · [Source and citation](preprints/Unanimous-improvements-after-one-edge-insertion-December-21-2026/README.md) · [Examples](examples/README.md)

[Lean 4 proofs](lean/README.md#unanimous-improvements) · [The 100 × 100 theorem](lean/OneEdge.lean) · [Axiom audit](lean/audit.txt)

**Only one pair would rather be together.** Allow that pair and rerun
deferred acceptance with the same rankings. They get each other.

| 100 people per side | Before | After |
|:--|--:|--:|
| Allowed pairs | 9,799 | 9,800 |
| Blocking pairs in the full market | 1 | 200 |
| **Stable matchings all 200 prefer** | **0** | **1,125,899,906,842,624** |

Both restricted markets have a unique stable matching and everyone
stays matched. In the new outcome **all 200 still-forbidden pairs block**.
They form 50 separate squares. Choose one of two ways to match each
square: all $2^{50}$ combinations are stable in the full market, and
every person strictly prefers each of them to the new outcome.

![Before: one blocking pair. After: 200 blocking pairs in 50 independent squares. Each square has two ways to match its four people, giving 2 to the power of 50 alternatives.](examples/cascade.svg)

*Each dot is a person. Lines show who would mutually prefer to switch,
not who is matched. The gold dots track the original pair.*

The alternatives use forbidden pairs, so they are **not feasible under the
98% rule**. They were already stable in the full market. What changes is
the comparison: none was a unanimous improvement on the old assignment
(only one pair blocked it). Now **all** are unanimous improvements on the
new assignment. This is a constructed worst case, not a claim about frequency.

## A version small enough to trace

Use 12 proposers P and 12 receivers R, numbered 0–11. Write (i,j) for Pᵢ
with Rⱼ. People prefer any partner to being single. A pair **blocks** if
both strictly prefer each other to their assignments. Stability on a set
of allowed pairs requires a feasible matching with no allowed blocker.

* **M**, before: pair i with i. **N**, after: pair i with i+1, wrapping
  11 around to 0. The one pair being added is **(5,6)**.
* After the addition, only these six squares are missing. Each row shows
  two separate squares. Each square forbids all four pairs between the
  two listed proposers and the two listed receivers.

| Proposers | Receivers | Proposers | Receivers |
|---|---|---|---|
| 0, 1 | 4, 5 | 6, 7 | 10, 11 |
| 2, 3 | 0, 1 | 8, 9 | 6, 7 |
| 4, 5 | 2, 3 | 10, 11 | 8, 9 |

* In each square call the same-position partner **straight** and the
  other one **crossed**. Use the following fixed rankings, best first.
  Append all unlisted partners in increasing numerical order.

| People | First | Second | Third | Fourth |
|---|---|---|---|---|
| P0–5 and R6–11 (gain in N) | straight | crossed | N | M |
| R0–5 and P6–11 (lose in N) | M | crossed | straight | N |

For example P0 ranks **R4, R5, R1, R0** first. R4 ranks **P4, P1, P0, P3**.
In M, P0 would like R4, but R4 already has their first choice. In N, P0
gets R1 and R4 gets P3. Now both would switch. The same thing happens
at all 24 missing edges.

## Why one insertion forces a global change

Mutual first choices among the remaining allowed partners must match:
otherwise they block. Remove them and repeat. This proves uniqueness even
if people may stay single; no particular solver or tie breaking is needed.

1. **Before.** With (5,6) unavailable, (5,5) and (6,6) are forced. Work
   backwards on the left half of the indices and forwards on the right:
   (4,4), (7,7), then (3,3), (8,8), and so on. This forces M. Each
   missing square edge has one endpoint who prefers M. Only (5,6) blocks M.
2. **After.** Now (5,6) is forced. Next come (4,5) and (6,7), then (3,4)
   and (7,8), continuing outwards until only (11,0) remains. This forces
   N. Every missing partner ranks above N for both endpoints.
3. **Open everything.** Choose straight or crossed independently in each
   square. In a straight square the side that gained in N gets its full
   first choice. In a crossed square the other side gets its preferred
   missing partner. So no unused square edge blocks. No M edge blocks
   either: one endpoint ranks *both* missing options above M. Everyone
   ranks both options above N and all filler edges. Thus all **2⁶ = 64**
   choices are fully stable and unanimously preferred to N.

## General construction and sharp count

For any multiple of four **n ≥ 12**, split the indices into two consecutive
halves. M is the identity, N the forward cyclic shift. Open
**(n/2 − 1, n/2)**. The gaining side is P in the first half and R in
the second. Within each half group consecutive indices into twos. For
each proposer group forbid precisely the two receivers of the **previous**
group in that half, wrapping around. With at least three groups per half
this never touches M or N. Use the same rankings. The forcing chains and
the square argument above apply unchanged.

**Why the count cannot be larger with two missing options per person.**
Every edge of any unanimously preferred assignment must block N, so it must
be missing. With at most two missing options per person, the missing-edge
graph consists of paths, isolated vertices and even cycles. A path admits
at most one perfect matching, and an even cycle two. Each cycle consumes
at least two proposers. Thus at most $2^{\lfloor n/2\rfloor}$ assignments could work **even
without** requiring full stability. The construction attains that bound
using n/2 disjoint four-cycles. The exponential count comes from independent
binary choices; the nontrivial part is that a single repair activates them all.

## If alternatives must share no pairs

The example above counts different assignments that may share
couples. With M,N perfect, the maximum number of **pairwise edge-disjoint**
full-market stable assignments that everyone strictly prefers to N is
**max(0, ⌊n/2⌋−2)**, allowing any budget.

Use the notation from [§1 of the proof](PROOF.md): q unchanged couples,
a winning proposers and b winning receivers. A winner prefers the new
restricted outcome N to the old one M. A loser prefers M.

Suppose even one such assignment exists. Each of its edges blocks N and
must touch a loser. There must be at least n losers. But the number of
nonlosers is a+b+2q ≥ n+q. Hence q = 0, a+b = n, each M pair has one
winner, and so does each pair in any unanimous alternative. Since q = 0,
the unused-edge lemma in the [proof](PROOF.md) implies e is used. Label M as the identity. Split the indices according to which
side wins in M's pair. Both groups are nonempty because e has two winners.

Any unanimous alternative stays within the two groups: crossing from one
to the other pairs two winners or two losers. A singleton group is impossible
since an alternative cannot reuse an M edge. In N the only edge from a
winning proposer to a winning receiver is e. Since N is a permutation, it
has exactly one crossing in each direction. Thus in a group of size s ≥ 2
some proposer has both M and N partners inside the group. Those two distinct
partners are unavailable for any unanimous alternative. That leaves s−2
choices. Take the smaller group.

For equality when n ≥ 6, take consecutive groups of sizes ⌊n/2⌋ and
⌈n/2⌉. As in the main example, shift N forward by one globally, with e
at the boundary between the groups. Forbid the d = ⌊n/2⌋−2 backward
shifts 1,…,d **within** each group. They touch neither M nor N. Winners
rank these hidden shifts in ascending order, then N, then M. Losers rank M
first, then the shifts in descending order, then N. Append all other edges.
The same mutual-first-choice chains force M and N before and after.
Each fixed backward shift gives a unanimous full-market stable assignment:
the two sides rank shifts oppositely, each M edge has a winner who prefers
the shift, and both endpoints prefer the shift to N and the fillers.

## Verification

**Lean 4.** [`hundred_unanimous`](lean/OneEdge.lean) proves the
entire opening example. It counts assignments, verifies both unique
restricted outcomes and shows that each of the 200 people strictly
prefers every alternative. The [upper bound](lean/OneEdge/Degree.lean)
applies even without requiring the alternatives to be stable. The
[construction](lean/OneEdge/Squares.lean) recovers each straight/crossed
choice from the resulting assignment. Together these give equality.
The [general theorems](lean/OneEdge/Companion.lean) include both the
two-missing and edge-disjoint results. [Rebuild the proofs](lean/README.md).

**Python.** Run `python3 alternatives.py -n 100`. The [code](alternatives.py) infers
the disjoint squares from the computed blocking pairs. For every possible
edge it checks the partners its endpoints could have in the alternatives.
Within a square the only compatible choices are straight and crossed.
Across two squares all four combinations are possible. No compatible
combination lets the edge block, so all assignments are covered **without**
a loop over 2⁵⁰ possibilities.

To inspect any one of these matchings, pass its zero-based index. Bit
$r$ is 1 if the square of proposers $2r$ and $2r+1$ is crossed. No earlier
matching needs to be generated.

```sh
python3 alternatives.py -n 12 --choice 5
python3 alternatives.py -n 100 --choice 1125899906842623
```

Choice 5 crosses squares 0 and 2. At $n=12$ the receivers, in proposer
order, are `[5, 4, 0, 1, 3, 2, 10, 11, 6, 7, 8, 9]`. The second command
selects the last of the $2^{50}$ matchings. It crosses all 50 squares.
Both commands check the selected matching directly for strict improvement
and full-market stability.

[The checker](check.py) additionally enumerates the unanimous alternatives
at n = 12, 16 and 20 in the two-missing construction. It tests the
edge-disjoint construction through n = 20 and checks all 48 disjoint
alternatives at n = 100. The fixtures maximize different quantities;
the alternative count is not the blocker bound.

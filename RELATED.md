# Related work and scope

At 100 per side, requiring even one stable assignment that everyone
prefers lowers the sharp blocker ceiling from 9,702 to 9,510 when both
outcomes are perfect. The [joint theorem](FRONTIER.md) gives the exact
range at every allowed-pair budget and every required number of disjoint
alternatives. The same allowed lists and designated alternatives work
throughout each interval. This is the contribution to compare, **not**
the existence of cascades or exponentially many stable assignments.

These references are a targeted comparison, not a comprehensive
priority review.

## The distinction worth testing

Start from a perfect proposer-optimal stable matching on an allowed graph.
Exactly one pair blocks it when measured against **all** pairs. Admit just
that pair, keep preferences fixed, run proposer-side deferred acceptance
again, and count blockers over **all** pairs. For n people per side, h
allowed pairs after insertion and L lost matches, the [sharp bound](PROOF.md)
for every feasible budget is

    min(n² − h, (n − 3) min(n, h − n + L) + 2 + L),   L ∈ {0,1}.

At n = 10, restricting to two perfect outcomes, an elementary count of
missing pairs at h = 20 gives 80. The theorem gives **72**, and rules
out 73 at *any* budget. Its force is the upper bound plus attainability,
not merely an example of a cascade.

## Closest precedents

* [Gale & Shapley, College Admissions and the Stability of Marriage (1962)](https://doi.org/10.1080/00029890.1962.11989827)
  is the source of deferred acceptance. The proof here includes the
  stability and proposer-optimality arguments for an allowed graph.

* [Gonczarowski, Nisan, Ostrovsky & Rosenbaum, Proposition 2.1(b),
  Games and Economic Behavior (2019)](https://yannai.gonch.name/scientific/papers/2014-asm-cc-geb.pdf#page=6)
  already give a perfect assignment with a single blocker and no pair
  in common with the unique stable assignment. Their metric is distance
  to stability, not the subsequent number of blockers under a restriction.
* [Gersbach & Haller, Proposition 6 and §4 (2015)](https://www.econstor.eu/bitstream/10419/123215/1/cesifo_wp5575.pdf#page=20)
  study relaxation of feasibility and adding one edge. Their winner–loser
  argument gives the lower inequality on winners in our proof. Example 6
  shows an all-partner change is possible; the enlarged market there
  admits two stable assignments.
* [Roth & Sotomayor, Theorem 32](https://web.stanford.edu/~alroth/papers/92_HGT_Two-SidedMatching.pdf#page=33)
  gives another route to the unused-edge lemma. In the enlarged market
  the proposer could report the new option as unacceptable and reproduce
  the old outcome. Truthful DA cannot make that proposer worse off. If the
  new pair is unused, the new assignment is stable on the old graph, so
  old proposer optimality also rules out a gain.
* [Manjunath & Morrill, Proposition 3 (2023)](https://onlinelibrary.wiley.com/doi/full/10.3982/TE4866)
  show that changing interview caps can increase the number of blockers
  under common preferences. Varying a cap changes the interview market;
  it does not hold every other permitted edge fixed.
* [Karlin, Oveis Gharan & Weber, §1.1 (2018)](https://homes.cs.washington.edu/~rtweber2/StableMatchingSTOC.pdf#page=2)
  explicitly describe the independent size-two construction for 2^(n/2)
  stable matchings. What the [example here](ALTERNATIVES.md) adds is making all
  those assignments unanimous improvements after a single forced repair
  with only two missing options per participant. The alternatives use forbidden pairs.

* [Cseh & Manlove, Stable marriage and roommates problems with restricted edges](https://arxiv.org/abs/1412.0271)
  study constraints on which pairs occur in a solution, including how
  to minimize blocking pairs. Here the restricted graph defines the DA
  outcome; the count is taken on the full graph after a specified edit.
* [Ganesh et al., Disjoint stable matchings in linear time](https://arxiv.org/abs/2011.13248)
  find a largest edge-disjoint family in one market. Here the family
  must also improve unanimously on a specified outcome, and we optimize
  the blocker count over markets satisfying a one-insertion condition.
* [Xu, Counting stable matchings, Theorem 1.2](https://arxiv.org/abs/2612.30765)
  bounds counts using the number of pairs that occur in some stable
  matching. Those pairs need not be forbidden. In the opening example,
  use straight squares in the first half and diagonal couples in the
  second. Every proposer then gets a first choice, so even some allowed
  pairs occur in a full-market stable assignment. The two-option bound
  here counts perfect matchings of the forbidden graph even before
  asking whether they are stable.

## Two markets with identical allowed lists

Use the rankings from Proposition 2.1(b), with indices starting at zero.
The starting assignment M sends i to i−1 modulo n. The final assignment
N is the identity. Restrict the graph to M ∪ N and initially remove (0,0).
These masks are our comparison, not part of the paper.

| Complete rankings | Before | After | Full blockers (n=10) | Full blockers (n=100) |
|---|---|---|---:|---:|
| Published rankings | M | N | 1 → 0 | 1 → 0 |
| Change only the placement of options outside M ∪ N | M | N | 1 → 72 | 1 → 9,702 |

For the second row, leave proposer 0 and the last receiver unchanged.
Every other proposer ranks their M partner first, their N partner last.
Every other receiver ranks all omitted options above their N partner,
then their M partner. The ordering of allowed partners is identical in
both rows. No rankings change *during* either repair. Before, the only
blocker is (0,0); after, each proposer other than 0 has n−2 blockers.

For n = 100 the two graphs have 199 and 200 allowed edges. In the
second row, 99 proposers each have 98 blocking partners. The count
of forbidden pairs alone would allow 9,800. The [upper bound](PROOF.md)
rules out even 9,703 while everyone stays matched.

Run [`python3 compare.py`](compare.py) to see the results at n = 3, 10, 100.
The [test suite](check.py) covers n = 2…20, 50, 100 and verifies
both outcomes, uniqueness by mutual first choices, and identical allowed
rankings. This shows why the lower-bound example alone is a small
extension. Establishing that no other preferences or masks can do worse
requires ruling out all cases, including an unused new edge.

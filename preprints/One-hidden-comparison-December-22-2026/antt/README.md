# Three arithmetic steps, checked in AnTT

These are **partial formal checks**, not a formalization of the matching
theorems. [Source](src/Lib.antt) · [Replay and negative controls](check.py)

* **events**: given a list of transition costs at least two, an initial
  cost of $n$, one reserved edge and a total budget $m$, prove
  $n+2t+1\le m$. The argument that real transitions introduce distinct
  new edges is in the paper.
* **spares** and **ceiling**: combine single and duplicate charges and
  enough replacements, then derive $m+6n\le n^2+14$ from the edge
  accounting inequalities. Block sizes are $3+x,3+y$. The construction
  of charges and the graph argument for distinct replacements are not
  formalized.
* **separate**: compute the largest selected rank in a proposer
  coordinate, including the baseline. If a rank selected on the left
  strictly exceeds the baseline and every rank selected on the right,
  the returned ranks must differ. The correspondence between matching
  joins and coordinatewise maxima is a hypothesis at the application
  step, not a conclusion about stable matchings from the checker.

Use standalone [AnTT at commit 3237c14](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt).
With the executable on the search path, run here:

```sh
antt check --no-cache -j 1 src
python3 -B check.py antt
```

The second command checks a fresh copy and also requires rejection of
three intentionally false claims, each stronger by one. The checker
accepts all 11 original declarations with no holes and no added axioms.
The native natural-number extension is trusted. The negative controls
are safeguards against checking the wrong file, not a soundness proof.

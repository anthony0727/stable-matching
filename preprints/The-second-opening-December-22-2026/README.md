# [The second opening: One hidden preference and a sharp welfare gap](paper.pdf)

Anthony W. Jung · December 22, 2026 · AI-assisted research preprint

[Try all 200 openings ↗](https://anthony0727.github.io/stable-matching/#opening) · [PDF](paper.pdf) · [Research index](../../README.md)

Take the 100-by-100 example in [One more pair](../One-more-pair-December-21-2026/README.md).
After the first opening, all 200 people strictly prefer each of
$2^{50}$ full-market stable matchings to their new assignment.
**Admit any nonempty subset of the 200 remaining pairs. The count falls
to zero for every stable outcome.** It is the assignment used for comparison
that changes, not which matchings are stable in the full market.

[LaTeX](build/main.tex) · [Checker](check.py) · [Expected output](results.txt)

## At half, one comparison decides everything

These are two **modified** examples, not the original peak. They agree
on the entire set of full-market stable matchings, the initial set of
unanimous alternatives and every allowed list and unique outcome in all
200 single-opening experiments.

| Allowed pairs | Unanimous alternatives in A | In B |
|---|---:|---:|
| 9,799 | 0 | 0 |
| 9,800: open (49,50) | 562,949,953,421,312 | 562,949,953,421,312 |
| 9,801: open (2,0) as well | **0** | **562,949,953,421,312** |

In the last row P2 gets R0. In every old alternative he gets R1.
A ranks R0 first, B ranks R1 first. No other comparison differs.
R1 is still unavailable to P2. The **full** blocker counts in that row
are different (198 versus 199); they are not part of the observations.

After one opening only 199 forbidden pairs remain. Every unanimous
alternative uses only these pairs, which support at most $2^{49}$
perfect matchings. So this is the **maximum possible gap**. Above
$2^{49}$ at a unique intermediate outcome, every nonempty batch forces
collapse. The paper proves the general sufficient condition, gives the
second-highest attainable count at (100,200), and explains why uniqueness
matters.

## Reproduce

From this directory, with Python 3.10+ (no packages) and Tectonic:

```sh
set -eo pipefail
python3 -B check.py | diff -u results.txt -
cd build
tectonic main.tex
cp main.pdf ../paper.pdf
```

The first output table compares the original peak with a single reversal.
The equal-start comparison above is checked separately in `twins()`.
Counts are computed on components of the blocker graph. The checker
runs deferred acceptance from both sides and tests all individual
openings; the batch statement and the equality of the full stable sets
are proved in the paper, not inferred from those tests. The Lean
development for the first opening does not cover this note.

## Citation

```bibtex
@misc{jung2026secondopening,
  author = {Jung, Anthony W.},
  title  = {The Second Opening: One Hidden Preference and a Sharp Welfare Gap},
  year   = {2026},
  month  = dec,
  note   = {Research preprint, December 22},
  url    = {https://github.com/anthony0727/stable-matching/tree/main/preprints/The-second-opening-December-22-2026}
}
```

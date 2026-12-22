# [Unanimous improvements after one edge insertion](paper.pdf)

Anthony W. Jung · December 21, 2026 edition · [Stable matching after one edge insertion](../../CONTENTS.md#stable-matching-after-one-edge-insertion)

[Flip the 50 squares ↗](https://anthony0727.github.io/stable-matching/#squares) · [PDF](paper.pdf) · [Research index](../../README.md)

Component note. [**One more pair**](../One-more-pair-December-21-2026/README.md) incorporates this result and proves the joint trade-off.

**Admit the only blocking pair. They get each other. Would even those
two prefer to switch again?**

| 100 people per side | Before | After |
|:--|--:|--:|
| Allowed pairs | 9,799 | 9,800 |
| Blocking pairs in the full market | 1 | 200 |
| **Stable matchings all 200 prefer** | **0** | **1,125,899,906,842,624** |

Yes, in every one of the $2^{50}$ alternatives. All were stable in the
full market before the change as well. This is the most that can become
unanimous improvements with at most two forbidden partners per person.

The paper also gives the sharp bound when no two alternatives may
share a couple. The argument uses the unused-edge lemma from
[Blocking pairs after one edge insertion](../Blocking-pairs-after-one-edge-insertion-December-21-2026/paper.pdf).

[The 50 squares](../../ALTERNATIVES.md) · [A 12 × 12 example](../../ALTERNATIVES.md#a-version-small-enough-to-trace) · [Verification](../../ALTERNATIVES.md#verification)

## Formalization

Both theorems are proved in Lean 4. The [upper bound](../../lean/OneEdge/Degree.lean)
and [attainment](../../lean/OneEdge/Companion.lean) give the exact count.
[`hundred_unanimous`](../../lean/OneEdge.lean) specializes the construction
to 100 people per side, including strict preference by both sides and
uniqueness before and after. [`disjoint_sharp`](../../lean/OneEdge/Companion.lean)
proves the separate bound when pairs cannot be shared.
[Rebuild and audit the proofs](../../lean/README.md).

## Manuscript files

The [LaTeX source](build/main.tex) includes the bibliography. From this
directory, rebuild the [PDF](paper.pdf) with Tectonic:

```sh
cd build
tectonic main.tex
cp main.pdf ../paper.pdf
```

With TeX Live, use `latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex`
in place of `tectonic main.tex`.

## Citation

```bibtex
@misc{Jung2026UnanimousImprovements,
  author       = {Jung, Anthony W.},
  title        = {Unanimous improvements after one edge insertion},
  howpublished = {Preprint, December 21 edition},
  year         = {2026},
  url          = {https://github.com/anthony0727/stable-matching/blob/main/preprints/Unanimous-improvements-after-one-edge-insertion-December-21-2026/paper.pdf}
}
```

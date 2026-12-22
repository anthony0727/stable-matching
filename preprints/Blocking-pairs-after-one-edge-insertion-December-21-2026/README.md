# [Blocking pairs after one edge insertion](paper.pdf)

Anthony W. Jung · December 21, 2026 edition · [Stable matching after one edge insertion](../../CONTENTS.md#stable-matching-after-one-edge-insertion)

[Inspect the cascade ↗](https://anthony0727.github.io/stable-matching/#cascade) · [PDF](paper.pdf) · [Research index](../../README.md)

Component note. [**One more pair**](../One-more-pair-December-21-2026/README.md) incorporates this result and proves the joint trade-off.

A matching can be stable on a graph and have just one blocking pair
outside it. Add that pair. How many pairs can block the new matching
when deferred acceptance starts again from the same side? If both
outcomes are perfect, the maximum for $n$ people per side is
$(n-1)(n-2)$. Losing one match raises the maximum by one. The paper
determines the [exact maximum for each number of allowed pairs](../../CONTENTS.md#blocking-pairs-after-one-edge-insertion).

The [companion paper](../Unanimous-improvements-after-one-edge-insertion-December-21-2026/paper.pdf)
asks when the new blockers can form a matching that everyone prefers.

[Four couples by hand](../../examples/README.md#trace-four-couples-by-hand) · [Proof in Markdown](../../PROOF.md) · [Related work](../../RELATED.md)

## Formalization

[Theorem 1](../../lean/OneEdge/Sharp.lean), the [unused-edge lemma](../../lean/OneEdge/Unused.lean)
and [Corollary 3](../../lean/OneEdge/Comparison.lean) are proved in Lean 4.
The corollary realizes every intermediate score with the same allowed
rankings and proposal steps. [Rebuild and audit the proofs](../../lean/README.md).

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
@misc{Jung2026BlockingPairs,
  author       = {Jung, Anthony W.},
  title        = {Blocking pairs after one edge insertion},
  howpublished = {Preprint, December 21 edition},
  year         = {2026},
  url          = {https://github.com/anthony0727/stable-matching/blob/main/preprints/Blocking-pairs-after-one-edge-insertion-December-21-2026/paper.pdf}
}
```

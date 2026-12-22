# [One more pair: Blocking pairs versus unanimous improvements in stable matching](paper.pdf)

Anthony W. Jung · December 21, 2026 · AI-assisted research preprint

[Explore the blocker frontier ↗](https://anthony0727.github.io/stable-matching/#frontier) · [PDF](paper.pdf) · [Research index](../../README.md)

With 100 people on each side, admitting the only blocking pair can
leave **9,702** blocking pairs. But if there is even one full-market
stable assignment that everyone prefers to the new outcome, at most
**9,510** can block. Both numbers are sharp when everyone stays matched.

[Theorem 1](paper.pdf) gives the exact interval for each number of
allowed pairs and each required number of pairwise edge-disjoint
alternatives. The proof keeps both allowed lists and the designated
alternatives fixed across the interval. Sections 3–7 incorporate the
[component notes](../../CONTENTS.md); cite this paper for the combined
result. Section 8 covers scope, related work and AI assistance.

[Proof sketch](../../FRONTIER.md) · [Lean 4](../../lean/OneEdge/Frontier.lean) · [Examples](../../examples/README.md) · [Source](build/main.tex)

## Build

From this directory, using [Tectonic](https://tectonic-typesetting.github.io/):

```sh
cd build
tectonic main.tex
cp main.pdf ../paper.pdf
```

## Citation

```bibtex
@misc{jung2026onemorepair,
  author = {Jung, Anthony W.},
  title  = {One More Pair: Blocking Pairs versus Unanimous Improvements in Stable Matching},
  year   = {2026},
  month  = dec,
  note   = {Research preprint, December 21},
  url    = {https://github.com/anthony0727/stable-matching/tree/main/preprints/One-more-pair-December-21-2026}
}
```

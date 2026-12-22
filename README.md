# Stable matching

Anthony W. Jung · [Interactive studies](https://anthony0727.github.io/stable-matching/) · [Worked examples](GUIDE.md) · [Manuscript map](CONTENTS.md)

What changes when one more pair becomes eligible to match? The rankings stay fixed. Everyone’s partner can change.

<a name="one-more-pair"></a>

### 01　[One more pair: Blocking pairs versus unanimous improvements](preprints/One-more-pair-December-21-2026/README.md)

[PDF](preprints/One-more-pair-December-21-2026/paper.pdf) · [Visualization](https://anthony0727.github.io/stable-matching/#frontier) · [Lean proof](lean/OneEdge/Frontier.lean) · [Construction](frontier.py)

With 100 people per side and everyone still matched, admitting the only blocking pair can leave **9,702** blocking pairs. Require even one full-market stable matching that everyone prefers to the new outcome, and the maximum falls to **9,510**.

21 Dec 2026 · **Verification:** Lean 4 proves the exact interval of attainable counts and its construction.

<a name="what-if-we-admit-one-more-pair"></a>

### 02　[The second opening: One hidden preference and a sharp welfare gap](preprints/The-second-opening-December-22-2026/README.md)

[PDF](preprints/The-second-opening-December-22-2026/paper.pdf) · [Visualization](https://anthony0727.github.io/stable-matching/#opening) · [Checker](preprints/The-second-opening-December-22-2026/check.py) · [Results](preprints/The-second-opening-December-22-2026/results.txt)

Two markets give the same unique assignment in each of **200** single-opening experiments. For one opening, a single hidden comparison decides whether **all 2⁴⁹** unanimously preferred stable matchings survive or **none** do.

22 Dec 2026 · **Verification:** The paper proves the collapse theorem and sharp gap. Python checks all 200 openings in the examples.

<a name="how-much-can-one-hidden-comparison-change"></a>

### 03　[One hidden comparison under a forbidden-pair budget](preprints/One-hidden-comparison-December-22-2026/README.md)

[PDF](preprints/One-hidden-comparison-December-22-2026/paper.pdf) · [Visualization](https://anthony0727.github.io/stable-matching/#budgets) · [Formulas](preprints/One-hidden-comparison-December-22-2026/budget.py) · [Exact search](preprints/One-hidden-comparison-December-22-2026/EXACT.md) · [Arithmetic checks](preprints/One-hidden-comparison-December-22-2026/antt/README.md)

With nine people per side, the largest gap falls from **20 to 12** when the exact number of forbidden pairs rises from 39 to 40. With a cap of 40 the maximum is still **20**.

22 Dec 2026 · **Verification:** The paper proves the exact feasibility range, explicit values in specified regions and a finite optimization for all budgets. Python checks constructions. AnTT checks three arithmetic steps only.

## Component notes

Paper 01 incorporates both notes. Their original numbering, sources and PDFs are preserved.

<a name="how-many-pairs-could-want-to-switch"></a>

### A　[Blocking pairs after one edge insertion](preprints/Blocking-pairs-after-one-edge-insertion-December-21-2026/README.md)

[PDF](preprints/Blocking-pairs-after-one-edge-insertion-December-21-2026/paper.pdf) · [Visualization](https://anthony0727.github.io/stable-matching/#cascade) · [Lean proof](lean/OneEdge/Sharp.lean) · [Four couples by hand](examples/README.md#trace-four-couples-by-hand)

With 100 people per side, losing one match raises the sharp maximum from **9,702 to 9,703** blocking pairs.

21 Dec 2026 · **Verification:** Lean 4 proves the sharp bound for each feasible eligibility budget and both loss cases.

<a name="why-so-many-alternatives-with-so-few-blockers"></a>

### B　[Unanimous improvements after one edge insertion](preprints/Unanimous-improvements-after-one-edge-insertion-December-21-2026/README.md)

[PDF](preprints/Unanimous-improvements-after-one-edge-insertion-December-21-2026/paper.pdf) · [Visualization](https://anthony0727.github.io/stable-matching/#squares) · [Lean proofs](lean/README.md#unanimous-improvements) · [Construction](alternatives.py)

Admit the only blocking pair. They get each other. Yet all 200 people, including those two, now prefer each of **2⁵⁰** full-market stable matchings to the new outcome.

21 Dec 2026 · **Verification:** Lean 4 proves the upper bound with at most two forbidden partners per person and gives constructions attaining it.

<a name="scope-and-citation"></a>

## Reproduce the examples

With Python 3.13 and Node.js 22, run the [offline checks](tests/run.py) from the repository root:

```sh
python3.13 -B tests/run.py
```

This compares the three papers’ saved results, enumerates full stable sets for 336 constructed pairs of profiles, and checks the [interactive studies](examples/README.md#interactive-studies) against Python. [CI](https://github.com/anthony0727/stable-matching/actions/workflows/checks.yml) also tests the [Z3 optimizer](preprints/One-hidden-comparison-December-22-2026/EXACT.md) on small cases.

The [Lean proofs](lean/README.md) and [AnTT arithmetic checks](preprints/One-hidden-comparison-December-22-2026/antt/README.md) have separate build instructions.

## About

AI-assisted research preprints, not peer-reviewed publications. Each linked manuscript directory includes LaTeX source and a BibTeX entry. The [prior-work comparison](RELATED.md) distinguishes known examples from the first paper’s results.

<a name="reproduce"></a>

[Lean replay](lean/README.md) · [Python checks](examples/README.md) · [Browser cross-checks](examples/README.md#interactive-studies) · [Offline demo](demo.html) · [Release history](history.md)

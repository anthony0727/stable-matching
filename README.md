# Stable matching

Anthony W. Jung · Research preprints and supporting proofs

[Manuscript map](CONTENTS.md) · [First opening](preprints/One-more-pair-December-21-2026/README.md) · [Second opening](preprints/The-second-opening-December-22-2026/README.md) · [Hidden comparisons](preprints/One-hidden-comparison-December-22-2026/README.md) · [Release history](history.md)

We add eligible pairs without removing any or changing preferences.
What gets rewired is the matching: even one new option can change
everyone's partner.

## One more pair

**Only one pair would rather be together.** Let them match and rerun
deferred acceptance with the same rankings. **They get each other.**

| 100 people per side | Before | After |
|:--|--:|--:|
| Allowed pairs | 9,799 | 9,800 |
| Blocking pairs in the full market | 1 | 200 |
| **Stable matchings all 200 prefer** | **0** | **1,125,899,906,842,624** |

Even the two who just got each other **strictly prefer every one of
those $2^{50}$ matchings** to the new outcome.

[**Read the paper**](preprints/One-more-pair-December-21-2026/paper.pdf) · [One-page overview](overview.pdf) · [Download the interactive demo](https://github.com/anthony0727/stable-matching/raw/refs/heads/main/demo.html) · [Lean 4 proofs](lean/README.md)

The alternatives were stable in the full market all along. They use
only forbidden pairs. What changed was the outcome everyone compares
them with. Before and after, the restricted market has a unique stable
matching and everyone has a partner.

## What if we admit one more pair?

**Any further opening takes the count from $2^{50}$ to zero** in the
example above. At exactly half, two modified markets give the same
unique assignment in all 200 single-opening experiments. Yet after
one particular opening, a single hidden comparison makes the difference
between retaining all $2^{49}$ alternatives and losing every one.

[The second opening (PDF)](preprints/The-second-opening-December-22-2026/paper.pdf) · [Example, source and verification](preprints/The-second-opening-December-22-2026/README.md) · [Manuscript map](CONTENTS.md)

## How much can one hidden comparison change?

**One more forbidden pair can make the largest possible gap smaller.**
The two markets still have to agree on the entire full-market stable set
and on every individual opening. With nine people per side, the maximum
difference in the number of unanimously preferred stable alternatives is:

| Forbidden pairs before the chosen opening | Exactly this many | At most this many |
|:--|--:|--:|
| 39 | 20 | 20 |
| 40 | 12 | 20 |
| 41 | 12 | 20 |
| 42 | 0 | 20 |

At 40 the split of the market into groups of four and five is no
longer possible. The only remaining split, six and three, supports
at most twelve changing alternatives.

For $n$ people per side and exactly $m$ forbidden pairs, a positive
gap is possible **if and only if** $n\ge7$ and
$n+1\le m\le n^2-6n+14$. We give explicit sharp values for all
sizes through nine and for a range of budgets at every larger size.
For other budgets we give an exact finite optimization, not a closed form.

[One hidden comparison (PDF)](preprints/One-hidden-comparison-December-22-2026/paper.pdf) · [Formulas, examples and checks](preprints/One-hidden-comparison-December-22-2026/README.md) · [Exact search](preprints/One-hidden-comparison-December-22-2026/EXACT.md)

## How many pairs could want to switch?

In another 100 × 100 market one blocking pair can become **9,702**.
That is the maximum if everyone stays matched. But at 9,702 **there
cannot be a single stable matching everyone prefers**. The last count
at which even one is possible is **9,510**.

| What must exist after the insertion? | Maximum full-market blockers |
|:--|--:|
| No additional requirement | 9,702 |
| At least one stable matching everyone prefers | 9,510 |
| At least two such matchings sharing no couple | 9,417 |
| At least 48 such matchings, pairwise sharing no couple | 7,301 |

These are maxima across all budgets. Each can be attained with **200
allowed pairs** after insertion, not the 9,800 of the opening example.
Holding the budget fixed, [Theorem 1](FRONTIER.md) gives **every
attainable count**, not just the maximum. In the second row, for
example, one set of allowed lists and the same unanimous alternative
work for every count from 100 to 9,510 at that budget. Only the positions
of forbidden partners vary **between** markets.

## Why so many alternatives with so few blockers?

The 200 forbidden pairs in the opening example form [50 independent
squares](ALTERNATIVES.md). Each square offers two ways to match its
four people. Every combination works. This is the most possible with
at most two forbidden partners per person. But only **two** of the
$2^{50}$ can be chosen without reusing a couple: take all squares
straight, then all crossed.

Open [`demo.html`](demo.html) locally to flip the squares. It checks
the selected assignment against all 10,000 pairs in your browser.

## Reproduce

```sh
python3 alternatives.py -n 100 --choice 1125899906842623  # all crossed
python3 frontier.py -n 100 -d 1 --allowed 200             # 100 through 9,510
python3 compare.py                                        # same proposals: 0 vs 9,702
python3 check.py                                          # finite checks
cd lean && ./check.sh --fetch                             # build, audit and kernel replay
```

The Python programs above use only the Python 3.10+ standard library. The
[Lean proofs](lean/README.md) establish the bounds and constructions
for the first opening without assuming any Python output or enumerating
$2^{50}$ matchings. Later manuscripts have separate checks:

```sh
python3 -B preprints/The-second-opening-December-22-2026/check.py
python3.13 -B preprints/One-hidden-comparison-December-22-2026/budget.py 9 40 --check
python3.13 -B preprints/One-hidden-comparison-December-22-2026/check.py
```

The optional [optimization code](preprints/One-hidden-comparison-December-22-2026/EXACT.md) uses Z3.
Each preprint directory contains its own BibTeX entry.

## Scope and citation

[One more pair](preprints/One-more-pair-December-21-2026/README.md)
is the combined AI-assisted research preprint, not a peer-reviewed
publication. It incorporates two [component notes](CONTENTS.md) and
proves the joint theorem. The [prior-work comparison](RELATED.md)
separates the known cascade and independent-square examples from the
question answered here.

[Source and BibTeX](preprints/One-more-pair-December-21-2026/README.md#citation) · [CITATION.cff](CITATION.cff) · [Blocker bound](PROOF.md) · [Four couples by hand](examples/README.md#trace-four-couples-by-hand) · [Check output](results.txt) · [Release history](history.md)

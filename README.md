# The maximal determinant of order 14 over the third roots of unity

Let $M$ range over all $14\times14$ complex matrices whose entries satisfy $z^3=1$. The greatest possible value of $|\det M|^2$ is

$$223\cdot 2^{24}\cdot 3^{13}.$$

Guillermo Núñez Ponasso's dissertation credits Adam Zsolt Wagner's search for a matrix attaining this value. Akihiro Munemasa and Guillermo Núñez Ponasso later displayed a witness and gave an upper bound of $225\cdot 2^{24}\cdot 3^{13}$. The two published matrices agree after row and column permutations and multiplication of columns by cube roots of unity. The [entry-by-entry check](verification/witness_equivalence.py) gives the permutations and phases. The contribution here is the matching upper bound. Together with the known witness, it determines the exact maximum. [Dissertation](https://arxiv.org/abs/2404.09040) · [Munemasa and Núñez Ponasso, §4 and Table 1](https://arxiv.org/abs/2611.27591)

**[Read the revised paper](det14.pdf) · [Inspect the theorem in Lean](lean/ResearchMath/Problems/Det14/Main.lean#L90) · [Replay the verification](lean/README.md#reproduce)**

## The argument

Write $G=MM^*$, so $\det G=|\det M|^2$. Row normalization places the Gram matrix of a nonsingular $M$ in a larger class that is easier to study. The main step proves that *every* matrix in that class above the candidate value has one of eight block forms, up to a simultaneous permutation of its rows and columns. Knowing only the largest determinant in the larger class would leave other possible counterexamples. The proof excludes all eight forms as Gram matrices of third-root matrices. [Above-threshold reduction](lean/ResearchMath/Problems/Det14/AboveBlock.lean#L151) · [Eight block shapes](lean/ResearchMath/Problems/Det14/C2.lean#L14) · [Exclusion](lean/ResearchMath/Problems/Det14/Main.lean#L18)

| Formal declaration | What it establishes |
| --- | --- |
| [`det14_upper`](lean/ResearchMath/Problems/Det14/Main.lean#L73) | The inequality holds for every complex matrix indexed by `Fin 14` in both dimensions with entries cubing to one. |
| [`det14_attained`](lean/ResearchMath/Problems/Det14/Main.lean#L85) | The [displayed matrix](lean/ResearchMath/Problems/Det14/Witness.lean#L12) satisfies the entry condition and [attains the bound](lean/ResearchMath/Problems/Det14/Witness.lean#L99). |
| [`det14_max`](lean/ResearchMath/Problems/Det14/Main.lean#L90) | The stated number is the greatest member of the set of squared determinant moduli. |

## Sources and verification

A [verification record for this edition](verification.md) includes a separately stated version of the maximum and a replay with the external Nanoda kernel. The [browsable Lean project](lean/) and [downloadable archive](lean-source.zip) contain the same files. They pin Lean 4.36.0 and mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The [replay instructions](lean/README.md#reproduce) cover the build, kernel replay and compiled axiom audit. The recorded checks on source revision `e7c3c9eb74800897c93b0c6015cf47c437049fbd` passed. The audit found only `propext`, `Classical.choice` and `Quot.sound` for the main results. [Source manifest](lean/SOURCE.json) · [Release hashes](SHA256SUMS)

The [Python supplement](ancillary.zip) provides three exact-computation programs and expected outputs. It is the frozen supplement to the [28 November edition](https://github.com/cnaugzzz/det14-maximal-determinant/blob/ffcbee3718513473ae963d481f75f6cdc56b6c84/det14.pdf). Its section and computation numbers refer to that edition. The labels `CANDIDATE_PROOF` and `No proof kernel` in the original run manifest describe the Python checks, which preceded the Lean formalization. C1–C4 denote the finite checks, and W denotes evaluation of the attaining matrix. The revised manuscript can be built with Tectonic or a LaTeX/BibTeX toolchain. [LaTeX source](det14.tex) · [Bibliography](refs.bib)

## Revision and authorship

**29 November 2026.** The previous edition described Dong's order-15 claim as settled and identified 16 as the next open order. This edition withdraws both statements. The order-14 proof is independent of Dong's order-15 argument. The revision explains the proof alongside the existing formalization.

Colin Naugle designed and directed the research workflow. GPT and Claude agents developed the argument, wrote the formalization, performed internal reviews and assisted with both editions of the manuscript. Colin has not independently verified the mathematics. The formal statements can be checked with the published sources. External human peer review remains pending.

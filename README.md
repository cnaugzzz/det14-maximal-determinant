# The maximal determinant of order 14 over the third roots of unity

**Version: 2026-11-28, formalized edition. Computer-assisted proof with a complete Lean 4 formalization of the upper bound and attainment; external review is pending.**

This manuscript presents a proposed matching upper bound for the known order-14 determinant over the third roots of unity:

`max |det M|² = 223 · 2²⁴ · 3¹³`, equivalently `max |det M| = 2¹² · 3⁶ · √669`.

The known attaining matrix and determinant value are credited to prior work. The proposed new contribution is the matching upper bound. The manuscript explains the reduction and finite coverage arguments; the supplementary programs perform exact computations. Internal AI review and successful computations do not establish external acceptance or priority.

## Files

- `det14.pdf`: public manuscript by Colin Naugle.
- `det14.tex` and `refs.bib`: reproducible LaTeX source and bibliography.
- `ancillary.zip`: portable public supplement with exact verifiers and expected outputs.
- `lean-source.zip`: pinned Lean sources, build manifest and verification instructions.
- `SHA256SUMS`: hashes of all release artifacts, including the Lean source archive.

Build the PDF using Tectonic or a standard LaTeX/BibTeX toolchain. Unpack the supplement and follow its README to replay the programs. Pin this version when citing or checking it; later corrections will be recorded explicitly.

## AI contribution and formalization

Colin Naugle designed and directed a multi-agent research system using Hermes and GitHub. GPT and Claude agents contributed proof development, separate review passes, literature work, writing and computational verification. The manuscript gives the substantive roles and limits of human checking. For the Lean formalization, GPT-6.2 Astra produced most proofs, including exclusion, normalization and attainment; GPT Sol wrote finite evaluators. Claude Opus 5.5 wrote target statements, several supporting lemmas and the final assembly, and coordinated integration and verification. Claude Fable 5.2 contributed bridge lemmas. Fable and Astra conducted separate AI-model statement reviews.

The upper bound and attainment are formalized in Lean 4.36.0 with mathlib pinned to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The entry point is `ResearchMath/Problems/Det14/Main.lean`, namespace `ResearchMath.Det14`:

- `det14_upper`: every 14×14 complex matrix with entries satisfying `z^3 = 1` has `Complex.normSq M.det ≤ 223 * 2^24 * 3^13`.
- `det14_attained`: a matrix with those entries attains equality. Its witness is the displayed known matrix `M14`, whose squared determinant modulus is evaluated by `normSq_det_M14`.
- `det14_max`: that constant is the greatest value of **squared** determinant modulus. The unsquared maximum is `2^12 * 3^6 * sqrt(669)`.

The accepted source revision is `e7c3c9eb74800897c93b0c6015cf47c437049fbd`; the sanitized archive has SHA-256 `44575fcafe54caea2df83780e711a82b176bcd16bb5c4bbbc7fbc13172079178`. Build, compiled axiom audit, import coverage, per-module `leanchecker` and exact root replay passed on that revision, followed by Lean CI run `46185482583` (a private CI record). The public archive supplies the reproducible sources and check commands; readers do not need access to the private repository. The main declarations depend only on `propext`, `Classical.choice` and `Quot.sound`; no admitted proofs or `native_decide` are used. See `lean-source.zip` for the commands and pins. Separate AI-model reviews by Claude Fable 5.2 and GPT-6.2 Astra checked correspondence to the manuscript. Three C4 finite-evaluation lemmas locally increase the elaborator heartbeat limit; this affects elaboration time, while the resulting proofs are still checked by the kernel.

This verification establishes the formal statements under Lean's standard foundations. It does not establish priority or novelty and is not external human peer review.

## Status and attribution

The supplement preserves attribution to the original sources and includes reproducible verification instructions. The known attaining matrix and determinant value are not claimed as new.

Please report specific mathematical gaps, reproducibility problems, missing attribution or earlier solutions through the repository's issue tracker. A public version provides an inspectable dated record; it does not by itself establish mathematical correctness or priority over earlier work.

# Verification of the order-14 theorem

The Lean theorem gives the maximum of the **squared** determinant modulus over all complex 14 by 14 matrices whose entries cube to one. The bound is $223 \cdot 2^{24}\cdot 3^{13}=5{,}964{,}871{,}199{,}883{,}264$. The proof of attainment exhibits the previously published matrix `M14`.

## Pinned inputs

| Item | Identifier |
| --- | --- |
| Formal source revision | `e7c3c9eb74800897c93b0c6015cf47c437049fbd` |
| November 29 `lean-source.zip`, SHA-256 | `ff612a3ace15406a69ac827693da62f5d21d57606d1a9267972d68bdbf0516c0` |
| November 28 archive, SHA-256 | `44575fcafe54caea2df83780e711a82b176bcd16bb5c4bbbc7fbc13172079178` |
| Lean | `4.36.0` (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) |
| mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |

## The statement checked

The [independent target](verification/Det14IndependentTarget.lean) imports only mathlib. It spells out the three complex numbers using the complex exponential, takes the ordinary matrix determinant and squared norm, and gives the proposed maximum as a decimal integer. It uses `IsGreatest`, which requires both an upper bound and an attaining value. The target was compiled with the DET14 library excluded from the module search path.

The [proof connecting this target to the release](verification/Det14IndependentCheck.lean) proves that these three numbers are exactly the complex solutions of $z^3=1$, converts the squared norm to `Complex.normSq`, and derives the target using [`det14_upper` and `det14_attained`](lean/ResearchMath/Problems/Det14/Main.lean). Lean reported only `propext`, `Classical.choice` and `Quot.sound` as axioms of the resulting theorem. This check addresses the possibility that the formal statement uses a narrower domain or a different determinant convention than the manuscript.

To reproduce, install the pinned toolchain and follow the [build instructions](lean/README.md). From the repository root, run the following command. The optional `--nanoda` flag also checks the exported proof with a separate kernel.

```sh
python verification/verify_statement.py --nanoda
```

## Proof checks

The November 29, 2026 proof recheck finished at 17:54 UTC. The 53 proof source, script and dependency-pin files tracked in `SOURCE.json` matched the verification checkout and both archive editions byte for byte. All nine dependency checkouts matched their manifest revisions and had clean tracked files. The recheck used the existing build of these identical sources and their pinned dependencies.

- Re-elaborating `Main.lean` reported exactly the three axioms above for `det14_upper`, `det14_attained` and `det14_max`.
- A fresh compiled axiom audit covered all 1,248 declarations under `ResearchMath`. Every declaration depended only on axioms in the same three-element allowlist.
- The Lean header parser found all 44 project modules reachable from `ResearchMath.lean`. The bundled `leanchecker` accepted every one of those 44 modules in individual replays. The separate exact root replay returned `REPLAY_OK ResearchMath (exact root)`.
- Nanoda 0.4.17, an external checker written in Rust, checked the independently stated maximum and the declarations it uses. With only the three listed axioms permitted, it reported `Checked 30778 declarations with no errors` and exited successfully. The export contained 551,697,301 bytes. The export and check can be reproduced with the command above.

The original November 28 build also passed import coverage and per-module kernel replay. The public [reproduction instructions](lean/README.md) include the build, axiom audit and replay commands.

## Windows replay instructions

The November 28 README passed Windows carriage returns through to `leanchecker` when using Git Bash and native Python. A Windows test produced 44 CRLF-terminated module names. The first name with its carriage return failed module lookup (exit 1). The same name after Python `splitlines()` passed (exit 0). The [revised instructions](lean/README.md) use `splitlines()` and propagate any checker failure.

The November 29 package changes two entries: `README.md` and its checksum in `SHA256SUMS`. All 56 files in the browsable `lean/` directory match the revised ZIP. Its 55 internal checksums and all 53 original source-manifest entries passed. The proof checks above used the same formal sources.

## Finite computations and witness

On November 29 at 17:40 UTC, the three programs in `ancillary.zip` were run from a fresh extraction with CPython 3.14.9 and NumPy 2.5.5. All exited successfully. The supplied normalization script removes timing differences and normalizes line endings. Each resulting SHA-256 matched its frozen expected output.

| Program | Normalized output SHA-256 |
| --- | --- |
| `audit_det14.py` | `780ccfadbc5927655f2aa1a8f396916ae50cc6695ec5cbacb1bf92d246ed17e3` |
| `verify_independent.py` | `ce38ce6109d425864cab9a19275161cdc4635ec1ccd8f076103587278fff5645` |
| `verify_labeled.py` | `b28797543510471710262698b89d27f43d0bad41c44e2d9414509c72200fd10c` |

The computations reproduced the eight order-14 block shapes above the threshold, ten possible order-13 deletion shapes, 28 above-threshold extensions in the orbit enumeration, and the known witness value. The 196 exponents in the bundled text of Munemasa and Núñez Ponasso’s Section 4 agree entry by entry with [`Witness.lean`](lean/ResearchMath/Problems/Det14/Witness.lean). The formal result establishes the exact maximum. The programs independently reproduce intermediate counts, including counts that are not asserted as Lean theorems. Priority, classification of all maximizers and external peer review are separate questions.

The [witness comparison](verification/witness_equivalence.py) gives the row permutation, column permutation and column phases that take the order-14 matrix in [Appendix B.3 of the 2023 dissertation](https://digital.wpi.edu/downloads/jm214s708#page=242) to the matrix formalized here. Running `python -I verification/witness_equivalence.py` checks all 196 entries.

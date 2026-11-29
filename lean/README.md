# DET14 Lean source

Frozen source commit: `e7c3c9eb74800897c93b0c6015cf47c437049fbd`. The files listed in SOURCE.json are exported byte-for-byte from that revision. This archive contains source, toolchain and dependency pins, and validation scripts; dependencies are downloaded separately. It contains no Git history or private research records.

Main result: `ResearchMath.Det14.det14_max` in `ResearchMath/Problems/Det14/Main.lean` states that the greatest **squared modulus** of the determinant of a complex 14 by 14 matrix with every entry satisfying z^3 = 1 is 223 * 2^24 * 3^13. The separate declarations `det14_upper` and `det14_attained` prove the bound and attainment. This is not a classification of all attaining matrices.

## Reproduce

Install Lean's official elan toolchain manager, Git and Python 3. From the extracted directory:

```sh
lake exe cache get
lake build
python scripts/check_root_imports.py
python scripts/test_check_root_imports.py
python scripts/smoke_check.py
```

The toolchain is Lean 4.36.0. The mathlib revision is pinned in lakefile.toml and all transitive revisions are locked in lake-manifest.json. Do not run `lake update` or replace the manifest when reproducing this version.

For stock kernel replay, run the following in Bash or PowerShell. Python reads the module list with `splitlines()` so both Windows and Unix line endings work. A failed check stops the replay.

```sh
python -c "
import os, subprocess, sys
os.environ['LEAN_NUM_THREADS'] = '1'
result = subprocess.run([sys.executable, 'scripts/check_root_imports.py', '--list'],
                        check=True, stdout=subprocess.PIPE)
modules = result.stdout.decode('utf-8').splitlines()
if not modules:
    sys.exit('The module list is empty.')
for module in modules:
    subprocess.run(['lake', 'env', 'leanchecker', module], check=True)
    print('Checked', module, flush=True)
subprocess.run(['lake', 'env', 'lean', 'scripts/ReplayRoot.lean'], check=True)
"
```

ReplayRoot must print `REPLAY_OK ResearchMath (exact root)`. Modules are replayed individually because the bundled multi-module replay crashed on the tested platforms.

For the compiled axiom audit, build the official leanprover-community/axiom-audit tool, version v0.1.2, commit `46024e005996495c65ef609368e11ab39c4222e3`, in a separate directory using this archive's lean-toolchain. From this project run:

```sh
lake env /absolute/path/to/axiom-audit --allow propext,Classical.choice,Quot.sound --root ResearchMath
python scripts/audit_fixture_check.py --axiom-audit /absolute/path/to/axiom-audit
```

The fixture script intentionally constructs rejected examples using sorry, an extra axiom and native_decide in an isolated temporary directory. They are tests of the rejection gate, not part of the accepted library. The library's accepted axioms are propext, Classical.choice and Quot.sound. Formal verification checks the stated theorem; it does not establish priority, novelty or external peer review.

External dependencies retain their upstream licensing and attribution. This export does not grant a new license for the original research code.

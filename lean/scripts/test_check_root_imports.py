#!/usr/bin/env python3
"""Regression test for check_root_imports.py on disposable fixture projects.

An import that appears only inside a block or line comment must not count as reachability
(the earlier regex-based checker accepted `/- import ResearchMath.Hidden -/`). Fixtures live
in a temporary directory outside the library and are removed afterwards.
"""

from __future__ import annotations

from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
CHECKER = ROOT / "scripts" / "check_root_imports.py"

CASES = {
    # name: (files, expected exit code, text that must appear in the output)
    "block_comment_import_is_not_reachability": ({
        # The earlier regex checker accepted exactly this: an import on its own line inside
        # a block comment of an imported module.
        "ResearchMath.lean": "import ResearchMath.A\n",
        "ResearchMath/A.lean": "/-\nimport ResearchMath.Hidden\n-/\ntheorem a : True := trivial\n",
        "ResearchMath/Hidden.lean": "theorem h : True := trivial\n",
    }, 1, "ResearchMath.Hidden"),
    "root_block_comment_is_refused": ({
        "ResearchMath.lean": "/-\nimport ResearchMath.Hidden\n-/\nimport ResearchMath.A\n",
        "ResearchMath/A.lean": "theorem a : True := trivial\n",
        "ResearchMath/Hidden.lean": "theorem h : True := trivial\n",
    }, 1, "block comments are not allowed"),
    "line_comment_import_is_not_reachability": ({
        "ResearchMath.lean": "-- import ResearchMath.Hidden\nimport ResearchMath.A\n",
        "ResearchMath/A.lean": "theorem a : True := trivial\n",
        "ResearchMath/Hidden.lean": "theorem h : True := trivial\n",
    }, 1, "ResearchMath.Hidden"),
    "nested_block_comment_import_is_not_reachability": ({
        "ResearchMath.lean": "import ResearchMath.A\n",
        "ResearchMath/A.lean": "/- outer /- inner -/\nimport ResearchMath.Hidden\n-/\ntheorem a : True := trivial\n",
        "ResearchMath/Hidden.lean": "theorem h : True := trivial\n",
    }, 1, "ResearchMath.Hidden"),
    "root_with_declaration_is_refused": ({
        "ResearchMath.lean": "import ResearchMath.A\ntheorem r : True := trivial\n",
        "ResearchMath/A.lean": "theorem a : True := trivial\n",
    }, 1, "not an import line"),
    "module_name_prefix_is_refused": ({
        "ResearchMath.lean": "import ResearchMath.A\nimport ResearchMath.A.B\n",
        "ResearchMath/A.lean": "theorem a : True := trivial\n",
        "ResearchMath/A/B.lean": "theorem b : True := trivial\n",
    }, 1, "name prefix"),
    "dotted_file_name_is_refused": ({
        "ResearchMath.lean": "import ResearchMath.A\n",
        "ResearchMath/A.lean": "theorem a : True := trivial\n",
        "ResearchMath/A.B.lean": "theorem b : True := trivial\n",
    }, 1, "ambiguous module path"),
    "dotted_directory_is_refused": ({
        # ResearchMath/A.B/C.lean and ResearchMath/A/B/C.lean are both module ResearchMath.A.B.C;
        # only the second is compiled when the root imports that name.
        "ResearchMath.lean": "import ResearchMath.A.B.C\n",
        "ResearchMath/A/B/C.lean": "theorem c : True := trivial\n",
        "ResearchMath/A.B/C.lean": "theorem d : True := trivial\n",
    }, 1, "dot in a path component"),
    "transitive_real_import_passes": ({
        "ResearchMath.lean": "-- a comment\nimport ResearchMath.A\n",
        "ResearchMath/A.lean": "import ResearchMath.Hidden\n",
        "ResearchMath/Hidden.lean": "theorem h : True := trivial\n",
    }, 0, "PASS"),
}


def main() -> int:
    failures = 0
    for name, (files, expected, needle) in CASES.items():
        with tempfile.TemporaryDirectory(prefix="root-imports-") as tmp:
            for rel, text in files.items():
                path = Path(tmp) / rel
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text, encoding="utf-8", newline="\n")
            result = subprocess.run(
                [sys.executable, str(CHECKER), "--project", tmp], cwd=ROOT, shell=False,
                check=False, capture_output=True, text=True, encoding="utf-8", errors="replace",
                timeout=300,
            )
            output = result.stdout + result.stderr
            ok = result.returncode == expected and needle in output
            print(f"{'PASS' if ok else 'FAIL'}: {name} (exit {result.returncode}, expected {expected})")
            if not ok:
                print(output, file=sys.stderr)
                failures += 1
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())

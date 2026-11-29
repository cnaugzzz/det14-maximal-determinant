#!/usr/bin/env python3
"""Show that the compiled axiom audit rejects sorry, custom axioms and native_decide.

The fixtures are compiled in a fresh temporary directory OUTSIDE this project, to their own
.olean files, and audited there with the same pinned axiom-audit binary and allowlist as the
library. The live library, ResearchMath.lean and .lake/build are never written, so an
interrupted run cannot leave the accepted library modified; the temporary directory is
removed afterwards. A clean control fixture must pass the same audit, so the check cannot
succeed merely because the isolated pipeline always fails. It tests the gate, not any
accepted theorem.

Build the tool once (outside this package) with the project's toolchain:
    git clone --depth 1 --branch v0.1.2 https://github.com/leanprover-community/axiom-audit.git
    (verify HEAD 46024e005996495c65ef609368e11ab39c4222e3, copy lean-toolchain, lake build)
"""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
ALLOW = "propext,Classical.choice,Quot.sound"

BAD = "ResearchMathAuditFixtureBad"
GOOD = "ResearchMathAuditFixtureGood"

SOURCES = {
    BAD: f"""import Mathlib.Tactic.NormNum

namespace {BAD}

theorem uses_sorry : (2 : Nat) + 2 = 4 := by
  sorry

axiom custom_claim : (1 : Nat) = 1

theorem uses_custom_axiom : (1 : Nat) = 1 := custom_claim

theorem uses_native_decide : (2 : Nat) + 2 = 4 := by
  native_decide

end {BAD}
""",
    GOOD: f"""import Mathlib.Tactic.NormNum

namespace {GOOD}

theorem two_add_two : (2 : Nat) + 2 = 4 := by
  norm_num

end {GOOD}
""",
}


def is_native_axiom(name: str) -> bool:
    # Older Lean: Lean.ofReduceBool. Lean 4.36 adds an auxiliary axiom per use, named
    # <decl>._native.native_decide.ax_<n>_<m>.
    return name == "Lean.ofReduceBool" or "._native.native_decide." in name


EXPECTED = {
    f"{BAD}.uses_sorry": lambda ax: ax == "sorryAx",
    f"{BAD}.uses_custom_axiom": lambda ax: ax == f"{BAD}.custom_claim",
    f"{BAD}.uses_native_decide": is_native_axiom,
}


def run(cmd: list[str], timeout: float, env: dict | None = None) -> subprocess.CompletedProcess[str]:
    return subprocess.run(cmd, cwd=ROOT, shell=False, check=False, capture_output=True,
                          text=True, encoding="utf-8", errors="replace", timeout=timeout, env=env)


def audit(lake: str, tool: str, module: str, workdir: Path, timeout: float) -> tuple[int, dict]:
    env = dict(os.environ)
    env["LEAN_PATH"] = str(workdir)  # `lake env` adds the project and dependency paths
    result = run([lake, "env", tool, "--allow", ALLOW, "--root", module, "--modules", module,
                  "--json"], timeout, env)
    try:
        return result.returncode, json.loads(result.stdout)
    except json.JSONDecodeError:
        print(result.stdout + result.stderr, file=sys.stderr)
        raise


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--axiom-audit", required=True, help="path to the built axiom-audit binary")
    parser.add_argument("--timeout", type=float, default=600)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="audit-fixture-") as tmp:
        workdir = Path(tmp).resolve()
        for module, source in SOURCES.items():
            src = workdir / f"{module}.lean"
            src.write_text(source, encoding="utf-8", newline="\n")
            build = run([args.lake, "env", "lean", f"--root={workdir}",
                         "-o", str(workdir / f"{module}.olean"), str(src)], args.timeout)
            # A sorry is only a warning, so compilation itself is expected to succeed.
            if build.returncode != 0:
                print(f"FAIL: fixture {module} did not compile.", file=sys.stderr)
                print(build.stdout + build.stderr, file=sys.stderr)
                return 1
        print("Fixtures compiled outside the library (sorry is only a warning to Lean).")

        code, report = audit(args.lake, args.axiom_audit, GOOD, workdir, args.timeout)
        if code != 0 or not report.get("ok") or report.get("audited", 0) < 1:
            print(f"FAIL: clean control fixture was not accepted: {json.dumps(report)}", file=sys.stderr)
            return 1
        print(f"PASS: clean control accepted ({report['audited']} declaration(s), "
              f"axioms {report['axiomsUsed']}).")

        code, report = audit(args.lake, args.axiom_audit, BAD, workdir, args.timeout)
        found = {v["decl"]: v["axioms"] for v in report.get("violations", [])}
        missing = [d for d, ok in EXPECTED.items() if not any(ok(a) for a in found.get(d, []))]
        extra = [d for d in found if not d.startswith(BAD + ".")]
        print(f"audit exit {code}; violations: {json.dumps(found, sort_keys=True)}")
        if code == 1 and not report.get("ok", True) and not missing and not extra:
            print("PASS: axiom audit rejected every disposable fixture and nothing else.")
            return 0
        print(f"FAIL: missing={missing} unexpected={extra}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())

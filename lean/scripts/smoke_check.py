#!/usr/bin/env python3
"""Exercise real Lean acceptance/rejection; this is not a theorem axiom audit."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]


def compile_file(
    lake: str, source: Path, timeout: float, json_messages: bool = False
) -> subprocess.CompletedProcess[str]:
    relative = source.relative_to(ROOT).as_posix()
    return subprocess.run(
        [lake, "env", "lean", *(["--json"] if json_messages else []), relative],
        cwd=ROOT,
        shell=False,
        check=False,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=timeout,
    )


def output_of(result: subprocess.CompletedProcess[str]) -> str:
    return result.stdout + "\n" + result.stderr


def expected_rejection(
    result: subprocess.CompletedProcess[str], source: Path, expected_pattern: str
) -> bool:
    """A crash, missing dependency or unrelated error is not a successful check.

    Lean was run with `--json`: each output line is one message record. Success needs a
    single record that is an error, located in this fixture file, whose own text matches
    the expected pattern (location and text are not matched across different messages).
    """
    if result.returncode <= 0:
        return False
    for record in error_records(result):
        if (Path(record.get("fileName", "")).name == source.name
                and re.search(expected_pattern, record.get("data", "")) is not None):
            return True
    return False


def error_records(result: subprocess.CompletedProcess[str]) -> list[dict]:
    records = []
    for line in result.stdout.splitlines():
        try:
            record = json.loads(line)
        except json.JSONDecodeError:
            continue
        if isinstance(record, dict) and record.get("severity") == "error":
            records.append(record)
    return records


def run_checks(lake: str, timeout: float) -> int:
    positive = ROOT / "ResearchMath" / "Smoke.lean"
    result = compile_file(lake, positive, timeout)
    if result.returncode != 0:
        print("FAIL: the committed positive theorem did not compile.", file=sys.stderr)
        print(output_of(result), file=sys.stderr)
        return 1
    print("PASS: committed positive theorem compiled; Lean output follows.")
    print(output_of(result).strip())

    fixtures = (
        (
            "FalseClaim.lean",
            "import Mathlib.Tactic.NormNum\n"
            "example : (2 : Nat) + 2 = 5 := by\n  norm_num\n",
            r"unsolved goals",
        ),
        (
            "Incomplete.lean",
            "import Mathlib.Tactic.NormNum\n"
            "set_option warningAsError true\n"
            "example : (2 : Nat) + 2 = 4 := by\n  sorry\n",
            # Lean 4.36 quotes with backticks; older releases used single quotes.
            r"declaration uses [`']sorry[`']",
        ),
    )
    with tempfile.TemporaryDirectory(prefix=".smoke-check-", dir=ROOT) as directory:
        for name, contents, pattern in fixtures:
            source = Path(directory) / name
            source.write_text(contents, encoding="utf-8", newline="\n")
            result = compile_file(lake, source, timeout, json_messages=True)
            if not expected_rejection(result, source, pattern):
                print(
                    f"FAIL: {name} did not produce the expected Lean rejection "
                    f"(exit {result.returncode}).",
                    file=sys.stderr,
                )
                print(output_of(result), file=sys.stderr)
                return 1
            print(f"PASS: {name} rejected with the expected Lean diagnostic:")
            for record in error_records(result):
                pos = record.get("pos", {})
                text = " ".join(record.get("data", "").split())
                print(f"  {Path(record.get('fileName', '')).name}:{pos.get('line')}:"
                      f"{pos.get('column')}: error: {text[:160]}")
    print("Smoke checks passed. Compiled axiom audit and statement review remain separate.")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", default="lake", help="Lake executable (default: PATH lookup)")
    parser.add_argument("--timeout", type=float, default=180, help="Seconds per invocation")
    args = parser.parse_args()
    if args.timeout <= 0:
        parser.error("--timeout must be positive")
    try:
        return run_checks(args.lake, args.timeout)
    except FileNotFoundError as exc:
        print(f"NOT RUN: required executable or file unavailable: {exc}", file=sys.stderr)
        return 2
    except subprocess.TimeoutExpired as exc:
        print(f"FAIL: Lean invocation timed out after {exc.timeout} seconds.", file=sys.stderr)
        return 2
    except OSError as exc:
        print(f"FAIL: operating-system error: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())

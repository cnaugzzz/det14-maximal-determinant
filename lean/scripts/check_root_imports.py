#!/usr/bin/env python3
"""Require every module under ResearchMath/ to be imported, transitively, by ResearchMath.lean.

The compiled axiom audit only sees modules reachable from the root, so an accepted proof file
that the root does not import would escape the audit. Exploration files belong outside
ResearchMath/ (or must be imported and pass the audit).

Imports are read with Lean's own header parser (`lean --deps-json`, run through `lake env`
from the project root), so an `import` inside a `/- ... -/` or `-- ...` comment does not count.
Any header parse error fails the check. This complements, and does not replace, the compiled
audit. `--project DIR` checks another directory laid out the same way (used by the regression
test, scripts/test_check_root_imports.py); Lean is still run from this project's root.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
LIB = "ResearchMath"


def module_name(project: Path, path: Path) -> str:
    return ".".join(path.relative_to(project).with_suffix("").parts)


def parse_imports(lake: str, files: list[Path], timeout: float) -> dict[Path, list[str]]:
    result = subprocess.run(
        [lake, "env", "lean", "--deps-json", *[str(f) for f in files]],
        cwd=ROOT, shell=False, check=False, capture_output=True, text=True,
        encoding="utf-8", errors="replace", timeout=timeout,
    )
    if result.returncode != 0:
        raise RuntimeError(f"lean --deps-json exited {result.returncode}:\n{result.stdout}{result.stderr}")
    entries = json.loads(result.stdout)["imports"]
    if len(entries) != len(files):
        raise RuntimeError(f"lean --deps-json returned {len(entries)} entries for {len(files)} files")
    parsed: dict[Path, list[str]] = {}
    for path, entry in zip(files, entries):
        if entry.get("errors"):
            raise RuntimeError(f"header parse errors in {path}: {entry['errors']}")
        parsed[path] = [imp["module"] for imp in entry["result"]["imports"]]
    return parsed


def structural_problems(project: Path, root_file: Path, lib_files: list[Path]) -> list[str]:
    """Conditions that keep the module inventory one-to-one and leanchecker replay exact."""
    problems = []
    # Foo.Bar.lean, Foo/Bar.lean and Foo.Bar/... could map to the same dotted module name, so a
    # dot is refused in every path component (directories and the file stem), and any two
    # physical files with the same module name are refused before the graph is built.
    seen_names: dict[str, Path] = {}
    for path in lib_files:
        rel = path.relative_to(project).with_suffix("")
        if any("." in part for part in rel.parts):
            problems.append(f"ambiguous module path (dot in a path component): {path.relative_to(project)}")
        name = module_name(project, path)
        if name in seen_names:
            problems.append(f"two files map to module {name}: {seen_names[name].relative_to(project)}, "
                            f"{path.relative_to(project)}")
        seen_names.setdefault(name, path)
    # The bundled leanchecker selects modules by name prefix, so a module that is a prefix of
    # another (M and M.Sub) cannot be replayed alone; per-module replay must stay exact.
    names = sorted(module_name(project, p) for p in lib_files)
    for name in names:
        for other in names:
            if other != name and other.startswith(name + "."):
                problems.append(f"module {name} is a name prefix of {other}")
    # The root must declare nothing: only blank lines, `import` lines and `--` comments (block
    # comments are refused outright). CI also replays the root's olean exactly
    # (scripts/ReplayRoot.lean), so this is a hygiene check rather than the only safeguard.
    for number, line in enumerate(root_file.read_text(encoding="utf-8").splitlines(), 1):
        text = line.strip()
        if text and not text.startswith("import ") and not text.startswith("--"):
            problems.append(f"{root_file.name}:{number} is not an import line: {text!r}")
        if "/-" in text:
            problems.append(f"{root_file.name}:{number} block comments are not allowed in the root")
    return problems


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--list", action="store_true", help="print library module names (exit 0 only if covered)")
    parser.add_argument("--project", type=Path, default=ROOT)
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--timeout", type=float, default=300)
    args = parser.parse_args()
    project = args.project.resolve()
    root_file = project / f"{LIB}.lean"
    lib_files = sorted((project / LIB).rglob("*.lean"))
    try:
        parsed = parse_imports(args.lake, [root_file, *lib_files], args.timeout)
    except (RuntimeError, OSError, subprocess.TimeoutExpired, json.JSONDecodeError, KeyError) as exc:
        print(f"FAIL: could not read imports with Lean's parser: {exc}", file=sys.stderr)
        return 2
    problems = structural_problems(project, root_file, lib_files)
    if problems:
        for problem in problems:
            print(f"FAIL: {problem}", file=sys.stderr)
        return 1
    graph = {module_name(project, path): deps for path, deps in parsed.items()}
    on_disk = {module_name(project, p) for p in lib_files}
    seen: set[str] = set()
    stack = [LIB]
    while stack:
        name = stack.pop()
        if name in seen:
            continue
        seen.add(name)
        if name not in graph:
            print(f"FAIL: {name} is imported but has no source file under {project}.", file=sys.stderr)
            return 1
        stack.extend(d for d in graph[name] if d == LIB or d.startswith(LIB + "."))
    missing = sorted(on_disk - seen)
    if missing:
        print("FAIL: modules under ResearchMath/ not imported by ResearchMath.lean:", file=sys.stderr)
        for name in missing:
            print(f"  {name}", file=sys.stderr)
        return 1
    if args.list:
        print("\n".join(sorted(on_disk)))
        return 0
    print(f"PASS: all {len(on_disk)} module(s) under {LIB}/ are reachable from {LIB}.lean "
          f"(imports read by Lean's header parser).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

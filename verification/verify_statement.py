"""Check the independently stated theorem against the built DET14 library."""

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


def main():
    source = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", type=Path, default=source.parent / "lean",
                        help="the built, pinned Lean project (defaults to ../lean)")
    parser.add_argument("--nanoda", action="store_true",
                        help="also check the proof export with the bundled Nanoda checker")
    args = parser.parse_args()
    project = args.project.resolve()
    prefix = subprocess.check_output(
        ["lake", "env", "lean", "--print-prefix"], cwd=project, text=True
    ).strip()
    bin_dir = Path(prefix) / "bin"
    suffix = ".exe" if os.name == "nt" else ""
    lean = bin_dir / ("lean" + suffix)
    manifest = json.loads((project / "lake-manifest.json").read_text(encoding="utf-8"))
    package_root = project / manifest["packagesDir"]
    dependency_libs = [package_root / pkg["name"] / ".lake/build/lib/lean"
                       for pkg in manifest["packages"]]
    project_lib = project / ".lake/build/lib/lean"
    if not (project_lib / "ResearchMath.olean").is_file():
        parser.error("build the pinned Lean project first using lake build")

    env = os.environ.copy()
    env["PATH"] = str(bin_dir) + os.pathsep + env.get("PATH", "")
    env["LEAN_PATH"] = os.pathsep.join(str(p) for p in dependency_libs if p.is_dir())
    with tempfile.TemporaryDirectory(prefix="det14-statement-") as directory:
        tmp = Path(directory)
        for module in ("Det14IndependentTarget", "Det14IndependentCheck"):
            shutil.copyfile(source / (module + ".lean"), tmp / (module + ".lean"))
            subprocess.run([lean, "-o", module + ".olean", module + ".lean"],
                           cwd=tmp, env=env, check=True)
            if module == "Det14IndependentTarget":
                print("Target compiled with only the pinned dependencies.", flush=True)
                env["LEAN_PATH"] = os.pathsep.join((str(tmp), str(project_lib), env["LEAN_PATH"]))

        if args.nanoda:
            proof = tmp / "det14-statement.ndjson"
            with proof.open("wb") as out:
                subprocess.run([bin_dir / ("leanexport" + suffix), "Det14IndependentCheck",
                                "--", "OrderFourteenAudit.matchesPrintedMaximum"],
                               stdout=out, cwd=tmp, env=env, check=True)
            config = tmp / "nanoda.json"
            config.write_text(json.dumps({
                "export_file_path": str(proof),
                "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
                "unpermitted_axiom_hard_error": True,
                "nat_extension": True,
                "string_extension": True,
                "pp_to_stdout": True,
                "print_success_message": True,
            }), encoding="utf-8")
            subprocess.run([bin_dir / ("nanoda_bin" + suffix), config],
                           cwd=tmp, env=env, check=True)


if __name__ == "__main__":
    main()

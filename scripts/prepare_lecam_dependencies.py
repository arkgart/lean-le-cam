"""Build missing pinned mathlib modules into a workspace overlay, without changing mathlib."""
from pathlib import Path
import argparse
import json
import os
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]


def main():
    revision = next(p["rev"] for p in json.loads((ROOT / "lake-manifest.json").read_text())["packages"]
                    if p["name"] == "mathlib")
    parser = argparse.ArgumentParser(__doc__)
    parser.add_argument("--dependency-root", type=Path,
                        default=ROOT/".lake/packages/mathlib")
    parser.add_argument("modules", nargs="*", default=["Mathlib.Probability.Distributions.Gaussian.Real"])
    args = parser.parse_args()
    dep = args.dependency_root.resolve()
    toolchain = (ROOT / "lean-toolchain").read_text().strip()
    if (dep / "lean-toolchain").read_text().strip() != toolchain:
        raise SystemExit("Dependency toolchain mismatch")
    lean = Path.home()/".elan/toolchains"/toolchain.replace("/", "--").replace(":", "---")/"bin/lean"
    overlay = ROOT/"tmp/lean-lecam/mathlib"
    # Lean resolves a module prefix to one search root, so an overlay must also
    # expose the already prepared artifacts under that prefix.
    prepared = dep/".lake/build/lib/lean/Mathlib"
    for directory, _, filenames in os.walk(prepared):
        source_dir = Path(directory)
        target_dir = overlay/"Mathlib"/source_dir.relative_to(prepared)
        target_dir.mkdir(parents=True, exist_ok=True)
        for filename in filenames:
            target = target_dir/filename
            if not target.exists():
                target.symlink_to(source_dir/filename)
    paths = [overlay, dep/".lake/build/lib/lean"]
    paths += sorted(p/".lake/build/lib/lean" for p in (dep/".lake/packages").iterdir())
    env = dict(os.environ, LEAN_PATH=":".join(map(str, paths)))
    seen, missing = set(), []

    def visit(name):
        if name in seen:
            return
        seen.add(name)
        relative = Path(name.replace(".", "/"))
        if any((p/relative.with_suffix(".olean")).is_file() for p in paths):
            return
        source = dep/relative.with_suffix(".lean")
        if not source.is_file():
            raise SystemExit(f"Missing source for {name}")
        for line in source.read_text().splitlines():
            match = re.match(r"\s*(?:public |private )?import (.*)", line)
            if match:
                for imported in match[1].split():
                    if imported.startswith("Mathlib."):
                        visit(imported)
        missing.append(name)

    for name in args.modules:
        visit(name)
    for i, name in enumerate(missing, 1):
        relative = Path(name.replace(".", "/"))
        output = overlay/relative.with_suffix(".olean")
        output.parent.mkdir(parents=True, exist_ok=True)
        print(f"[{i}/{len(missing)}] {name}", flush=True)
        result = subprocess.run([str(lean), "-DautoImplicit=false", "-DmaxSynthPendingDepth=3", "-o", str(output), str(dep/relative.with_suffix(".lean"))],
                                cwd=dep, env=env, capture_output=True, text=True, timeout=300)
        if result.returncode:
            print(result.stdout+result.stderr)
            raise SystemExit(result.returncode)
    print("Dependency overlay ready.", flush=True)


if __name__ == "__main__":
    main()

"""Compile the project's actual prime-window module against the original Lean 4.33.1 environment.

Arguments are the frozen checkout, its original compiled module directory, and the native Lean executable.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess


def check(frozen: Path, arithmetic: Path, lean: Path, with_supply: bool) -> None:
    commit = subprocess.check_output(["git", "-C", str(frozen), "rev-parse", "HEAD"], text=True).strip()
    manifest = json.loads((frozen / "lake-manifest.json").read_text(encoding="utf-8"))
    mathlib = next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib")
    version = subprocess.check_output([str(lean), "--version"], text=True).strip()
    if (commit != "40e56bab026552e089d7afcfeff08d2defb9c005" or
            mathlib != "0df444a360eaa60ab8c11dca51a86af692955474" or "version 4.33.1," not in version):
        raise ValueError(f"Unexpected arithmetic environment: {commit}, {mathlib}, {version}")
    print(f"{commit}\n{mathlib}\n{version}", flush=True)
    project = Path(__file__).resolve().parents[1]
    library = project / ".lake" / "native-window-bridge" / "lib"
    library.mkdir(parents=True, exist_ok=True)
    packages = frozen / ".lake" / "packages"
    paths = [library, arithmetic, *(p / ".lake" / "build" / "lib" / "lean" for p in packages.iterdir() if p.is_dir())]
    env = {**os.environ, "LEAN_PATH": os.pathsep.join(map(str, paths))}

    def compile_module(root: Path, name: str) -> None:
        stem = Path(*name.split("."))
        source = (root / stem).with_suffix(".lean")
        output = (library / stem).with_suffix(".olean")
        output.parent.mkdir(parents=True, exist_ok=True)
        print(f"Checking {name}", flush=True)
        subprocess.run([str(lean), "-j", "2", "--tstack=400000", "--root", str(root),
                        "-o", str(output), str(source)], cwd=frozen, env=env, check=True)

    compile_module(project, "HilbertPolya.PrimeWindow")
    for name in ("WindowNormalization", "NativeFamilyWindows", "NativeSparseFromSupply"):
        compile_module(project / "upstream", name)
    if with_supply:
        compile_module(project / "upstream", "NativeFamilySupply")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("frozen", type=Path)
    parser.add_argument("arithmetic", type=Path)
    parser.add_argument("lean", type=Path)
    parser.add_argument("--with-supply", action="store_true",
                        help="Also check the closed family witness using the original geometric modules.")
    args = parser.parse_args()
    check(args.frozen.resolve(), args.arithmetic.resolve(), args.lean.resolve(), args.with_supply)

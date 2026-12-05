"""Time native Lean imports and checksum a bounded sample of published objects."""

import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import tempfile
from time import perf_counter


PREFIX = ".lake/build/lib/lean/"


def sample(lib, manifest):
    with manifest.open(encoding="utf-8", buffering=4 * 1024**2) as stream:
        rows = [line.rstrip().split("  ", 1) for line in stream if line.endswith(".olean\n")]
    if len(rows) < 48:
        raise ValueError("Expected the complete frozen .olean manifest")
    # Choose equally spaced manifest positions. Limit uncompressed data to 48 MiB.
    candidates = [rows[(2*i+1)*len(rows)//96] for i in range(48)]
    for pass_number in (1, 2):
        start = perf_counter()
        count = total = 0
        for expected, name in candidates:
            if not name.startswith(PREFIX):
                raise ValueError(name)
            file = lib / name[len(PREFIX):]
            size = file.stat().st_size
            if size > 4*1024**2 or total + size > 48*1024**2:
                continue
            with file.open("rb") as src:
                actual = hashlib.file_digest(src, "sha256").hexdigest()
            if actual != expected:
                raise ValueError(f"Sample checksum failed: {name}")
            total += size
            count += 1
        elapsed = perf_counter() - start
        print(f"Sample pass {pass_number}: {count} objects, {total} bytes, {elapsed:.3f} s", flush=True)


def native_imports(lib, compiler):
    roots = " ".join(f"BuildAid.D{i}" for i in range(1, 6))
    probes = [("Standard library control", "Lean.LibrarySuggestions.Basic Lean.Elab.Command"),
              ("First five original imports", roots), ("Repeated five original imports", roots)]
    env = {**os.environ, "LEAN_PATH": str(lib)}
    print(subprocess.check_output([str(compiler), "--version"], text=True).strip(), flush=True)
    with tempfile.TemporaryDirectory(prefix="lean-original-import-") as tmp:
        probe = Path(tmp) / "Probe.lean"
        for label, modules in probes:
            imports = "".join(f"import {name}\n" for name in modules.split())
            probe.write_text(imports + "example (n : Nat) : n = n := rfl\n", encoding="utf-8")
            start = perf_counter()
            subprocess.run([str(compiler), "-j1", "--root", tmp, str(probe)], env=env, check=True)
            print(f"{label}: {perf_counter()-start:.3f} s", flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("lib", type=Path)
    p.add_argument("manifest", type=Path)
    p.add_argument("--lean", type=Path, help="Also time genuine compiled imports")
    args = p.parse_args()
    sample(args.lib, args.manifest)
    if args.lean:
        native_imports(args.lib, args.lean)

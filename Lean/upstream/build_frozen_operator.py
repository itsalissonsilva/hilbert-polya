"""Build the local Weil/operator sources with the original development's Lean."""

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from contextlib import contextmanager
import difflib
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]
PRINCIPAL_OBJECTS = ROOT / ".lake/principal-witness/lib-v2.2.0"
ORIGINAL = ROOT / ".lake" / "upstream-original"
BUILD = ROOT / ".lake" / "frozen-operator"
SOURCE = BUILD / "src"
OBJECTS = BUILD / "lib" / "lean"
LOGS = BUILD / "logs"
STAMPS = BUILD / "stamps"
PATCHES = ROOT / "upstream" / "frozen-patches"
TOOLCHAIN = "leanprover--lean4---v4.33.1"
REV = "0df444a360eaa60ab8c11dca51a86af692955474"
ORIGINAL_REV = "40e56bab026552e089d7afcfeff08d2defb9c005"
OPERATOR = "HilbertPolya.PrimeDilationFromWindows"


def digest(text):
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def apply_diff(original, patch):
    lines = original.splitlines(keepends=True)
    result = []
    pos = 0
    for line in patch.splitlines(keepends=True)[2:]:
        if line.startswith("@@"):
            start = int(re.match(r"@@ -(\d+)", line).group(1)) - 1
            result.extend(lines[pos:start])
            pos = start
        elif line.startswith(("-", " ")):
            if pos == len(lines) or lines[pos] != line[1:]:
                raise ValueError(f"Patch context does not match line {pos+1}")
            if line.startswith(" "):
                result.append(lines[pos])
            pos += 1
        elif line.startswith("+"):
            result.append(line[1:])
        else:
            raise ValueError(f"Unsupported patch line {line!r}")
    return "".join(result + lines[pos:])


def sources():
    files = [ROOT / "HilbertPolya.lean", *sorted((ROOT / "HilbertPolya").glob("*.lean"))]
    return {p.relative_to(ROOT).with_suffix("").as_posix().replace("/", "."): p for p in files}


def native_env():
    packages = ORIGINAL / ".lake" / "packages"
    manifest = json.loads((ORIGINAL / "lake-manifest.json").read_text(encoding="utf-8"))
    if next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib") != REV:
        raise ValueError("Unexpected upstream mathlib revision")
    elan = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
    support_value = os.environ.get("HP_NATIVE_SUPPORT")
    support = Path(support_value) if support_value else None
    default_lean = elan / "toolchains" / TOOLCHAIN / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    if support is not None:
        attestation = json.loads((support / "packages/support.json").read_text(encoding="utf-8"))
        if attestation["mathlib"] != REV or attestation["original"] != ORIGINAL_REV:
            raise ValueError("Unexpected Linux support-image pins")
        default_lean = support / "toolchain/bin/lean"
    lean = Path(os.environ.get("HP_NATIVE_LEAN", default_lean))
    version = subprocess.check_output([str(lean), "--version"], text=True).strip()
    head = subprocess.check_output(["git", "-C", str(packages / "mathlib"), "rev-parse", "HEAD"],
                                   text=True).strip()
    original_head = subprocess.check_output(["git", "-C", str(ORIGINAL), "rev-parse", "HEAD"],
                                            text=True).strip()
    if "version 4.33.1," not in version or head != REV or original_head != ORIGINAL_REV:
        raise ValueError(f"Unexpected compiler, mathlib or original checkout: {version}, {head}, {original_head}")
    print(f"{version}\nmathlib {head}\noriginal {original_head}", flush=True)
    paths = [OBJECTS, ORIGINAL / ".lake/build/lib/lean"]
    if support is not None:
        paths = [support / "toolchain/lib/lean", support / "packages", *paths]
    else:
        paths.extend(p / ".lake/build/lib/lean" for p in sorted(packages.iterdir()) if p.is_dir())
    return str(lean), dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))


@contextmanager
def principal_environment(lib, original_lib):
    """Preserve local-object precedence while serving misses on Linux filesystems."""
    lean, env = native_env()
    if not os.environ.get("HP_NATIVE_SUPPORT"):
        env["LEAN_PATH"] = os.pathsep.join([str(lib), str(original_lib), env["LEAN_PATH"]])
        yield lean, env
        return
    support = Path(os.environ["HP_NATIVE_SUPPORT"])
    index = json.loads(Path(__file__).with_name("principal-window-sources.json").read_text())
    modules = set(index["modules"]) | {"PrincipalWindowWitness", "PrincipalDilation", "ProofDependencyAudit"}
    with tempfile.TemporaryDirectory(prefix="hp-witness-imports-", dir="/tmp") as temporary:
        links = Path(temporary)
        # A missing module now costs one local directory lookup. Hits for the
        # freshly compiled witness and Weil modules still use their exact outputs.
        (links / "HilbertPolya").symlink_to(OBJECTS / "HilbertPolya", target_is_directory=True)
        for prefix in {name.split(".")[0] for name in modules if "." in name}:
            (links / prefix).symlink_to(lib / prefix, target_is_directory=True)
        for name in {n for n in modules if "." not in n} | {"HilbertPolya"}:
            source = OBJECTS if name == "HilbertPolya" else lib
            for ext in (".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig"):
                (links / (name + ext)).symlink_to(source / (name + ext))
        support_libs = [support / "toolchain/lib/lean", support / "packages"]
        # Probe the in-memory libraries first when the small original slice is on DrvFS.
        # The full original library has a native mount and distinct module namespaces.
        drive_mount = re.match(r"^/mnt/[A-Za-z]/", str(original_lib))
        native = [links, *support_libs, original_lib] if drive_mount else [links, original_lib, *support_libs]
        fast_index = support / "originals-fast.json"
        if original_lib == Path("/hp") and fast_index.is_file():
            from frozen_olean_image import MANIFEST_SHA, MODULES
            index = json.loads(fast_index.read_bytes())
            if (index.get("original") == ORIGINAL_REV and index.get("manifest_sha256") == MANIFEST_SHA
                    and index.get("complete_objects") == MODULES and index.get("combined_root")):
                combined = Path(index["combined_root"])
                if combined.is_absolute() and combined.is_dir():
                    # Lean resolves a top-level namespace to one directory.
                    # The combined view includes all original modules.
                    native[native.index(original_lib)] = combined
                    print(f"Using complete original library with {index['objects']} plain objects at {combined}",
                          flush=True)
        fallback = [p for p in env["LEAN_PATH"].split(os.pathsep) if p not in set(map(str, native))]
        env["LEAN_PATH"] = os.pathsep.join([*map(str, native), *fallback])
        print("Linux import order: " + env["LEAN_PATH"], flush=True)
        yield lean, env


def check_printed_axioms(output, declarations):
    data = output.read_text(encoding="utf-8")
    for name in declarations:
        label = f"'{name}'"
        if f"{label} does not depend on any axioms" in data:
            continue
        match = re.search(re.escape(label) + r" depends on axioms:\s*\[([^\]]*)\]", data)
        if not match:
            raise ValueError(f"Missing axiom audit for {name}. See {output}")
        axioms = {part.strip() for part in match[1].split(",") if part.strip()}
        if axioms - {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError(f"Unexpected axiom in proof of {name}. See {output}")


def audit(lean, env):
    source = ROOT / "upstream" / "NativeOperatorAudit.lean"
    lake = Path(lean).with_name("lake.exe" if os.name == "nt" else "lake")
    output = ROOT / "verification" / "frozen-operator-audit.txt"
    output.parent.mkdir(exist_ok=True)
    with output.open("wb") as stream:
        result = subprocess.run([str(lake), "env", lean, str(source)], cwd=ORIGINAL, env=env,
                                stdout=stream, stderr=subprocess.STDOUT)
    if result.returncode:
        print(f"Native audit failed. See {output}", flush=True)
        return result.returncode
    check_printed_axioms(output, ["HilbertPolya.Weil.mixedWeil_explicitFormula",
                                  "HilbertPolya.Weil.prime_dilation_of_sparsePrimeWindows"])
    print(f"Native operator audit passed. Output: {output}", flush=True)
    return 0


def prepare(files, clean):
    for folder in (SOURCE, OBJECTS, LOGS, STAMPS):
        folder.mkdir(parents=True, exist_ok=True)
    for name, path in files.items():
        rel = path.relative_to(ROOT)
        dest = SOURCE / rel
        dest.parent.mkdir(parents=True, exist_ok=True)
        canonical = path.read_text(encoding="utf-8")
        patch = PATCHES / (name + ".patch")
        desired = apply_diff(canonical, patch.read_text(encoding="utf-8")) if patch.exists() else canonical
        stamp = STAMPS / (name + ".source")
        key = digest(desired)
        if clean or not dest.exists() or not stamp.exists() or stamp.read_text() != key:
            if dest.exists() and not clean and stamp.exists():
                working = dest.read_text(encoding="utf-8")
                if digest(working) not in (stamp.read_text(), key):
                    raise ValueError(f"Reconcile edited isolated file {dest} with new source or patch")
            dest.write_text(desired, encoding="utf-8")
            stamp.write_text(key)


def record(files, name):
    src = files[name]
    rel = src.relative_to(ROOT)
    before = src.read_text(encoding="utf-8").splitlines(keepends=True)
    after = (SOURCE / rel).read_text(encoding="utf-8").splitlines(keepends=True)
    patch = "".join(difflib.unified_diff(before, after, "a/" + rel.as_posix(), "b/" + rel.as_posix()))
    if patch:
        PATCHES.mkdir(parents=True, exist_ok=True)
        (PATCHES / (name + ".patch")).write_text(patch, encoding="utf-8")
        print(f"Recorded {name}", flush=True)


def run(args):
    files = sources()
    if args.record:
        for name in args.record:
            record(files, name)
        return 0
    prepare(files, args.clean_sources)
    lean, env = native_env()
    imports = {}
    for name, path in files.items():
        src = (SOURCE / path.relative_to(ROOT)).read_text(encoding="utf-8")
        imports[name] = [m for m in re.findall(r"^import (HilbertPolya[.\w]*)\s*$", src, re.M) if m in files]
    target = set(args.targets or files)
    if args.audit:
        target.add(OPERATOR)
    if target.difference(files):
        raise ValueError("Unknown modules: " + ", ".join(sorted(target.difference(files))))
    def include(name):
        for dep in imports[name]:
            if dep not in target:
                target.add(dep)
                include(dep)
    for name in list(target):
        include(name)
    done = {}
    failed = {}
    active = {}
    def compile_one(name, key):
        rel = files[name].relative_to(ROOT)
        obj = OBJECTS / rel.with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        stamp = STAMPS / (name + ".built")
        if obj.exists() and stamp.exists() and stamp.read_text() == key:
            return 0, True
        with (LOGS / (name + ".log")).open("wb") as log:
            result = subprocess.run([lean, "-j", str(args.lean_threads), "-o", str(obj), str(rel)],
                                    cwd=SOURCE, env=env, stdout=log, stderr=subprocess.STDOUT)
        if result.returncode == 0:
            stamp.write_text(key)
        return result.returncode, False
    print(f"Targets: {len(target)}, workers: {args.jobs}, Lean threads per job: {args.lean_threads}", flush=True)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while len(done) < len(target):
            for name in sorted(target):
                if len(active) >= args.jobs:
                    break
                if name in done or name in (v[0] for v in active.values()) or any(d not in done for d in imports[name]):
                    continue
                src = (SOURCE / files[name].relative_to(ROOT)).read_text(encoding="utf-8")
                key = digest("\n".join([TOOLCHAIN, REV, src] + [done[d] for d in imports[name]]))
                if failed.get(name) == key:
                    continue
                fut = pool.submit(compile_one, name, key)
                active[fut] = (name, key)
            if not active:
                break
            completed, _ = wait(active, return_when=FIRST_COMPLETED)
            for fut in completed:
                name, key = active.pop(fut)
                code, cached = fut.result()
                if code:
                    failed[name] = key
                    print(f"FAIL {name} ({code}) -> {LOGS / (name + '.log')}", flush=True)
                else:
                    done[name] = key
                    failed.pop(name, None)
                    if not cached:
                        print(f"OK {len(done)}/{len(target)} {name}", flush=True)
    report = {"successful": sorted(done), "failed": sorted(failed),
              "blocked": sorted(target.difference(done, failed))}
    (BUILD / "report.json").write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"Built {len(done)}/{len(target)}; failed: {', '.join(sorted(failed)) or 'none'}", flush=True)
    if len(done) != len(target):
        return 1
    return audit(lean, env) if args.audit else 0


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("targets", nargs="*")
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--lean-threads", type=int, default=2)
    parser.add_argument("--clean-sources", action="store_true", help="restore isolated copies from recorded patches")
    parser.add_argument("--record", nargs="+", help="save local compatibility changes as reproducible diffs")
    parser.add_argument("--audit", action="store_true", help="check the assembled theorem with the frozen Lake environment")
    sys.exit(run(parser.parse_args()))

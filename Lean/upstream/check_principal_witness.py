"""Compile the pinned principal window, its Weil specialization, and optionally the generator."""

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from build_frozen_operator import ORIGINAL_REV, PRINCIPAL_OBJECTS, REV, ROOT, check_printed_axioms, principal_environment
from frozen_olean_image import PREFIX, read_manifest


PIN = "ac1a412d78ef04ca964e69f3f355bfdbbbb4e35f"
PUBLISHED_OPTIONS = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DmaxSynthPendingDepth=3"]
STAGE = ROOT / ".lake" / "principal-witness"
SOURCES = STAGE / "src"
LIB = PRINCIPAL_OBJECTS
VERIFY = ROOT / "verification"


def run_recorded(args, output, env=None):
    output.parent.mkdir(parents=True, exist_ok=True)
    with output.open("wb") as stream:
        result = subprocess.run(args, env=env, stdout=stream, stderr=subprocess.STDOUT)
    with output.open("rb") as stream:
        shutil.copyfileobj(stream, sys.stdout.buffer)
    sys.stdout.buffer.flush()
    result.check_returncode()


def source_blob(repo, name):
    section = "support" if name.startswith("AlpogeSimplified.") else "project_layer"
    rel = name.replace(".", "/") + ".lean"
    return subprocess.check_output(["git", "-C", str(repo), "show", f"{PIN}:lean/{section}/{rel}"])


def common_original_artifacts(original_lib):
    # The graph ranks lookup frequency only. The pinned manifest supplies the
    # allowed names, and Lean still reads the actual headers and import lists.
    graph = json.loads((ROOT / ".lake/original-imports.json").read_bytes())
    counts = Counter(dep for imports in graph.values() for dep in imports if dep in graph)
    del graph
    manifest = read_manifest(ROOT / ".lake/frozen-cache/olean-manifest.sha256", pinned=True)
    artifacts = {}
    for name, _ in counts.most_common(8192):
        rel = name.replace(".", "/") + ".olean"
        if PREFIX + rel not in manifest:
            raise ValueError(f"Original import index contains an unpinned module: {name}")
        obj = original_lib / rel
        if obj.is_file() and not any(obj.with_suffix(s).is_file() for s in
                                     (".olean.server", ".olean.private", ".ir", ".ir.sig")):
            artifacts[name] = [[str(obj)], []]
    print(f"Pre-resolving {len(artifacts)} frequently imported frozen originals", flush=True)
    return artifacts


def build(original_lib, repo, final, prepare_support, modules, resolve_common_originals=False,
          no_leak_env=False, warm=()):
    LIB.mkdir(parents=True, exist_ok=True)
    with principal_environment(LIB, original_lib) as (lean, env):
        if resolve_common_originals:
            artifacts = common_original_artifacts(original_lib)
            with tempfile.TemporaryDirectory(prefix="hp-principal-setup-") as temp:
                return build_modules(original_lib, repo, final, prepare_support, modules, lean, env,
                                     artifacts, Path(temp) / "module.json")
        return build_modules(original_lib, repo, final, prepare_support, modules, lean, env,
                             no_leak_env=no_leak_env, warm=warm)


def build_modules(original_lib, repo, final, prepare_support, modules, lean, env, artifacts=None, setup=None,
                  no_leak_env=False, warm=()):
    manifest = json.loads((Path(__file__).with_name("principal-window-sources.json")).read_text())
    if manifest["commit"] != PIN:
        raise ValueError("Unexpected principal-character revision")
    print(f"PrincipalSupply revision {PIN}", flush=True)

    def compile_module(root, name, oid=None):
        module = Path(*name.split("."))
        target = LIB / module.with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        stamp = target.with_suffix(".receipt")
        build_key = f"{PIN} {ORIGINAL_REV} {REV} {oid} {' '.join(PUBLISHED_OPTIONS)}"
        def checked_object():
            if not oid or not stamp.is_file() or not target.is_file():
                return False
            with target.open("rb") as stream:
                obj_hash = hashlib.file_digest(stream, "sha256").hexdigest()
            return stamp.read_text() == f"{build_key} {obj_hash}"

        if checked_object():
            print("Reusing checked", name, flush=True)
            return
        source_file = root / module.with_suffix(".lean")
        args = [lean, "-j", "2", "--tstack=400000"]
        if no_leak_env and name != "ProofDependencyAudit":
            args.extend(["--run", str(ROOT / "upstream/NonLeakingFrontend.lean"), str(source_file), name,
                         str(target), "published" if oid else "local", *warm])
        else:
            args.extend(["-DmaxHeartbeats=4000000", *(PUBLISHED_OPTIONS if oid else []),
                         "--root", str(root), "-o", str(target), str(source_file)])
        if artifacts and name != "ProofDependencyAudit":
            # Omitting 'imports' keeps the textual imports from this source file.
            setup.write_text(json.dumps({"name": name, "isModule": False, "dynlibs": [], "plugins": [],
                                         "options": {}, "importArts": artifacts}, separators=(",", ":")),
                             encoding="utf-8")
            args.insert(1, f"--setup={setup}")
        print("Checking", name, flush=True)
        if name in ("PrincipalWindowWitness", "PrincipalDilation"):
            window = name == "PrincipalWindowWitness"
            output = VERIFY / ("principal-window-witness.txt" if window else "principal-dilation.txt")
            run_recorded(args, output, env)
            declarations = (["PrincipalSupply.principal_windows",
                             "HilbertPolya.Weil.sparsePrimeWindows_of_principal_windows"] if window else
                            ["HilbertPolya.Weil.prime_side_dilation"])
            check_printed_axioms(output, declarations)
        else:
            result = subprocess.run(args, env=env)
            if result.returncode in (-9, -15) and name == "PrincipalSp4II" and checked_object():
                print("Reusing independently compiled", name, flush=True)
                return
            result.check_returncode()
        if oid:
            with target.open("rb") as stream:
                obj_hash = hashlib.file_digest(stream, "sha256").hexdigest()
            stamp.write_text(f"{build_key} {obj_hash}")

    compiled = set()

    def visit(name):
        if name in compiled:
            return
        source = SOURCES.joinpath(*name.split(".")).with_suffix(".lean")
        if repo:
            blob = source_blob(repo, name)
            source.parent.mkdir(parents=True, exist_ok=True)
            source.write_bytes(blob)
        else:
            blob = source.read_bytes()
        oid = hashlib.sha1(b"blob %d\0" % len(blob) + blob).hexdigest()
        if oid != manifest["modules"][name]:
            raise ValueError(f"{source} differs from the pinned Git blob")
        for dep in re.findall(r"^import ([\w.]+)", blob.decode("utf-8"), re.M):
            if dep in manifest["modules"]:
                visit(dep)
        compile_module(SOURCES, name, oid)
        compiled.add(name)

    if modules or prepare_support:
        for name in modules or ("WindowTransport", "SupplyCriterion", "PrincipalLog"):
            if name not in manifest["modules"]:
                raise ValueError(f"{name} is outside the pinned PrincipalSupply import closure")
            visit(name)
        return
    visit("PrincipalSupply")
    compile_module(ROOT / "upstream", "PrincipalWindowWitness")
    if final:
        compile_module(ROOT / "upstream", "ProofDependencyAudit")
        compile_module(ROOT / "upstream", "PrincipalDilation")
        output = (VERIFY / "principal-dilation.txt").read_text(encoding="utf-8")
        root = "PrincipalSupply.principal_windows"
        audit_lines = [line for line in output.splitlines() if line.startswith(
            ("Auditing ", "REVIEW: ", "CLEAR: ", "Reachable axioms: ", "Result for "))]
        exhausted = any(line.startswith("CLEAR: exhausted ") and f"from {root};" in line for line in audit_lines)
        if not exhausted or f"Result for {root}: 0" not in audit_lines:
            raise RuntimeError("The final module did not report a completed upstream proof audit")
        (VERIFY / "principal-release-dependencies.txt").write_text(
            "\n".join(audit_lines) + "\n", encoding="utf-8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--original-lib", type=Path, required=True,
                        help="Directory containing the original Development and Formalism objects")
    parser.add_argument("--principal-repo", type=Path, help="Git checkout containing the pinned release")
    parser.add_argument("--object-dir", type=Path, default=PRINCIPAL_OBJECTS,
                        help="Where to import and emit checked principal-audit modules")
    parser.add_argument("--output-dir", type=Path, default=VERIFY,
                        help="Where to record the witness, final theorem and dependency audit")
    parser.add_argument("--no-leak-env", action="store_true",
                        help="Use the pinned frontend APIs without making the imported environment persistent")
    parser.add_argument("--warm-module", action="append", default=[],
                        help="Initialize an existing module in a separate logical environment before importing the source")
    parser.add_argument("--resolve-common-originals", action="store_true",
                        help="Pre-resolve common frozen .olean paths using the local graph and authenticated manifest")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--final", action="store_true", help="Apply the native operator theorem and audit its arithmetic input")
    mode.add_argument("--prepare-support", action="store_true", help="Build principal-audit prerequisites that need only Mathlib")
    mode.add_argument("--module", dest="modules", action="append",
                      help="Build a member of the pinned PrincipalSupply import closure; repeat for more modules")
    args = parser.parse_args()
    LIB = args.object_dir.resolve()
    VERIFY = args.output_dir.resolve()
    if args.resolve_common_originals and args.no_leak_env:
        parser.error("The non-leaking frontend reads its original import paths directly")
    if args.warm_module and not args.no_leak_env:
        parser.error("Initializer warmup requires --no-leak-env")
    try:
        build(args.original_lib.resolve(), args.principal_repo, args.final, args.prepare_support, args.modules,
              args.resolve_common_originals, args.no_leak_env, args.warm_module)
    except subprocess.CalledProcessError as error:
        print(error, file=sys.stderr, flush=True)
        raise SystemExit(128 - error.returncode if error.returncode < 0 else error.returncode)

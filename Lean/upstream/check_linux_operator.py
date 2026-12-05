"""Prepare a workspace-only Linux Lean and check its imports from the Windows build."""

import argparse
from contextlib import nullcontext
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tarfile
import time


ROOT = Path(__file__).resolve().parents[1]
STAGE = ROOT / ".lake" / "frozen-linux-toolchain"
RELEASE = "lean-4.33.1-linux"
SHA256 = "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"
PROBE = """import HilbertPolya.Weil
import HilbertPolya.StrongGenerator

open HilbertPolya

example (a : ℝ) (f g : Weil.Signal) :
    Weil.form (Weil.translate a f) (Weil.translate a g) = Weil.form f g :=
  Weil.form_translate a f g

#check StrongGenerator.operator
#print axioms StrongGenerator.mem_graph
"""


def linux_path(path):
    path = path.resolve()
    if os.name != "nt":
        return str(path)
    return "/mnt/" + path.drive[0].lower() + "/" + "/".join(path.parts[1:])


def prepare():
    archive = STAGE / (RELEASE + ".tar.zst")
    with archive.open("rb") as src:
        digest = hashlib.file_digest(src, "sha256").hexdigest()
    if digest != SHA256:
        raise ValueError(f"Unexpected Linux compiler checksum {digest}")
    with tarfile.open(archive, "r|zst") as src:
        for member in src:
            parts = Path(member.name).parts
            if not parts or parts[0] != RELEASE or ".." in parts:
                raise ValueError(f"Unexpected release member {member.name!r}")
            name = "/".join(parts[1:])
            core = name.startswith("lib/lean/") and name.endswith(
                (".so", ".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig")
            )
            if not member.isfile() or not (core or name in ("bin/lean", "bin/lake")):
                continue
            target = STAGE.joinpath(*parts)
            target.parent.mkdir(parents=True, exist_ok=True)
            temporary = target.with_name(target.name + ".installing")
            with temporary.open("wb") as out:
                shutil.copyfileobj(src.extractfile(member), out, 2**20)
            temporary.replace(target)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--distro", default="Ubuntu-24.04")
    parser.add_argument("--prepare", action="store_true", help="extract the checked Linux release")
    parser.add_argument("--compiler", help="Ubuntu path to an existing native 4.33.1 compiler")
    parser.add_argument("--support", help="Ubuntu mount containing toolchain and packages")
    parser.add_argument("--original-lib", help="Ubuntu path to the original read-only library")
    args = parser.parse_args()
    if os.name != "nt":
        from build_frozen_operator import OBJECTS, PRINCIPAL_OBJECTS, check_printed_axioms, native_env, principal_environment
        if args.compiler:
            os.environ["HP_NATIVE_LEAN"] = args.compiler
        if args.support:
            os.environ["HP_NATIVE_SUPPORT"] = args.support
        elif not args.compiler and "HP_NATIVE_SUPPORT" not in os.environ:
            mounted = Path("/mnt/hilbert-polya-lean-native")
            if (mounted / "packages/support.json").is_file():
                os.environ["HP_NATIVE_SUPPORT"] = str(mounted)
        support = os.environ.get("HP_NATIVE_SUPPORT")
        original = Path(args.original_lib or "/mnt/hilbert-polya-40e56")
        lib = PRINCIPAL_OBJECTS
        environment = (principal_environment(lib, original) if support else nullcontext(native_env()))
        with environment as (lean, env):
            if support:
                paths = [Path(p) for p in env["LEAN_PATH"].split(os.pathsep)]
                expected = {"HilbertPolya/Weil.olean": OBJECTS, "Lean.olean": Path(support) / "toolchain/lib/lean",
                            "Mathlib.olean": Path(support) / "packages"}
                manifest = json.loads(Path(__file__).with_name("principal-window-sources.json").read_text())
                local_modules = [(name.replace(".", "/") + ".olean", lib) for name in manifest["modules"]]
                for name, root in local_modules + [("BuildAid/D1.olean", original)]:
                    if (root / name).is_file():
                        expected[name] = root
                for name, root in expected.items():
                    first = next(p / name for p in paths if (p / name).is_file())
                    if not first.samefile(root / name):
                        raise RuntimeError(f"{name} resolves to the wrong output: {first}")
                    print(f"{name} -> {first.resolve()}", flush=True)
            subprocess.run([str(Path(lean).with_name("lake")), "--version"], check=True)
            (STAGE / "Probe.lean").write_text(PROBE, encoding="utf-8")
            obj = "Probe-" + Path(lean).parents[1].name + ".olean"
            start = time.monotonic()
            result = subprocess.run([lean, "-j", "1", "-o", obj, "Probe.lean"], cwd=STAGE, env=env,
                                    text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            output = STAGE / (Path(obj).stem + ".txt")
            output.write_text(result.stdout, encoding="utf-8")
            print(result.stdout, end="", flush=True)
            result.check_returncode()
            check_printed_axioms(output, ["HilbertPolya.StrongGenerator.mem_graph"])
            print(f"Linux checked {obj} in {time.monotonic()-start:.2f}s with HP_NATIVE_LEAN={lean}", flush=True)
        return
    wsl = ["wsl.exe", "--distribution", args.distro, "--cd", linux_path(STAGE)]
    if args.prepare:
        prepare()
    command = [*wsl, "--exec", "python3", "-B", linux_path(Path(__file__))]
    if args.compiler or args.prepare:
        command.extend(["--compiler", args.compiler or linux_path(STAGE / RELEASE / "bin" / "lean")])
    if args.support:
        command.extend(["--support", args.support])
    if args.original_lib:
        command.extend(["--original-lib", args.original_lib])
    subprocess.run(command, check=True)


if __name__ == "__main__":
    main()

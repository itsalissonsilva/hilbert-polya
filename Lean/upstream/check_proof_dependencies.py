"""Audit the already-built v2.2.0 window's term graph, or run the Lean-only controls."""

import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from build_frozen_operator import PRINCIPAL_OBJECTS, TOOLCHAIN, principal_environment


HERE = Path(__file__).resolve().parent
AUDITOR = HERE / "ProofDependencyAudit.lean"
POLICY = HERE / "principal-zero-exclusion-names.txt"
WINDOW = "PrincipalSupply.principal_windows"


def run_fixture():
    elan = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
    lean = elan / "toolchains" / TOOLCHAIN / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    if support := os.environ.get("HP_NATIVE_SUPPORT"):
        lean = Path(support) / "toolchain/bin/lean"
    lean = Path(os.environ.get("HP_NATIVE_LEAN", lean))
    version = subprocess.check_output([str(lean), "--version"], text=True).strip()
    if "version 4.33.1," not in version:
        raise ValueError(f"Unexpected compiler: {version}")
    print(version, flush=True)
    with tempfile.TemporaryDirectory(prefix="hp-proof-audit-") as temp:
        tmp = Path(temp)
        env = {**os.environ, "LEAN_PATH": str(tmp)}
        sources = {
            "AuditEndpoints": """module
public section
namespace AuditEndpoints
@[expose] def Goal (n : Nat) : Prop := n = n ∧ True
theorem zeroFreeControl (n : Nat) : Goal n := ⟨rfl, trivial⟩
theorem forbidden (n : Nat) : Goal n := ⟨rfl, trivial⟩
private theorem step (n : Nat) : Goal n := forbidden n
theorem viaPrivate (n : Nat) : Goal n := step n
@[expose] def Tag (_ : Goal 0) := Unit
end AuditEndpoints
""",
            "AuditClient": """module
public import AuditEndpoints
public section
open AuditEndpoints
namespace AuditClient
theorem clean (n : Nat) : Goal n := zeroFreeControl n
theorem dirty (n : Nat) : Goal n := viaPrivate n
opaque hidden : Goal 0 := forbidden 0
def typeOnly : Tag (forbidden 0) := ()
end AuditClient
#print axioms AuditClient.clean
#print axioms AuditClient.dirty
""",
        }
        for name, source in sources.items():
            path = tmp / f"{name}.lean"
            path.write_text(source, encoding="utf-8")
            subprocess.run([str(lean), "--root", temp, "-o", str(tmp / f"{name}.olean"),
                            str(path)], env=env, check=True)
        denylist = tmp / "names.txt"
        denylist.write_text("AuditEndpoints.forbidden\n", encoding="utf-8")
        checks = {"AuditClient.clean": 0, "AuditClient.dirty": 2, "AuditClient.hidden": 2,
                  "AuditClient.typeOnly": 2, "AuditClient.absent": 3}
        result = subprocess.run([str(lean), "--run", str(AUDITOR), "AuditClient",
                                 str(denylist), *checks], env=env, capture_output=True,
                                text=True, encoding="utf-8", errors="replace")
        print(result.stdout, end="")
        if result.stderr:
            print(result.stderr, end="", file=sys.stderr)
        if result.returncode != max(checks.values()):
            raise RuntimeError(f"Unexpected audit exit code {result.returncode}")
        for name, code in checks.items():
            if f"Result for {name}: {code}\n" not in result.stdout:
                raise RuntimeError(f"Incorrect result for {name}")
        for edge in ["REVIEW: AuditClient.clean [value] AuditEndpoints.zeroFreeControl",
                     "[type] AuditEndpoints.forbidden", "[value] AuditEndpoints.forbidden",
                     "[value] _private.AuditEndpoints.0.AuditEndpoints.step"]:
            if edge not in result.stdout:
                raise RuntimeError(f"Expected term edge missing: {edge}")
        subprocess.run([str(lean), "--root", str(HERE), "-o", str(tmp / "ProofDependencyAudit.olean"),
                        str(AUDITOR)], env=env, check=True)
        inline = tmp / "InlineAudit.lean"
        inline.write_text('''import AuditClient
import ProofDependencyAudit

run_cmd do
  let source := System.FilePath.mk (← Lean.getFileName)
  let result ← ProofDependencyAudit.auditRoots (← Lean.getEnv) (source.withFileName "names.txt")
    [`AuditClient.clean, `AuditClient.dirty, `AuditClient.hidden, `AuditClient.typeOnly, `AuditClient.absent]
  if result != 3 then throwError "unexpected test audit result {result}"
''', encoding="utf-8")
        check = subprocess.run([str(lean), "--root", temp, str(inline)], env=env, capture_output=True,
                               text=True, encoding="utf-8", errors="replace")
        print(check.stdout, end="")
        if check.stderr:
            print(check.stderr, end="", file=sys.stderr)
        check.check_returncode()
        for name, code in checks.items():
            if f"Result for {name}: {code}\n" not in check.stdout:
                raise RuntimeError(f"Incorrect audit result inside the final-module environment for {name}")
        print("PASS: in-module audit also sees the private, opaque, and type-only edges.")
        print("PASS: independent proof, direct/transitive/opaque/type dependency, missing root.")
    return 0


def run_principal(original_lib):
    with principal_environment(PRINCIPAL_OBJECTS, original_lib) as (lean, env):
        return subprocess.run([str(lean), "--tstack=400000", "--run", str(AUDITOR),
                               "PrincipalSupply", str(POLICY), WINDOW], env=env).returncode


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--self-test", action="store_true")
    mode.add_argument("--original-lib", type=Path,
                      help="Path to the compiled original library used to build PrincipalSupply")
    opts = parser.parse_args()
    sys.exit(run_fixture() if opts.self_test else run_principal(opts.original_lib.resolve()))

"""Check the conductor-one normalization using the frozen upstream definitions.

From Lean/, run: lake env python upstream/check_normalization.py PATH_TO_UPSTREAM_GIT
Only the definitions and elementary lemmas used for normalization are projected.
This check does not certify the family comparison or the existence of windows.
"""
import os
from pathlib import Path
import subprocess
import sys

REVISION = "40e56bab026552e089d7afcfeff08d2defb9c005"
PREFIX = "Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/"


def check(repo: Path) -> None:
    project = Path(__file__).resolve().parents[1]
    dest = project / ".lake" / "window-normalization"
    source = dest / "src"
    output = dest / "lib"

    def excerpt(name: str, begin: str, end: str) -> str:
        raw = subprocess.check_output(
            ["git", "-C", str(repo), "show", f"{REVISION}:src/{name}.lean"]
        ).decode("utf-8").replace("\r\n", "\n")
        start = raw.index(begin)
        return raw[start:raw.index(end, start)]

    units = [
        "import Mathlib.NumberTheory.LSeries.Nonvanishing",
        "import Mathlib.NumberTheory.LSeries.DirichletContinuation",
        "import Mathlib.NumberTheory.DirichletCharacter.Orthogonality",
        "import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt",
        "import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma",
        "import Mathlib.Tactic.NormNum",
        "noncomputable section",
        excerpt("Formalism/StatementOC", "namespace Formalism", "open ArithmeticFunction in\n\ndef Schi"),
        "end Formalism",
        excerpt(PREFIX + "PrimePairSizeCondition", "namespace Formalism.HC", "structure HType"),
        excerpt(PREFIX + "Analytic", "namespace An", "def Induces"),
        "end An",
        excerpt(PREFIX + "ExplicitFormulaErrorOfHostConditions", "structure Level", "theorem zeroFreeOn_of_cyc"),
        excerpt(PREFIX + "Window", "def HasWindows ", "theorem HasWindows.mono"),
        "end Formalism.HC",
    ]
    name = PREFIX + "Window"
    src = source / (name + ".lean")
    obj = output / (name + ".olean")
    src.parent.mkdir(parents=True, exist_ok=True)
    obj.parent.mkdir(parents=True, exist_ok=True)
    src.write_text("\n".join(units), encoding="utf-8")
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(output), env["LEAN_PATH"]])
    subprocess.run(["lean", "--root", str(source), "-o", str(obj), str(src)], check=True, env=env)
    subprocess.run(["lean", str(project / "upstream/WindowNormalization.lean")], check=True, env=env)


if __name__ == "__main__":
    check(Path(sys.argv[1]).resolve())

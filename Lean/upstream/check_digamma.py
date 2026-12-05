"""Check the frozen Euler harmonic limit against the project's causal gamma kernel.

From Lean/, run lake env python upstream/check_digamma.py [upstream-source.tar.gz].
"""
import hashlib
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile


PROJECT = Path(__file__).resolve().parents[1]
REVISION = "40e56bab026552e089d7afcfeff08d2defb9c005"
SOURCE = "src/Development/AutomorphicSpectrum/Proofs/GlobalProofs/DigammaTendstoLogSubHarmonic.lean"
SHA256 = "45b897beaeba6856b67e6862361611be6f30055cdce63c64c58f68ebc3c99a48"


def check(archive: Path) -> None:
    member = f"riemann-hypothesis-original-{REVISION}/{SOURCE}"
    with tarfile.open(archive, "r|gz") as tar:
        raw = next(tar.extractfile(entry).read() for entry in tar if entry.name == member)
    if hashlib.sha256(raw).hexdigest() != SHA256:
        raise ValueError(f"The content of {member} does not match the pinned proof")

    # Adapt theorem names to the pinned mathlib API. Keep the statements, hypotheses and
    # mathematical proof intact. Require each expected site to occur exactly once.
    source = raw.decode("utf-8").removeprefix("import Mathlib\n")
    for before, after in [
        ("apply Finset.prod_le_prod (fun j", "apply Finset.prod_le_prod₀ (fun j"),
        ("logDeriv_div (f :=", "logDeriv_fun_div (f :="),
        ("logDeriv_mul (f :=", "logDeriv_fun_mul (f :="),
        ("logDeriv_prod (f :=", "logDeriv_fun_prod (f :="),
    ]:
        if source.count(before) != 1:
            raise ValueError(f"Unexpected pinned source around {before}")
        source = source.replace(before, after)
    imports = """import HilbertPolya.GammaResolvent
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
"""
    conclusion = """
namespace HilbertPolya.Weil.GammaResolvent
theorem checked_digamma_transform {z : ℂ} (hz : 0 ≤ z.re) :
    (Complex.digamma (1/4+z/2)-Complex.digamma (1/4))/2 =
      z * laplace (fun u : ℝ => (kernel u : ℂ)) z :=
  digamma_transform GlobalTheory.CompanionTheory.DigammaLimit.tendsto_log_sub_sum_digamma hz
#print axioms checked_digamma_transform
end HilbertPolya.Weil.GammaResolvent
"""
    with tempfile.TemporaryDirectory() as directory:
        proof = Path(directory) / "CheckedGammaKernel.lean"
        proof.write_text(imports + source + conclusion, encoding="utf-8")
        subprocess.run(["lean", str(proof)], cwd=PROJECT, check=True)


if __name__ == "__main__":
    check(Path(sys.argv[1]) if len(sys.argv) > 1 else PROJECT / ".lake/upstream-original-source.tar.gz")

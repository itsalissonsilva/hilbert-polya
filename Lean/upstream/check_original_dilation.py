"""Check the closed dilation theorem in one import of the original arithmetic library."""
import argparse
from datetime import datetime, timezone
import os
from pathlib import Path
import signal
import subprocess
import sys
import time

from build_frozen_operator import ROOT, check_printed_axioms, principal_environment


def timestamp():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def run_step(args, env, output, deadline):
    print(f"{timestamp()} starting {args[-1]}", flush=True)
    if time.time() >= deadline:
        return 124
    with output.open("wb") as log:
        launch = {"creationflags": subprocess.CREATE_NO_WINDOW} if os.name == "nt" else {"start_new_session": True}
        proc = subprocess.Popen(args, cwd=ROOT, env=env, stdin=subprocess.DEVNULL,
                                stdout=log, stderr=subprocess.STDOUT, **launch)

        def stop():
            if os.name == "nt":
                proc.kill()
            else:
                os.killpg(proc.pid, signal.SIGKILL)
            proc.wait()
        try:
            while proc.poll() is None:
                remaining = deadline - time.time()
                if remaining <= 0:
                    print(f"{timestamp()} wall-time limit reached; stopping process group {proc.pid}", flush=True)
                    stop()
                    return 124
                time.sleep(min(2, remaining))
        except BaseException:
            if proc.poll() is None:
                stop()
            raise
    print(f"{timestamp()} Lean exit {proc.returncode}; {output}", flush=True)
    return proc.returncode if proc.returncode >= 0 else 128 - proc.returncode


def main(deadline, original_lib, out):
    out.mkdir(parents=True, exist_ok=True)
    lib = ROOT / ".lake/original-direct/lib"
    lib.mkdir(parents=True, exist_ok=True)
    source = ROOT / "upstream/OriginalPrimeDilation.lean"
    if not source.is_file():
        raise FileNotFoundError(source)
    with principal_environment(lib, original_lib) as (lean, env):
        common = [str(lean), "-j", "2", "--tstack=400000"]
        target = lib / "OriginalPrimeDilation.olean"
        raw = out / "lean-output.txt"
        status = run_step([*common, "--run", str(source.with_name("NonLeakingFrontend.lean")),
                           str(source), source.stem, str(target), "local", "Mathlib"], env, raw, deadline)
        if status:
            return status
        if not target.is_file():
            raise RuntimeError("Lean returned without writing the closed theorem object")
        check_printed_axioms(raw, ["HilbertPolya.Original.sparsePrimeWindows_from_original",
                                  "HilbertPolya.Weil.prime_side_dilation_from_original"])
        root = "HilbertPolya.Original.sparsePrimeWindows_from_original"
        log = raw.read_text(encoding="utf-8")
        if f"Result for {root}: 0" not in log or f"from {root}; no listed endpoint reached" not in log:
            raise RuntimeError("The compiler did not report a completed arithmetic proof-dependency audit")
        print(f"Closed theorem and audited arithmetic input: {target}", flush=True)
        return 0


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--deadline", required=True, help="Absolute UTC deadline, e.g. 2026-12-04T10:22:00Z")
    parser.add_argument("--original-lib", type=Path, required=True)
    parser.add_argument("--output-dir", type=Path, required=True)
    opts = parser.parse_args()
    stop = datetime.fromisoformat(opts.deadline.replace("Z", "+00:00"))
    if stop.utcoffset() is None:
        parser.error("deadline requires a timezone")
    try:
        code = main(stop.timestamp(), opts.original_lib.resolve(), opts.output_dir.resolve())
    except Exception as error:
        print(f"{timestamp()} {type(error).__name__}: {error}", file=sys.stderr, flush=True)
        code = 1
    opts.output_dir.mkdir(exist_ok=True, parents=True)
    receipt = opts.output_dir / "exit.txt"
    tmp = receipt.with_suffix(".tmp")
    tmp.write_text(f"{code}\n")
    tmp.replace(receipt)
    sys.exit(code)

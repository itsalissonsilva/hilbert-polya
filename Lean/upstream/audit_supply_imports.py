"""Report the source-level import closure of the four native arithmetic roots."""

import argparse
from collections import deque
import hashlib
from pathlib import Path
import re
import subprocess
import tarfile


ROOTS = (
    "Development.AutomorphicArithmetic.ThetaCorrespondence.ThetaPairLifts."
    "ThirdPlaceSeries.EveryCharacterOfLiteratureOfVWin",
    "Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument."
    "ThresholdArguments.DenseThresholdCases.VwinOfRow",
    "Development.AutomorphicArithmetic.Foundations.LocalLanglands.LocalCentralUnits.RecTExists",
    "Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.IntegralStructures.RowSrc",
)
COMMIT = "40e56bab026552e089d7afcfeff08d2defb9c005"
NAMES = {
    "forall_goal_of_shape_of_hyps", "nonempty_hyps_definite_side_of_closed_bound",
    "supplyChi", "vwin_of_row", "galoisLocalGlobalStrong_recParameter", "recTExists",
    "shape_closed_link_n_of_green", "FamilyClassConnected", "HostExW", "TopG",
}
COMMAND = re.compile(rb"^(?:(?:public|private|protected|meta|noncomputable)\s+)*(import|theorem|def|lemma|abbrev)\s+([^\s:(]+)", re.M)


def pinned_blobs(checkout):
    tree = subprocess.check_output(
        ["git", "-C", str(checkout), "--no-lazy-fetch", "ls-tree", "-rz", COMMIT, "src"]
    )
    blobs = {}
    for item in tree.split(b"\0"):
        if item:
            meta, path = item.split(b"\t", 1)
            if path.endswith(b".lean"):
                blobs[path.decode("utf-8").removeprefix("src/")] = meta.split()[2].decode("ascii")
    return blobs


def scan(archive, checkout):
    expected = pinned_blobs(checkout)
    graph = {}
    declarations = []
    with tarfile.open(archive, "r|gz") as tar:
        for entry in tar:
            name = entry.name.partition("/src/")[2]
            if not name.endswith(".lean") or not entry.isfile():
                continue
            source = tar.extractfile(entry).read()
            blob = hashlib.sha1(b"blob %d\0" % len(source) + source).hexdigest()
            if blob != expected.pop(name):
                raise ValueError(f"Content differs from commit {COMMIT} at {name}")
            module = name[:-5].replace("/", ".")
            imports = []
            for hit in COMMAND.finditer(source):
                kind, word = hit.groups()
                token = word.decode("utf-8")
                if kind == b"import":
                    imports.append(token)
                elif token.rsplit(".", 1)[-1] in NAMES:
                    declarations.append((module, source.count(b"\n", 0, hit.start()) + 1, token))
            graph[module] = imports
    if expected:
        raise ValueError(f"Archive omitted {len(expected)} original source modules")
    return graph, declarations


def closure(graph, roots):
    used = set()
    todo = deque(roots)
    while todo:
        name = todo.pop()
        if name in graph and name not in used:
            used.add(name)
            todo.extend(graph[name])
    return used


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source_archive", type=Path)
    parser.add_argument("original_checkout", type=Path)
    parser.add_argument("--objects", type=Path, help="Directory containing restored original .olean files")
    args = parser.parse_args()
    graph, declarations = scan(args.source_archive, args.original_checkout)
    print("Verified every Lean source blob against Git commit", COMMIT)
    print("Original project modules read:", len(graph))
    for root in ROOTS:
        print(len(closure(graph, [root])), root)
    all_used = closure(graph, ROOTS)
    print("Union of original module imports:", len(all_used))
    print("Roots already provided by other listed roots:")
    for root in ROOTS:
        if root in closure(graph, [name for name in ROOTS if name != root]):
            print(" ", root)
    if args.objects:
        present = {p.relative_to(args.objects).with_suffix("").as_posix().replace("/", ".")
                   for p in args.objects.rglob("*.olean")}
        print("Objects in this union already present:", len(present & all_used))
        print("Objects missing from this union:", len(all_used - present))
    print("Project modules outside this union:")
    for name in sorted(graph.keys() - all_used):
        print(" ", name)
    print("Declaration locations:")
    for module, line, token in sorted(declarations):
        print(f"{module}:{line}  {token}")

"""Stream the frozen Lean 4.33.1 binaries into a read-only SquashFS library (Linux)."""

import argparse
import collections
from contextlib import ExitStack
import hashlib
import os
from pathlib import Path, PurePosixPath
import shutil
import subprocess
import sys
import tarfile
import tempfile


ARCHIVE_SIZE = 28638044751
ARCHIVE_SHA = "953bab5386a7849527a11960f80a2fab427c49c637d6e94cc75788dd8f40196b"
MANIFEST_SHA = "fb3609ad73a17102e6e3e2346c5358a9c0957bcf5945442a7e5ffaa00c441ff5"
PREFIX = ".lake/build/lib/lean/"
MODULES = 175187
MIB = 1024 * 1024


def digest(path):
    result = hashlib.sha256()
    with path.open("rb") as stream:
        while chunk := stream.read(8 * MIB):
            result.update(chunk)
    return result.hexdigest()


class HashReader:
    def __init__(self, stream):
        self.stream = stream
        self.hash = hashlib.sha256()

    def read(self, size):
        data = self.stream.read(size)
        self.hash.update(data)
        return data


def read_manifest(path, pinned):
    if pinned and digest(path) != MANIFEST_SHA:
        raise ValueError("Manifest checksum differs from the frozen source")
    items = {}
    with path.open(encoding="utf-8", buffering=4 * MIB) as manifest:
        for line in manifest:
            checksum, name = line.rstrip("\n").split("  ", 1)
            if not name.startswith(PREFIX) or len(checksum) != 64 or name in items:
                raise ValueError(f"Invalid or duplicate manifest entry: {name}")
            rel = name[len(PREFIX):]
            parts = PurePosixPath(rel)
            if (not rel or parts.is_absolute() or ".." in parts.parts or str(parts) != rel
                    or "\\" in rel or parts.suffix not in {".olean", ".ilean"}):
                raise ValueError(f"Unexpected member: {name}")
            items[name] = bytes.fromhex(checksum)
    counts = collections.Counter(PurePosixPath(name).suffix for name in items)
    if not counts[".olean"] or (pinned and counts != {".olean": MODULES, ".ilean": MODULES}):
        raise ValueError(f"Unexpected counts: {counts}")
    return items


def forward(archive, output, items):
    count = 0
    with tarfile.open(fileobj=archive, mode="r|", bufsize=MIB) as source, \
            tarfile.open(fileobj=output, mode="w|", bufsize=MIB) as target:
        for item in source:
            name = item.name.removeprefix("./")
            if item.isdir() and (name == PREFIX.rstrip("/") or name.startswith(PREFIX)):
                continue
            if not item.isfile() or name not in items:
                raise ValueError(f"Unexpected or duplicate archive member: {item.name}")
            reader = HashReader(source.extractfile(item))
            expected = items.pop(name)
            if name.endswith(".olean"):
                entry = tarfile.TarInfo(name[len(PREFIX):])
                entry.size = item.size
                entry.mode = 0o444
                target.addfile(entry, reader)
            else:
                while reader.read(MIB):
                    pass
            if reader.hash.digest() != expected:
                raise ValueError(f"Incorrect SHA256: {name}")
            count += 1
            if count % 25000 == 0:
                print(f"Verified {count} members", flush=True)
            # Stream mode in Ubuntu Python 3.12 still caches every TarInfo.
            source.members.clear()
            target.members.clear()
        if items:
            raise ValueError(f"Missing {len(items)} members, e.g. {next(iter(items))}")
    # tarfile stops at the first end marker. Drain the decompressor to its exit.
    while archive.read(MIB):
        pass
    return count


def build(archive, manifest, output, pinned=True, wsl=None):
    items = read_manifest(manifest, pinned)
    if pinned:
        print(f"Manifest SHA256 {MANIFEST_SHA}, {len(items)} pinned entries; hashing the archive", flush=True)
        if archive.stat().st_size != ARCHIVE_SIZE or digest(archive) != ARCHIVE_SHA:
            raise ValueError("Compressed archive size or SHA256 differs from the frozen release")
        print(f"Verified archive SHA256 {ARCHIVE_SHA} ({ARCHIVE_SIZE} bytes)", flush=True)
    if output.exists():
        raise FileExistsError(output)
    with tempfile.TemporaryDirectory(prefix=".olean-pack-", dir=output.parent) as temp:
        image = Path(temp) / "objects.squashfs"
        launcher = ["wsl.exe", "-d", wsl, "--exec"] if wsl else []
        target = subprocess.check_output([*launcher, "wslpath", "-u", image.resolve().as_posix()],
                                         encoding="utf-8").strip() if wsl else str(image)
        # Stock WSL2 6.6 enables SquashFS zlib and disables SquashFS zstd.
        writer = [*launcher, "sqfstar", "-no-progress", "-comp", "gzip", "-Xcompression-level", "6",
                  "-b", "1M", "-processors", "3", "-mem", "700M", "-all-root", "-no-xattrs", target]
        with ExitStack() as stack:
            data = None
            if wsl:
                from compression import zstd
                stream = stack.enter_context(zstd.ZstdFile(archive, "rb"))
            else:
                zstd_bin = shutil.which("zstd")
                decoder = ([zstd_bin, "-dc", "--", archive] if zstd_bin
                           else ["/usr/lib/apt/apt-helper", "cat-file", archive])
                data = stack.enter_context(subprocess.Popen(decoder, stdout=subprocess.PIPE))
                stream = data.stdout
            pack = stack.enter_context(subprocess.Popen(writer, stdin=subprocess.PIPE))
            try:
                count = forward(stream, pack.stdin, items)
                pack.stdin.close()
                if (data and data.wait()) or pack.wait():
                    raise RuntimeError("Decompressor or mksquashfs failed")
            except BaseException:
                if data:
                    data.kill()
                pack.kill()
                raise
        # Same filesystem, link publishes atomically only when destination is absent.
        os.link(image, output)
    print(f"Verified {count} source members; image {output} ({output.stat().st_size} bytes)")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("manifest", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--wsl", help="Run sqfstar in this WSL distribution, reading NTFS in Windows Python 3.14")
    args = parser.parse_args()
    build(args.archive, args.manifest, args.output, wsl=args.wsl)

"""Pack the verified Linux compiler and locally cached mathlib objects for WSL."""

import argparse
from collections import defaultdict
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import time
import zlib

from build_frozen_operator import ORIGINAL, ORIGINAL_REV, REV
from check_linux_operator import RELEASE, SHA256, STAGE, linux_path


EXTENSIONS = (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig")
IMAGE = STAGE / "native-packages.squashfs"
CORE_IMAGE = STAGE / "native-core.squashfs"
CORE_MANIFEST = STAGE / "native-core-members.json"


def cached_files(root, prefix):
    directories = [root]
    while directories:
        with os.scandir(directories.pop()) as entries:
            for entry in entries:
                if entry.is_dir(follow_symlinks=False):
                    directories.append(Path(entry.path))
                    continue
                rel = Path(entry.path).relative_to(root).as_posix()
                if entry.name.endswith(EXTENSIONS) and entry.is_file(follow_symlinks=False):
                    yield prefix + "/" + rel, Path(entry.path), entry.stat().st_size


def release_members():
    with tarfile.open(STAGE / (RELEASE + ".tar.zst"), "r|zst") as tar:
        for info in tar:
            parts = info.name.split("/")
            if not parts or parts[0] != RELEASE or ".." in parts:
                raise ValueError(f"Unexpected release path {info.name!r}")
            rel = "/".join(parts[1:])
            needed = rel in ("bin/lean", "bin/lake") or (
                rel.startswith("lib/lean/") and rel.endswith(EXTENSIONS + (".so",)))
            if needed and info.isfile():
                yield "toolchain/" + rel, info.size, tar.extractfile(info)


def inputs():
    with (STAGE / (RELEASE + ".tar.zst")).open("rb") as src:
        if hashlib.file_digest(src, "sha256").hexdigest() != SHA256:
            raise ValueError("Unexpected Linux release hash")
    entries = []
    packages = ORIGINAL / ".lake/packages"
    manifest = json.loads((ORIGINAL / "lake-manifest.json").read_text())
    if next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib") != REV:
        raise ValueError("Mathlib pin mismatch")
    for checkout, pin in ((ORIGINAL, ORIGINAL_REV), (packages / "mathlib", REV)):
        head = subprocess.check_output(["git", "-C", str(checkout), "rev-parse", "HEAD"], text=True).strip()
        if head != pin:
            raise ValueError(f"Unexpected git revision {head} for {checkout}")
    for package in sorted(packages.iterdir()):
        lib = package / ".lake/build/lib/lean"
        if lib.is_dir():
            entries.extend((name.removeprefix("packages/"), path, size)
                           for name, path, size in cached_files(lib, "packages"))
    names = {name for name, _, _ in entries}
    if len(names) != len(entries):
        raise ValueError("Colliding package-object names")
    for name in ("Mathlib.olean",):
        if name not in names:
            raise ValueError(f"Incomplete support tree: {name}")
    return sorted(entries)


def compressed_estimate(entries, level):
    total = defaultdict(int)
    selected = defaultdict(int)
    sizes = defaultdict(int)
    def measure(name, size, open_source):
        group = min(24, size.bit_length())
        total[group] += size
        if size < 8 * 2**20 and zlib.crc32(name.encode()) % 32:
            return
        compressor = zlib.compressobj(level)
        with open_source() as src:
            while chunk := src.read(2**20):
                sizes[group] += len(compressor.compress(chunk))
        sizes[group] += len(compressor.flush())
        selected[group] += size
    for name, path, size in entries:
        measure(name, size, lambda: path.open("rb"))
    estimate = int(sum(total[g] * sizes[g] / selected[g] if selected[g] else total[g] for g in total))
    print(f"Input {sum(total.values())} bytes, {len(entries)} files. Gzip-{level} sample "
          f"{sum(selected.values())} -> {sum(sizes.values())} bytes. Projection {estimate} bytes.", flush=True)
    return estimate


def prepare_core(distro):
    """Make the core image, or salvage a complete core from a closed tar stream."""
    saved = STAGE / "native-support.building"
    hashes = {}
    rebuild = not saved.exists() and not CORE_IMAGE.exists()
    pack = None
    stream = None
    if rebuild:
        pack = subprocess.Popen(["wsl.exe", "-d", distro, "--exec", "sqfstar", "-no-progress",
            "-comp", "gzip", "-Xcompression-level", "6", "-b", "1M", "-processors", "1", "-mem", "192M",
            "-all-root", "-no-xattrs", linux_path(saved)], stdin=subprocess.PIPE)
        stream = tarfile.open(fileobj=pack.stdin, mode="w|", bufsize=2**20)
        point = tarfile.TarInfo("packages")
        point.type, point.mode = tarfile.DIRTYPE, 0o555
        stream.addfile(point)
    for name, size, src in release_members():
        data = src.read()
        hashes[name] = hashlib.sha256(data).hexdigest()
        if stream:
            entry = tarfile.TarInfo(name)
            entry.size, entry.mode = size, (0o555 if "/bin/" in name else 0o444)
            stream.addfile(entry, io.BytesIO(data))
    if stream:
        stream.close()
        pack.stdin.close()
        if pack.wait():
            raise RuntimeError("Could not build compiler support image")
    CORE_MANIFEST.write_text(json.dumps({"archive": SHA256, "files": hashes}), encoding="utf-8")
    if not CORE_IMAGE.exists():
        saved.rename(CORE_IMAGE)
    write_image_hash(CORE_IMAGE)
    print(f"Release manifest: {len(hashes)} exact runtime files; core image {CORE_IMAGE.stat().st_size} bytes.",
          flush=True)


def write_image_hash(image):
    with image.open("rb") as src:
        digest = hashlib.file_digest(src, "sha256").hexdigest()
    image.with_suffix(".sha256").write_text(digest + "\n", encoding="ascii")


def stage_in_ram(name, distro):
    image = CORE_IMAGE if name == "core" else IMAGE
    write_image_hash(image)
    digest = image.with_suffix(".sha256").read_text().strip()
    with image.open("rb") as src:
        subprocess.run(["wsl.exe", "-d", distro, "-u", "root", "--exec", "python3", "-B",
                        linux_path(Path(__file__)), "--receive-ram", name, str(image.stat().st_size),
                        digest], stdin=src, check=True)


def receive_in_ram(name, size, digest):
    if name not in ("core", "packages") or len(digest) != 64:
        raise ValueError("Unexpected RAM backing file")
    root = Path("/dev/shm/hilbert-polya-lean-support")
    root.mkdir(exist_ok=True, mode=0o755)
    target = root / f"native-{name}.squashfs"
    if target.exists():
        with target.open("rb") as src:
            if hashlib.file_digest(src, "sha256").hexdigest() != digest:
                raise ValueError(f"Existing RAM image differs: {target}")
        return
    available = next(int(line.split()[1]) * 1024 for line in Path("/proc/meminfo").read_text().splitlines()
                     if line.startswith("MemAvailable:"))
    if available < size + 4_000_000_000 or shutil.disk_usage(root).free < size:
        raise ValueError("Insufficient temporary RAM for support image")
    partial = target.with_suffix(".receiving")
    hashed = hashlib.sha256()
    with partial.open("xb") as dest:
        while chunk := sys.stdin.buffer.read(2**20):
            hashed.update(chunk)
            dest.write(chunk)
    if partial.stat().st_size != size or hashed.hexdigest() != digest:
        raise ValueError(f"RAM transport verification failed for {target}")
    partial.chmod(0o444)
    partial.rename(target)
    print(f"Verified {size} Linux tmpfs bytes: {name} {digest}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--measure-only", action="store_true")
    parser.add_argument("--core-only", action="store_true")
    parser.add_argument("--verify-core", type=Path, help="hash every runtime object on the actual Linux mount")
    parser.add_argument("--stage-ram", choices=("core", "packages"),
                        help="stream one workspace image into temporary WSL RAM without DrvFS reads")
    parser.add_argument("--receive-ram", nargs=3, help=argparse.SUPPRESS)
    parser.add_argument("--distro", default="Ubuntu-24.04")
    parser.add_argument("--image-limit", type=int, default=3_600_000_000)
    parser.add_argument("--main-reservation", type=int, default=32_000_000_000)
    parser.add_argument("--compression-level", type=int, choices=range(1, 10), default=6)
    parser.add_argument("--free-reserve", type=int, default=2_000_000_000)
    args = parser.parse_args()
    if args.stage_ram:
        stage_in_ram(args.stage_ram, args.distro)
        return
    if args.receive_ram:
        name, size, digest = args.receive_ram
        receive_in_ram(name, int(size), digest)
        return
    if args.verify_core:
        evidence = json.loads(CORE_MANIFEST.read_text(encoding="utf-8"))
        if evidence["archive"] != SHA256:
            raise ValueError("Core manifest is for a different release")
        mounted = args.verify_core
        expected = evidence["files"]
        observed = {p.relative_to(mounted).as_posix() for p in (mounted / "toolchain").rglob("*")
                    if p.is_file()}
        if observed != expected.keys():
            raise ValueError(f"Missing or extra core files: {observed.symmetric_difference(expected.keys())}")
        for name, digest in expected.items():
            with (mounted / name).open("rb") as src:
                if hashlib.file_digest(src, "sha256").hexdigest() != digest:
                    raise ValueError(f"Incorrect mounted compiler object: {name}")
        print(f"Verified {len(observed)} mounted files against Linux release {SHA256}", flush=True)
        return
    entries = inputs()
    if args.core_only:
        prepare_core(args.distro)
        return
    if not CORE_IMAGE.is_file() or not CORE_MANIFEST.is_file():
        raise ValueError("Run --core-only and verify the read-only compiler mount first")
    estimate = compressed_estimate(entries, args.compression_level)
    partial = IMAGE.with_suffix(".building")
    def guard(packing=False, complete=False):
        cache = ORIGINAL.parent / "frozen-cache"
        while True:
            used = max((p.stat().st_size for p in cache.glob("**/*.squashfs")), default=0)
            future_main = 0 if (cache / "original-objects.squashfs").exists() else max(
                0, args.main_reservation - used)
            actual = partial.stat().st_size if partial.exists() else 0
            remaining = 0 if complete else max(0, int(estimate * 1.05) - actual)
            free = shutil.disk_usage(STAGE).free
            if actual > args.image_limit:
                raise RuntimeError(f"Support image exceeds its byte limit: {actual}")
            if free >= future_main + args.free_reserve + remaining:
                return
            detail = f"{free=}, {future_main=}, {remaining=}, {actual=}"
            if not packing:
                raise RuntimeError(f"Insufficient space to start support image ({detail})")
            print(f"Waiting for competing space reservations ({detail})", flush=True)
            time.sleep(30)
    print(f"Host free {shutil.disk_usage(STAGE).free} bytes.", flush=True)
    if args.measure_only:
        return
    if IMAGE.exists() or partial.exists():
        raise FileExistsError("A completed or in-progress support image already exists")
    if estimate > args.image_limit:
        raise RuntimeError("Projected support image exceeds its disk limit")
    guard()
    writer = ["wsl.exe", "-d", args.distro, "--exec", "sqfstar", "-no-progress", "-comp", "gzip",
              "-Xcompression-level", str(args.compression_level), "-b", "1M", "-processors", "1", "-mem", "192M",
              "-all-root", "-no-xattrs", linux_path(partial)]
    report = {"mathlib": REV, "original": ORIGINAL_REV, "compiler_archive_sha256": SHA256,
              "objects": len(entries), "source_bytes": sum(size for _, _, size in entries)}
    with subprocess.Popen(writer, stdin=subprocess.PIPE) as pack:
        try:
            with tarfile.open(fileobj=pack.stdin, mode="w|", bufsize=2**20) as stream:
                def append(name, size, src):
                    item = tarfile.TarInfo(name)
                    item.size, item.mode = size, (0o555 if "/bin/" in name else 0o444)
                    stream.addfile(item, src)
                for index, (name, path, size) in enumerate(entries):
                    with path.open("rb") as src:
                        append(name, size, src)
                    if index % 2048 == 0:
                        guard(packing=True)
                        print(f"Packed {index}/{len(entries)}", flush=True)
                data = json.dumps(report, indent=2).encode()
                item = tarfile.TarInfo("support.json")
                item.size, item.mode = len(data), 0o444
                stream.addfile(item, io.BytesIO(data))
            pack.stdin.close()
            if pack.wait():
                raise RuntimeError("sqfstar failed")
            guard(packing=True, complete=True)
        except BaseException:
            pack.kill()
            raise
    partial.rename(IMAGE)
    write_image_hash(IMAGE)
    print(f"Support image {IMAGE}: {IMAGE.stat().st_size} bytes", flush=True)


if __name__ == "__main__":
    main()

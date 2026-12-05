"""Publish a byte-checked ext4 layout of the pinned native support image in WSL."""

from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import shutil
import stat
import subprocess
import time


IMAGE_HASH = "69786070d7fce3337ebab4d76776c431695aca9e7e0899ccdf660c053cb3d6bc"
IMAGE = Path("/dev/shm/hilbert-polya-lean-support/native-packages.squashfs")
TOOLCHAIN = Path("/mnt/hilbert-polya-lean-native/toolchain")
TARGET = Path("/var/tmp/hilbert-polya-native-plain-69786070")
GIB = 1024**3
HOST_FLOOR = 3*GIB


def host_free():
    return shutil.disk_usage("/mnt/c").free


def sha256(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def verify_files(packages):
    command = ["unsquashfs", "-no-progress", "-processors", "2", "-pf", "/dev/stdout", str(IMAGE)]
    with subprocess.Popen(command, stdout=subprocess.PIPE) as reader:
        stream = reader.stdout
        expected = {}
        chunks = {}
        for line in stream:
            if line == b"#\n":
                if stream.readline() != b"# START OF DATA - DO NOT MODIFY\n" or stream.readline() != b"#\n":
                    raise ValueError("Unrecognized source data header")
                break
            name, kind, timestamp, mode, uid, gid, *fields = line.decode().rstrip("\n").split(" ")
            rel = Path(name)
            if name != "/" and (rel.is_absolute() or ".." in rel.parts):
                raise ValueError(f"Unexpected image path: {name}")
            path = packages if name == "/" else packages / rel
            attrs = path.lstat()
            if (stat.S_IMODE(attrs.st_mode), attrs.st_uid, attrs.st_gid, int(attrs.st_mtime)) != (
                    int(mode, 8), int(uid), int(gid), int(timestamp)):
                raise ValueError(f"Image metadata mismatch: {name}")
            if kind == "D" and stat.S_ISDIR(attrs.st_mode):
                expected[name] = kind
            elif kind == "R" and stat.S_ISREG(attrs.st_mode) and len(fields) == 3:
                size, offset, sparse = map(int, fields)
                if size != attrs.st_size or sparse:
                    raise ValueError(f"Image file extent mismatch: {name}")
                chunks.setdefault((offset, size), []).append(name)
                expected[name] = kind
            else:
                raise ValueError(f"Unexpected image entry: {name} {kind}")
        disk_count = sum(len(files) + len(dirs) for _, dirs, files in os.walk(packages)) + 1
        if disk_count != len(expected):
            raise ValueError(f"Extracted tree has {disk_count} nodes, expected {len(expected)}")
        manifest = {}
        position = 0
        first = time.monotonic()
        for (offset, size), names in sorted(chunks.items()):
            if position != offset:
                raise ValueError(f"Unverified source data gap at {position} versus {offset}")
            remaining = size
            digest = hashlib.sha256()
            while remaining:
                block = stream.read(min(1024**2, remaining))
                if not block:
                    raise ValueError("Truncated source verification stream")
                digest.update(block)
                remaining -= len(block)
            position += size
            value = digest.hexdigest()
            for name in names:
                if sha256(packages / name) != value:
                    raise ValueError(f"Extracted content SHA-256 mismatch: {name}")
                manifest[name] = value
            if time.monotonic() - first >= 30:
                print(f"Verified {len(manifest)} package files against the original data", flush=True)
                first = time.monotonic()
        if stream.read(1) or reader.wait():
            raise ValueError("Unexpected trailing source data or verification process failure")
    ordered = hashlib.sha256()
    for name in sorted(manifest):
        ordered.update(f"{manifest[name]}  {name}\n".encode())
    counts = Counter(expected.values())
    return {"files": counts["R"], "directories": counts["D"], "raw_bytes": sum(
        size * len(names) for (_, size), names in chunks.items()), "files_manifest_sha256": ordered.hexdigest()}


def main():
    if os.geteuid() or TARGET.exists() or TARGET.is_symlink():
        raise RuntimeError("Requires a fresh native root, running as WSL root for original metadata")
    if subprocess.check_output(["findmnt", "-n", "-o", "FSTYPE", "-T", str(TARGET.parent)], text=True).strip() != "ext4":
        raise RuntimeError("The target parent must be native ext4")
    if sha256(IMAGE) != IMAGE_HASH or not (TOOLCHAIN / "bin/lean").is_file():
        raise ValueError("Pinned native support image or compiler unavailable")
    index = subprocess.check_output(["unsquashfs", "-lln", str(IMAGE)], text=True)
    sizes = [int(line.split(maxsplit=5)[2]) for line in index.splitlines() if line.startswith("-")]
    required = sum((size+4095) // 4096 * 4096 for size in sizes)
    if host_free() < required + HOST_FLOOR + 256*1024**2:
        raise OSError(f"Insufficient physical host space for {required} bytes while reserving 3 GiB")
    print(f"Authenticated RAM image {IMAGE_HASH}; {len(sizes)} package files, {sum(sizes)} raw bytes, "
          f"{required} allocated bytes, host free {host_free()}", flush=True)
    stage = TARGET.with_name(TARGET.name + ".partial")
    stage.mkdir(mode=0o755)
    packages = stage / "packages"
    with subprocess.Popen(["unsquashfs", "-no-progress", "-processors", "2", "-d", str(packages), str(IMAGE)]) as extract:
        while extract.poll() is None:
            if host_free() < HOST_FLOOR + 128*1024**2:
                extract.terminate()
                raise OSError("Stopping extraction to preserve the 3 GiB physical host reservation")
            time.sleep(0.5)
        if extract.returncode:
            raise RuntimeError(f"Package extraction exited {extract.returncode}")
    result = verify_files(packages)
    if result["files"] != len(sizes) or result["raw_bytes"] != sum(sizes):
        raise ValueError("Extracted file count or byte total differs")
    result.update({"image_sha256": IMAGE_HASH, "toolchain": str(TOOLCHAIN), "support": json.loads(
        (packages / "support.json").read_text())})
    (stage / "toolchain").symlink_to(TOOLCHAIN, target_is_directory=True)
    (stage / "verified.json").write_text(json.dumps(result, sort_keys=True) + "\n")
    stage.rename(TARGET)
    print(f"Verified HP_NATIVE_SUPPORT={TARGET}", flush=True)
    print(json.dumps(result, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()

"""Remount the existing verified Lean archive with kernel loop devices and no FUSE workers."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time

from frozen_olean_image import MANIFEST_SHA, MODULES, PREFIX, read_manifest
from restore_frozen_layers import BACKING, CACHE, RECEIPTS, ROOT, durable_json, empty_mount_target, mount_layers, mount_source
from restore_small_linux_originals import MAX_BYTES, MODULE_COUNT, REVISION, SUPPORT, TARGET, verified_overlay

CORE = ROOT / ".lake/frozen-linux-toolchain/native-core.squashfs"
CORE_SHA = "547319b77f18031d1510eed22b9277bd0f3752115dca3a9370e41c0c190e957f"
CORE_MOUNT = Path("/mnt/hilbert-polya-lean-native")
RAM_CORE = Path("/dev/shm/hilbert-polya-lean-support/native-core.squashfs")


def core_mount(ext4_image=None):
    if CORE.with_suffix(".sha256").read_text().strip() != CORE_SHA:
        raise ValueError("Unexpected stored native compiler receipt")
    image = RAM_CORE if ext4_image is None else ext4_image.resolve(strict=True)
    expected_fs = "tmpfs" if ext4_image is None else "ext4"
    if ext4_image is not None and not image.is_file():
        raise ValueError(f"Expected an existing native ext4 compiler image: {image}")
    if image.is_symlink() or image.parent.is_symlink():
        raise ValueError(f"Unexpected compiler image symlink: {image}")
    probe = Path("/dev/shm") if ext4_image is None else image
    fs = subprocess.check_output(["findmnt", "-n", "-o", "FSTYPE", "-T", str(probe)], text=True).strip()
    if fs != expected_fs:
        raise ValueError(f"Expected {expected_fs} backing for {image}, found {fs}")
    source = mount_source(CORE_MOUNT)
    if source:
        attached = subprocess.check_output(["losetup", "-n", "-O", "NAME", "-j", str(image)], text=True).split()
        if source not in attached:
            raise ValueError(f"{CORE_MOUNT} is occupied by a different backing image; expected {image}")
    else:
        empty_mount_target(CORE_MOUNT)
    if ext4_image is None:
        # Checks the content hash even when reusing an existing tmpfs copy. Only the compiler
        # goes to RAM; packages remain in their verified plain directory.
        subprocess.run(["bash", str(ROOT / "upstream/mount_linux_support.sh"), "--core-only", "--ram"], check=True)
    else:
        with image.open("rb") as f:
            if hashlib.file_digest(f, "sha256").hexdigest() != CORE_SHA:
                raise ValueError("Native ext4 core image differs from the pinned compiler")
        if not source:
            subprocess.run(["mount", "-t", "squashfs", "-o", "loop,ro,nosuid,nodev", str(image), str(CORE_MOUNT)], check=True)
    attached = subprocess.check_output(["losetup", "-n", "-O", "NAME", "-j", str(image)], text=True).split()
    fs = subprocess.check_output(["findmnt", "-n", "-o", "FSTYPE", "-T", str(image)], text=True).strip()
    if fs != expected_fs or mount_source(CORE_MOUNT) not in attached:
        raise ValueError(f"Could not confirm the {expected_fs} image behind {CORE_MOUNT}")
    if not os.statvfs(CORE_MOUNT).f_flag & os.ST_RDONLY:
        raise ValueError(f"Compiler mount is not read-only: {CORE_MOUNT}")
    print(f"Compiler backing {expected_fs}: {image}; SHA256 {CORE_SHA}", flush=True)
    binary = CORE_MOUNT / "toolchain/bin/lean"
    version = subprocess.check_output([str(binary), "--version"], text=True).strip()
    if "version 4.33.1," not in version or "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
        raise ValueError(f"Unexpected compiler: {version}")
    print(version, flush=True)


def remount(ext4_image=None):
    if os.geteuid() != 0:
        raise PermissionError("WSL root is required to remount kernel loop filesystems")
    if mount_source(Path("/mnt/hilbert-polya-40e56-fuse-fast")):
        raise RuntimeError("The separate FUSE view is still mounted; this script does not stop its consumers")
    core_mount(ext4_image)
    mount_layers(reuse_sealed=True)

    package = json.loads((SUPPORT / "verified.json").read_text())
    packages = SUPPORT / "packages"
    if (package["support"]["original"] != REVISION
            or package["support"] != json.loads((packages / "support.json").read_text())
            or not (packages / "Mathlib.olean").is_file()
            or (SUPPORT / "toolchain").resolve() != (CORE_MOUNT / "toolchain").resolve()):
        raise ValueError("The verified plain Mathlib tree or native compiler link has changed")
    seal = TARGET / "verified.json"
    small = json.loads(seal.read_text())
    if (small["original"] != REVISION or small["manifest_sha256"] != MANIFEST_SHA
            or small["objects"] != MODULE_COUNT or small["max_bytes"] != MAX_BYTES
            or Path(small["root"]) != TARGET / "lib"):
        raise ValueError("Incorrect saved small-object receipt")
    lib = TARGET / "lib"
    published = read_manifest(CACHE / "olean-manifest.sha256", True)
    names = sorted(str((Path(parent) / f).relative_to(lib)) for parent, _, files in os.walk(lib) for f in files)
    digest = hashlib.sha256()
    sealed_at = seal.stat().st_mtime_ns
    for name in names:
        path = lib / name
        key = published[PREFIX + name]
        info = path.lstat()
        if path.is_symlink() or not path.is_file() or info.st_size > MAX_BYTES or info.st_mode & 0o222:
            raise ValueError(f"Small-object path or metadata changed: {name}")
        if max(info.st_mtime_ns, info.st_ctime_ns) > sealed_at:
            with path.open("rb") as stream:
                if hashlib.file_digest(stream, "sha256").digest() != key:
                    raise ValueError(f"Updated small object differs from the frozen release: {name}")
        digest.update(f"{key.hex()}  {name}\n".encode())
    if len(names) != MODULE_COUNT or digest.hexdigest() != small["selection_sha256"]:
        raise ValueError("The selected original names no longer match the sealed 64 KiB fast path")
    complete = {**small, **verified_overlay(lib, set(names), published)}
    durable_json(SUPPORT / "originals-fast.json", complete)
    print(f"HP_NATIVE_SUPPORT={SUPPORT}\nHP_NATIVE_LEAN={SUPPORT}/toolchain/bin/lean\n"
          f"original-lib=/hp\ncomplete-root={complete['combined_root']}\n"
          f"{complete['complete_objects']} modules, no userspace SquashFS readers started", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--hold", action="store_true", help="Keep the WSL session alive after remount")
    parser.add_argument("--plan", action="store_true", help="Check persisted receipts and file sizes without mounting")
    parser.add_argument("--ext4-core-image", type=Path, metavar="FILE",
                        help="Use an existing hash-checked native ext4 compiler image instead of the default tmpfs copy")
    options = parser.parse_args()
    if options.plan:
        complete = json.loads((RECEIPTS / "complete.json").read_text())
        ready = json.loads((RECEIPTS / "objects-ready.json").read_text())
        if complete["layers"] != ready["layers"] or complete["objects"] != MODULES:
            raise ValueError("Receipt mismatch")
        for record in complete["layers"]:
            path = BACKING / record["image"]
            if path.is_symlink() or path.stat().st_size != record["image_bytes"]:
                raise ValueError(f"Unexpected stored shard: {path}")
        if CORE.with_suffix(".sha256").read_text().strip() != CORE_SHA:
            raise ValueError("Unexpected stored native compiler receipt")
        print(f"Remount plan: {len(complete['layers'])} kernel SquashFS shards, {CORE.stat().st_size} "
              f"byte compiler in {options.ext4_core_image or RAM_CORE}, {SUPPORT / 'packages'} plain packages, "
              f"{TARGET / 'lib'} plain originals")
    else:
        remount(options.ext4_core_image)
        if options.hold:
            while True:
                time.sleep(60)

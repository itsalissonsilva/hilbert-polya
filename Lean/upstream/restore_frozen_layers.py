"""Restore pinned arithmetic .oleans in resumable read-only SquashFS layers."""

import argparse
from contextlib import ExitStack
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import time

from frozen_olean_image import ARCHIVE_SHA, ARCHIVE_SIZE, MANIFEST_SHA, MODULES, MIB, PREFIX, HashReader, read_manifest

ROOT = Path(__file__).resolve().parents[1]
CACHE = ROOT / ".lake/frozen-cache"
RECEIPTS = CACHE / "layers"
BACKING = Path("/var/tmp/hilbert-polya-40e56-objects-v1")
PART_MEMBERS = 8192
LATE_START = 20
WSL = ["wsl.exe", "-d", "Ubuntu-24.04", "--cd", str(ROOT), "--exec"]
DIST_SCRIPT = "upstream/restore_frozen_layers.py"


def encode_index(index):
    checksum = hashlib.sha256()
    for name, size in sorted(index.items()):
        checksum.update(f"{name}\0{size}\n".encode())
    return checksum.hexdigest()


def durable_json(path, contents):
    temp = path.with_suffix(".tmp")
    with temp.open("w", encoding="utf-8") as stream:
        json.dump(contents, stream, sort_keys=True)
        stream.write("\n")
        stream.flush()
        os.fsync(stream.fileno())
    os.replace(temp, path)


def inspect_image(image):
    listing = subprocess.check_output(["unsquashfs", "-lln", str(image)], text=True)
    index = {}
    for line in listing.splitlines():
        if not line.startswith("-"):
            continue
        _, _, size, _, _, name = line.split(maxsplit=5)
        name = name.removeprefix("squashfs-root/")
        if not name.endswith(".olean") or name in index:
            raise ValueError(f"Unexpected indexed object {name}")
        index[name] = int(size)
    return index


def linux_seal(number, count, index_sha, late=False):
    image = BACKING / f"part-{number:04}.squashfs"
    temporary = image.with_suffix(".late.partial" if late else ".partial")
    source = temporary if temporary.exists() else image
    index = inspect_image(source)
    if len(index) != count or encode_index(index) != index_sha:
        raise ValueError("Packed object names or sizes differ from verified source")
    with source.open("rb") as stream:
        image_sha = hashlib.file_digest(stream, "sha256").hexdigest()
        os.fsync(stream.fileno())
    if source == temporary:
        os.replace(temporary, image)
        fd = os.open(BACKING, os.O_RDONLY)
        try:
            os.fsync(fd)
        finally:
            os.close(fd)
    print(json.dumps({"image": image.name, "image_sha256": image_sha, "image_bytes": image.stat().st_size,
                      "objects": len(index), "object_bytes": sum(index.values()), "index_sha256": index_sha}))


def wait_for_reserved_layer(number):
    """The primary feeder consults this process between layers, including after a restart."""
    import fcntl

    if number < LATE_START or number * PART_MEMBERS >= 2 * MODULES:
        return
    with (BACKING / "late.lock").open("a+b") as lock:
        while not (RECEIPTS / f"part-{number:04}.json").is_file():
            try:
                fcntl.flock(lock.fileno(), fcntl.LOCK_SH | fcntl.LOCK_NB)
                return
            except BlockingIOError:
                time.sleep(2)


def linux_setup():
    BACKING.mkdir(mode=0o700, parents=True, exist_ok=True)
    if BACKING.is_symlink() or BACKING.stat().st_uid != os.getuid():
        raise ValueError(f"Unsafe layer directory: {BACKING}")
    if not Path("/proc/filesystems").read_text().count("squashfs"):
        raise ValueError("Kernel SquashFS unavailable")


def prepare_next_layer(number, late=False):
    linux_setup()
    suffix = ".late.partial" if late else ".partial"
    partial = BACKING / f"part-{number:04}{suffix}"
    if not partial.exists() and not partial.is_symlink():
        return
    if partial.is_symlink() or not partial.is_file() or partial.stat().st_uid != os.getuid():
        raise ValueError(f"Unexpected interrupted layer file: {partial}")
    users = subprocess.run(["fuser", str(partial)], capture_output=True)
    if users.returncode != 1 or users.stdout:
        raise ValueError(f"Interrupted layer still has an active writer: {partial}")
    partial.unlink()


def mount_source(target):
    result = subprocess.run(["findmnt", "-n", "-o", "SOURCE", "--mountpoint", str(target)],
                            text=True, capture_output=True)
    return result.stdout.strip() if result.returncode == 0 else None


def empty_mount_target(target):
    if target.is_symlink() or (target.exists() and not target.is_dir()):
        raise ValueError(f"Unsafe mountpoint {target}")
    target.mkdir(parents=True, exist_ok=True)
    if any(target.iterdir()):
        raise ValueError(f"Unrelated files exist in {target}")


def mount_layers(early=False, reuse_sealed=False):
    import fcntl

    if os.geteuid() != 0:
        raise PermissionError("Mounting read-only proof layers requires WSL root")
    with Path("/run/lock/hilbert-polya-40e56-mount.lock").open("a+b") as guard:
        fcntl.flock(guard.fileno(), fcntl.LOCK_EX)
        mount_held(early, reuse_sealed)


def mount_held(early, reuse_sealed=False):
    primary = Path("/mnt/hilbert-polya-40e56")
    short = Path("/hp")
    label = "hp-frozen-original-40e56"
    ready_file = RECEIPTS / "objects-ready.json"
    if early:
        published = read_manifest(CACHE / "olean-manifest.sha256", True)
        wanted = {name[len(PREFIX):] for name in published if name.endswith(".olean")}
        del published
        layers = []
        print(f"Checking the exact {len(wanted)}-name native namespace against manifest {MANIFEST_SHA}", flush=True)
    else:
        complete = json.loads((RECEIPTS / "complete.json").read_text())
        if (complete["archive_sha256"] != ARCHIVE_SHA or complete["manifest_sha256"] != MANIFEST_SHA
                or complete["source_entries"] != 2*MODULES or complete["objects"] != MODULES):
            raise ValueError("The completed layers receipt differs from the pinned release")
        layers = complete["layers"]
        if reuse_sealed:
            prior = json.loads(ready_file.read_text())
            if (prior["manifest_sha256"] != MANIFEST_SHA or prior["objects"] != MODULES
                    or prior["layers"] != layers):
                raise ValueError("Remount requires matching independent source and verified image receipts")
        if ready_file.is_file() and mount_source(primary) == label and mount_source(short) == label:
            present = json.loads(ready_file.read_text())
            if present["manifest_sha256"] != MANIFEST_SHA or present["layers"] != layers:
                raise ValueError("The complete replay differs from the independently mounted library")
            print(f"The complete transport replay matches the already verified {MODULES}-object mount", flush=True)
            return
    mounts = Path("/mnt/hilbert-polya-40e56-parts")
    if mounts.is_symlink():
        raise ValueError(f"Unsafe mount base {mounts}")
    mounts.mkdir(mode=0o755, exist_ok=True)
    locations = []
    count_parts = (2*MODULES + PART_MEMBERS - 1) // PART_MEMBERS
    for number in range(count_parts):
        receipt_path = RECEIPTS / f"part-{number:04}.json"
        if early:
            while not receipt_path.is_file():
                time.sleep(4)
            layer = json.loads(receipt_path.read_text())
            layers.append(layer)
        else:
            layer = layers[number]
        name = f"part-{number:04}.squashfs"
        image = BACKING / name
        if layer["image"] != name or image.is_symlink() or image.stat().st_size != layer["image_bytes"]:
            raise ValueError(f"Unexpected layer file {image}")
        receipt = json.loads(receipt_path.read_text())
        if receipt != layer:
            raise ValueError(f"Independent receipt differs for {name}")
        # The low-memory remount is for the same locally owned, independently authenticated
        # files after WSL loses its mounts. A layer edited after sealing is always rehashed.
        image_stat = image.stat()
        if not reuse_sealed or max(image_stat.st_mtime_ns, image_stat.st_ctime_ns) > (RECEIPTS / "complete.json").stat().st_mtime_ns:
            with image.open("rb") as stream:
                if hashlib.file_digest(stream, "sha256").hexdigest() != layer["image_sha256"]:
                    raise ValueError(f"Image SHA256 differs for {name}")
        elif encode_index(inspect_image(image)) != layer["index_sha256"]:
            raise ValueError(f"Sealed image inode index differs for {name}")
        if early:
            index = inspect_image(image)
            if (len(index) != layer["objects"] or sum(index.values()) != layer["object_bytes"]
                    or encode_index(index) != layer["index_sha256"]):
                raise ValueError(f"Mounted index differs from the authenticated source for {name}")
            for object_name in index:
                if object_name not in wanted:
                    raise ValueError(f"Unexpected or duplicate source object {object_name}")
                wanted.remove(object_name)
        target = mounts / f"p{number:04}"
        source = mount_source(target)
        if source:
            attached = subprocess.check_output(["losetup", "-n", "-O", "NAME", "-j", str(image)], text=True)
            if source not in attached.split():
                raise ValueError(f"Another filesystem occupies {target}")
        else:
            empty_mount_target(target)
            subprocess.run(["mount", "-t", "squashfs", "-o", "loop,ro,nosuid,nodev,noexec", str(image),
                            str(target)], check=True)
        locations.append(str(target))
        if early:
            print(f"Verified {name}: {layer['objects']} indexed objects, SHA256 {layer['image_sha256']}", flush=True)
    if (len(layers) != count_parts or sum(p["objects"] for p in layers) != MODULES
            or sum(p["source_entries"] for p in layers) != 2*MODULES):
        raise ValueError("Layer totals do not match the release")
    if early and wanted:
        raise ValueError(f"Missing published object {next(iter(wanted))}")
    lower = "lowerdir=" + ":".join(locations)
    for target in [primary, short]:
        source = mount_source(target)
        if source:
            options = subprocess.check_output(["findmnt", "-n", "-o", "OPTIONS", "--mountpoint", str(target)],
                                              text=True).strip().split(",")
            if source != label or lower not in options:
                raise ValueError(f"Another filesystem occupies {target}")
            continue
        empty_mount_target(target)
        if target == primary:
            subprocess.run(["mount", "-t", "overlay", "-o", "ro,nosuid,nodev,noexec," + lower, label,
                            str(primary)], check=True)
        else:
            subprocess.run(["mount", "--bind", str(primary), str(short)], check=True)
    samples = {
        "Development/AutomorphicArithmetic/CharacterBoxes/FieldChi.olean":
        "d69f416d579392c4312185a6712ca983a2ad0172e4409db62c82cfb1c25dd639",
        "Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/"
        "ThresholdArguments/DenseThresholdCases/TopMainZj.olean":
        "f563514cc68e0b3da450670f461354930724fceb30b7f2778b59363414eefb20",
        "BuildAid/D1.olean": "29ccc1b9c997e839c08a1bd7f527ee36d037918d93226b03d3befc62215aec46",
    }
    for name, expected in samples.items():
        with (short / name).open("rb") as stream:
            if hashlib.file_digest(stream, "sha256").hexdigest() != expected:
                raise ValueError(f"Mounted object differs from the source manifest: {name}")
        print(f"{expected}  {short / name}", flush=True)
    print(f"Mounted authenticated original objects at {primary} and {short}", flush=True)
    count = sum(len(files) for directory, children, files in os.walk(primary))
    if count != MODULES:
        raise ValueError(f"Mounted union contains {count} files; expected {MODULES}")
    print(f"Mounted {count} original objects across {len(layers)} verified layers, "
          f"{sum(p['object_bytes'] for p in layers)} raw bytes, "
          f"{sum(p['image_bytes'] for p in layers)} image bytes", flush=True)
    if early:
        durable_json(ready_file, {"manifest_sha256": MANIFEST_SHA, "objects": count, "layers": layers,
                                  "mounted_samples_sha256": samples})


def restore():
    from compression import zstd
    import msvcrt

    archive = CACHE / "oleans.tar.zst"
    if archive.stat().st_size != ARCHIVE_SIZE:
        raise ValueError("Downloaded archive length changed")
    RECEIPTS.mkdir(parents=True, exist_ok=True)
    with (RECEIPTS / "restore.lock").open("a+b") as lock, ExitStack() as stack:
        lock.seek(0)
        msvcrt.locking(lock.fileno(), msvcrt.LK_NBLCK, 1)
        items = read_manifest(CACHE / "olean-manifest.sha256", True)
        subprocess.run([*WSL, "python3", DIST_SCRIPT, "--setup"], check=True)
        print(f"Restoring {len(items)} entries. Manifest {MANIFEST_SHA}. Native backing {BACKING}", flush=True)
        raw = stack.enter_context(archive.open("rb", buffering=8*MIB))
        hashed = HashReader(raw)
        stream = stack.enter_context(zstd.ZstdFile(hashed, "rb"))
        src = stack.enter_context(tarfile.open(fileobj=stream, mode="r|", bufsize=MIB))
        it = iter(src)
        total = 0
        layers = []
        while items:
            number = len(layers)
            path = RECEIPTS / f"part-{number:04}.json"
            prior = json.loads(path.read_text()) if path.is_file() else None
            index = {}
            entries = 0
            with ExitStack() as output:
                pack = None
                dst = None
                if not prior:
                    if shutil.disk_usage(CACHE).free < 1024 * MIB:
                        raise OSError("The host has less than 1 GiB free for the next archive layer")
                    subprocess.run([*WSL, "python3", DIST_SCRIPT, "--prepare", str(number)], check=True)
                    temp = str(BACKING / f"part-{number:04}.partial").replace("\\", "/")
                    pack = output.enter_context(subprocess.Popen([
                        *WSL, "sqfstar", "-no-progress", "-comp", "gzip", "-Xcompression-level", "1",
                        "-b", "1M", "-processors", "6", "-mem", "550M", "-all-root", "-no-xattrs", temp],
                        stdin=subprocess.PIPE, stdout=sys.stdout, stderr=sys.stderr))
                    output.enter_context(pack.stdin)
                    dst = output.enter_context(tarfile.open(fileobj=pack.stdin, mode="w|", bufsize=MIB, copybufsize=MIB))
                while entries < PART_MEMBERS and items:
                    item = next(it)
                    name = item.name.removeprefix("./")
                    if item.isdir() and (name == PREFIX.rstrip("/") or name.startswith(PREFIX)):
                        continue
                    if not item.isfile() or name not in items:
                        raise ValueError(f"Unexpected tar member {name}")
                    expected = items.pop(name)
                    reader = HashReader(src.extractfile(item))
                    if name.endswith(".olean"):
                        rel = name[len(PREFIX):]
                        index[rel] = item.size
                        if dst:
                            entry = tarfile.TarInfo(rel)
                            entry.size, entry.mode = item.size, 0o444
                            dst.addfile(entry, reader)
                    while reader.read(MIB):
                        pass
                    if reader.hash.digest() != expected:
                        raise ValueError(f"Source object digest differs: {name}")
                    entries += 1
                    src.members.clear()
                    if dst:
                        dst.members.clear()
            if pack and pack.returncode:
                raise RuntimeError(f"Compressor exited {pack.returncode}")
            summary = json.loads(subprocess.check_output(
                [*WSL, "python3", DIST_SCRIPT, "--seal", str(number), str(len(index)), encode_index(index)], text=True))
            summary["source_entries"] = entries
            if prior and prior != summary:
                raise ValueError(f"Layer {number} differs from its durable receipt")
            durable_json(path, summary)
            total += entries
            layers.append(summary)
            print(f"Committed layer {number}: {total}/{2*MODULES} source members verified, "
                  f"{summary['objects']} objects, {summary['image_bytes']} packed bytes", flush=True)
        for item in it:
            name = item.name.removeprefix("./")
            if not item.isdir() or (name != PREFIX.rstrip("/") and not name.startswith(PREFIX)):
                raise ValueError(f"Trailing unexpected member {item.name}")
        while stream.read(MIB):
            pass
        while hashed.read(MIB):
            pass
        if hashed.hash.hexdigest() != ARCHIVE_SHA or total != 2*MODULES or sum(i["objects"] for i in layers) != MODULES:
            raise ValueError("Final archive SHA256 or module count does not match the pinned release")
        complete = {"archive_sha256": ARCHIVE_SHA, "manifest_sha256": MANIFEST_SHA,
                    "source_entries": total, "objects": MODULES, "layers": layers}
        durable_json(RECEIPTS / "complete.json", complete)
        print(f"Complete. {MODULES} objects; archive SHA256 {ARCHIVE_SHA}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--setup", action="store_true")
    parser.add_argument("--mount", action="store_true")
    parser.add_argument("--mount-objects-when-ready", action="store_true")
    parser.add_argument("--prepare", type=int)
    parser.add_argument("--prepare-late", type=int)
    parser.add_argument("--seal", nargs=3)
    parser.add_argument("--seal-late", nargs=3)
    args = parser.parse_args()
    if args.setup:
        linux_setup()
    elif args.mount:
        mount_layers()
    elif args.mount_objects_when_ready:
        mount_layers(early=True)
    elif args.prepare is not None:
        prepare_next_layer(args.prepare)
    elif args.prepare_late is not None:
        prepare_next_layer(args.prepare_late, late=True)
    elif args.seal:
        n, c, key = args.seal
        linux_seal(int(n), int(c), key)
        wait_for_reserved_layer(int(n) + 1)
    elif args.seal_late:
        n, c, key = args.seal_late
        linux_seal(int(n), int(c), key, late=True)
    else:
        restore()

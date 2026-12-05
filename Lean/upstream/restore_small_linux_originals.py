"""Extract and verify the smallest pinned original Lean objects, leaving the full images mounted."""

import hashlib
import json
import ctypes
import mmap
import os
from pathlib import Path
import shutil
import stat
import subprocess
import tempfile

from frozen_olean_image import ARCHIVE_SHA, MANIFEST_SHA, MIB, MODULES, PREFIX, read_manifest
from restore_frozen_layers import BACKING, CACHE, RECEIPTS, durable_json, empty_mount_target, encode_index, inspect_image, mount_source


REVISION = "40e56bab026552e089d7afcfeff08d2defb9c005"
MAX_BYTES = 65536
MODULE_COUNT = 49189
HOST_FLOOR = 3*1024**3
TARGET = Path("/var/tmp/hilbert-polya-original-u64k-fb3609ad")
SUPPORT = Path("/var/tmp/hilbert-polya-native-plain-69786070")
COMBINED = Path("/mnt/hilbert-polya-40e56-small-fast")


def free_bytes():
    return shutil.disk_usage("/mnt/c").free


def selected_layers():
    complete = json.loads((RECEIPTS / "complete.json").read_text())
    if (complete["archive_sha256"] != ARCHIVE_SHA or complete["manifest_sha256"] != MANIFEST_SHA
            or complete["objects"] != MODULES):
        raise ValueError("Unrecognized receipt for complete original namespace")
    layers = []
    seen = set()
    for n, receipt in enumerate(complete["layers"]):
        image = BACKING / receipt["image"]
        if image.name != f"part-{n:04}.squashfs" or image.is_symlink() or image.stat().st_size != receipt["image_bytes"]:
            raise ValueError(f"Unexpected image {image}")
        names = inspect_image(image)
        if encode_index(names) != receipt["index_sha256"] or seen.intersection(names):
            raise ValueError(f"Unexpected original namespace for {image}")
        seen.update(names)
        layers.append((image, {p:s for p,s in names.items() if s <= MAX_BYTES}))
    if len(seen) != MODULES or sum(len(part) for _,part in layers) != MODULE_COUNT:
        raise ValueError("Number of selected source modules differs from the measured release")
    return layers


def extract(image, selected, lib, stage):
    missing = [name for name in selected if not (lib/name).exists()]
    if not missing:
        return
    with tempfile.TemporaryDirectory(prefix="extract-",dir=stage) as directory:
        scratch = Path(directory)
        paths = scratch / "paths.txt"
        paths.write_text("".join(name+"\n" for name in sorted(missing)))
        extracted = scratch / "files"
        with subprocess.Popen(["unsquashfs","-no-progress","-processors","2","-no-wildcards",
                               "-extract-file",str(paths),"-d",str(extracted),str(image)],
                              stdout=subprocess.PIPE,stderr=subprocess.STDOUT) as proc:
            while True:
                try:
                    output,_ = proc.communicate(timeout=2)
                    break
                except subprocess.TimeoutExpired:
                    if free_bytes() < HOST_FLOOR + 64*MIB:
                        proc.terminate()
                        raise OSError("Preserving 3 GiB of free physical host space")
            if proc.returncode:
                raise RuntimeError(f"Selective extraction failed: {output.decode(errors='replace')[-700:]}")
        current = {str((Path(parent)/name).relative_to(extracted))
                   for parent,_,files in os.walk(extracted) for name in files}
        if current != set(missing):
            raise ValueError(f"Partial extraction yielded an unexpected file set from {image.name}")
        for name in sorted(missing):
            src,dst = extracted/name,lib/name
            if src.is_symlink() or not src.is_file() or src.stat().st_size != selected[name]:
                raise ValueError(f"Invalid selected file {name}")
            dst.parent.mkdir(parents=True,exist_ok=True)
            src.rename(dst)


def verify(lib, sizes, published):
    manifest = hashlib.sha256()
    raw = extents = 0
    names = sorted(str((Path(parent)/file).relative_to(lib)) for parent,_,files in os.walk(lib) for file in files)
    if names != sorted(sizes) or len(names) != MODULE_COUNT:
        raise ValueError("Published small-object namespace differs from all originals of size <=64 KiB")
    for name in names:
        path=lib/name
        info=path.lstat()
        if not stat.S_ISREG(info.st_mode) or info.st_size != sizes[name] or info.st_mode & 0o222:
            raise ValueError(f"Unexpected file type, size, or permission: {name}")
        with path.open("rb") as f:
            key = hashlib.file_digest(f,"sha256").digest()
        if key != published[PREFIX+name]:
            raise ValueError(f"Restored checksum differs from the pinned release: {name}")
        manifest.update(f"{key.hex()}  {name}\n".encode())
        raw += info.st_size
        extents += info.st_blocks*512
    return {"original":REVISION,"manifest_sha256":MANIFEST_SHA,"archive_sha256":ARCHIVE_SHA,
            "root":str(TARGET/"lib"),"objects":len(names),"max_bytes":MAX_BYTES,
            "object_bytes":raw,"allocated_file_bytes":extents,"selection_sha256":manifest.hexdigest()}


def mapped_origin(path):
    """Identify the actual backing inode mapped by a future Lean reader through OverlayFS."""
    with path.open("rb") as stream, mmap.mmap(stream.fileno(),0,access=mmap.ACCESS_COPY) as region:
        addr = ctypes.addressof(ctypes.c_char.from_buffer(region))
        for line in Path("/proc/self/maps").read_text().splitlines():
            fields=line.split(maxsplit=5)
            low,high=(int(value,16) for value in fields[0].split("-"))
            if low <= addr < high:
                return fields[3],int(fields[4])
    raise RuntimeError(f"Cannot identify mapped backing inode for {path}")


def verified_overlay(lib, selected, published):
    primary=Path("/hp")
    if mount_source(primary) != "hp-frozen-original-40e56":
        raise RuntimeError("The verified original namespace must be mounted first")
    images=json.loads((RECEIPTS/"complete.json").read_text())["layers"]
    base=Path("/mnt/hilbert-polya-40e56-parts")
    lower=[lib]
    for i,record in enumerate(images):
        here=base/f"p{i:04}"
        dev=mount_source(here)
        attached=subprocess.check_output(["losetup","-n","-O","NAME","-j",str(BACKING/record["image"])],text=True).split()
        if not dev or dev not in attached:
            raise RuntimeError(f"Unexpected canonical backing for {here}")
        lower.append(here)
    option = "lowerdir="+":".join(map(str,lower))
    label="hp-frozen-original-40e56-u64k"
    source=mount_source(COMBINED)
    if source:
        opts=subprocess.check_output(["findmnt","-n","-o","OPTIONS","--mountpoint",str(COMBINED)],text=True).strip().split(",")
        if source!=label or option not in opts or "ro" not in opts:
            raise ValueError(f"Another filesystem occupies {COMBINED}")
    else:
        empty_mount_target(COMBINED)
        subprocess.run(["mount","-t","overlay","-o","ro,nosuid,nodev,noexec,"+option,label,str(COMBINED)],check=True)
    expected={name[len(PREFIX):] for name in published if name.endswith(".olean")}
    actual={str((Path(parent)/name).relative_to(COMBINED)) for parent,_,files in os.walk(COMBINED) for name in files}
    if actual!=expected or len(actual)!=MODULES:
        raise RuntimeError("Accelerated overlay has an incomplete or extra original module")
    namespace="Development/"
    hit=min(name for name in selected if name.startswith(namespace))
    fallback=min(name for name in actual if name.startswith(namespace) and name not in selected)
    controls={}
    for key,name,origin in [("fast",hit,lib),("fallback",fallback,primary)]:
        via=mapped_origin(COMBINED/name)
        direct=mapped_origin(origin/name)
        if via!=direct or (key=="fast" and via==mapped_origin(primary/name)):
            raise RuntimeError(f"Unexpected physical backing for {key} {name}: {via} versus {direct}")
        with (COMBINED/name).open("rb") as f:
            digest=hashlib.file_digest(f,"sha256").hexdigest()
        if digest!=published[PREFIX+name].hex():
            raise ValueError(f"Overlay sample does not match frozen manifest: {name}")
        controls[key]={"name":name,"sha256":digest,"device":via[0],"inode":via[1]}
    return {"combined_root":str(COMBINED),"complete_objects":len(actual),"overlay_controls":controls}


def main():
    if os.geteuid() != 0:
        raise PermissionError("Use WSL root to publish the receipt by the root-owned native support")
    support_meta = json.loads((SUPPORT/"verified.json").read_text())
    if support_meta["support"]["original"] != REVISION:
        raise ValueError("Native support revision mismatch")
    fstype = subprocess.check_output(["findmnt","-n","-o","FSTYPE","-T",str(TARGET.parent)],text=True)
    if fstype.strip() != "ext4":
        raise ValueError("Small originals require a native ext4 target")
    published = read_manifest(CACHE/"olean-manifest.sha256",True)
    layers = selected_layers()
    sizes = {name:size for _,subset in layers for name,size in subset.items()}
    if any(PREFIX+name not in published for name in sizes):
        raise ValueError("A selected file is absent from the published frozen manifest")
    stage = TARGET.with_name(TARGET.name+".partial")
    if TARGET.is_symlink() or stage.is_symlink():
        raise ValueError("Unexpected native target symlink")
    if not TARGET.exists():
        marker = stage/"selection.json"
        identity = {"original":REVISION,"manifest_sha256":MANIFEST_SHA,"max_bytes":MAX_BYTES}
        if not stage.exists():
            stage.mkdir(mode=0o755)
            durable_json(marker,identity)
        elif not marker.is_file() or json.loads(marker.read_text()) != identity or stage.stat().st_uid:
            raise ValueError("Unrecognized staging directory")
        lib = stage/"lib"
        lib.mkdir(mode=0o755,exist_ok=True)
        need = sum((size+4095)//4096*4096 for name,size in sizes.items() if not (lib/name).exists())
        if free_bytes() < HOST_FLOOR+need+128*MIB:
            raise OSError(f"Insufficient host space for remaining {need} file-data bytes and a 3 GiB margin")
        print(f"Restoring all {len(sizes)} objects <= {MAX_BYTES} bytes, {need} data-block bytes left, "
              f"host free {free_bytes()}, pinned manifest {MANIFEST_SHA}",flush=True)
        for image,subset in layers:
            if free_bytes() < HOST_FLOOR+64*MIB:
                raise OSError("Preserving 3 GiB physical host headroom")
            extract(image,subset,lib,stage)
            print(f"{image.name}: {len(subset)} selected",flush=True)
        result=verify(lib,sizes,published)
        durable_json(stage/"verified.json",result)
        stage.rename(TARGET)
    else:
        result=verify(TARGET/"lib",sizes,published)
        if json.loads((TARGET/"verified.json").read_text()) != result:
            raise ValueError("Existing small-object receipt differs from the verified contents")
    result.update(verified_overlay(TARGET/"lib",sizes,published))
    receipt=SUPPORT/"originals-fast.json"
    if receipt.exists():
        previous=json.loads(receipt.read_text())
        # Loop device numbers can change when the same images are remounted after a reboot.
        for key in ("original","manifest_sha256","archive_sha256","root","objects","max_bytes",
                    "selection_sha256","combined_root","complete_objects"):
            if previous.get(key)!=result[key]:
                raise ValueError("An unrelated fast-originals receipt already exists")
    durable_json(receipt,result)
    print(f"Verified pinned originals: {json.dumps(result,sort_keys=True)}",flush=True)
    print(f"Published {receipt}; remaining physical host bytes {free_bytes()}",flush=True)


if __name__=="__main__":
    main()

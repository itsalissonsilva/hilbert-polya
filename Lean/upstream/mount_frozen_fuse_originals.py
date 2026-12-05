"""Serve existing verified original images read-only with independent per-connection page caches."""
import hashlib
import json
import mmap
import os
from pathlib import Path
import shutil
import subprocess
import time

from frozen_olean_image import ARCHIVE_SHA, MANIFEST_SHA, MODULES, PREFIX, read_manifest
from restore_frozen_layers import BACKING, CACHE, RECEIPTS, durable_json, empty_mount_target, encode_index, inspect_image, mount_source
from restore_small_linux_originals import MAX_BYTES, MODULE_COUNT, REVISION, SUPPORT, mapped_origin


HERE=Path("/var/tmp/hilbert-polya-native-fuse-69786070")
PARTS=Path("/mnt/hilbert-polya-40e56-fuse-parts")
ROOT=Path("/mnt/hilbert-polya-40e56-fuse-fast")
PKG=Path("/var/tmp/hp-local-squashfuse-0.5.0-2build1")
HASHES={"squashfuse":"5c423daf90b9821c9dcc214ea9fcf130e5727040d5de7bb728493dc6e4ea7a70",
        "libsquashfuse0":"19594e096e5772165df1ecb4382f63c1b267cf14703c15ee02011b503d0715b3"}


def binary():
    package_meta=json.loads((PKG/"verified.json").read_text())
    if package_meta["index_sha256"]!="687ffc969e7700137677b9cfe2f614ee2d638052a91a7c9bf31f3f6a3040a99a":
        raise ValueError("Unexpected source package index")
    safe=HERE/"reader"
    safe.mkdir(mode=0o755,exist_ok=True)
    for name,expected in HASHES.items():
        if package_meta["packages"][name]["SHA256"]!=expected:
            raise ValueError("Unexpected local binary package")
        fname=f"{name}_0.5.0-2build1_amd64.deb"
        deb=safe/fname
        data=(PKG/fname).read_bytes()
        if hashlib.sha256(data).hexdigest()!=expected:
            raise ValueError(f"Package checksum mismatch: {name}")
        deb.write_bytes(data)
        subprocess.run(["dpkg-deb","-x",str(deb),str(safe/"root")],check=True)
    return safe/"root/usr/bin/squashfuse_ll"


def start_layer(exe,image,mp):
    before={p.name for p in Path("/sys/class/bdi").iterdir()}
    if mount_source(mp):
        raise ValueError(f"A pre-existing mount occupies {mp}")
    empty_mount_target(mp)
    proc=subprocess.Popen([str(exe),"-f","-s","-o","ro,nosuid,nodev,noexec,allow_other",str(image),str(mp)],
                          stdout=subprocess.DEVNULL)
    try:
        for _ in range(200):
            if proc.poll() is not None:
                raise RuntimeError(f"Reader exited for {image}")
            if os.path.ismount(mp):
                break
            time.sleep(.05)
        if not os.path.ismount(mp) or not os.statvfs(mp).f_flag & os.ST_RDONLY:
            raise RuntimeError(f"Missing read-only FUSE mount {mp}")
        device=f"{os.major(mp.stat().st_dev)}:{os.minor(mp.stat().st_dev)}"
        if device in before or sum(l.split()[2]==device for l in Path("/proc/self/mountinfo").read_text().splitlines())!=1:
            raise RuntimeError("This FUSE connection does not have an exclusive newly allocated backing device")
        ra=Path("/sys/class/bdi")/device/"read_ahead_kb"
        previous=ra.read_text().strip()
        ra.write_text("0\n")
        if ra.read_text().strip()!="0":
            raise OSError(f"Dedicated reader failed to accept zero read-ahead {device}")
        print(f"{mp.name} {device} isolated read_ahead_kb {previous} -> 0",flush=True)
        return proc,device
    except BaseException:
        if os.path.ismount(mp):
            subprocess.run(["umount",str(mp)],check=True)
        if proc.poll() is None:proc.terminate()
        proc.wait()
        raise


def materialize():
    if os.geteuid()!=0 or mount_source("/hp")!="hp-frozen-original-40e56":
        raise RuntimeError("Requires native root and restored verified original namespace")
    for dest in (HERE,PARTS):
        if dest.is_symlink() or (dest.exists() and (dest.stat().st_uid!=0 or dest.stat().st_mode & 0o022)):
            raise ValueError(f"Unexpected native destination {dest}")
        dest.mkdir(mode=0o755,exist_ok=True)
    if mount_source(ROOT):
        raise ValueError(f"A complete filesystem already occupies {ROOT}")
    small=json.loads((SUPPORT/"originals-fast.json").read_text())
    if (small["original"]!=REVISION or small["manifest_sha256"]!=MANIFEST_SHA or small["objects"]!=MODULE_COUNT
            or small["max_bytes"]!=MAX_BYTES or small["complete_objects"]!=MODULES):
        raise ValueError("Incorrect plain small-object root")
    fast=Path(small["root"])
    support=json.loads((SUPPORT/"verified.json").read_text())
    if support["support"]["original"]!=REVISION:
        raise ValueError("Incorrect plain package root")
    completed=json.loads((RECEIPTS/"complete.json").read_text())
    if completed["archive_sha256"]!=ARCHIVE_SHA or completed["manifest_sha256"]!=MANIFEST_SHA or completed["objects"]!=MODULES:
        raise ValueError("Incorrect frozen archive receipt")
    published=read_manifest(CACHE/"olean-manifest.sha256",True)
    exe=binary()
    live=[]
    mounted=False
    ready=False
    files={}
    try:
        for n,part in enumerate(completed["layers"]):
            image=BACKING/f"part-{n:04}.squashfs"
            if part["image"]!=image.name or image.is_symlink() or image.stat().st_size!=part["image_bytes"]:
                raise ValueError(f"Unexpected existing capsule {image}")
            canonical=Path("/mnt/hilbert-polya-40e56-parts")/f"p{n:04}"
            loop=mount_source(canonical)
            if not loop or loop not in subprocess.check_output(["losetup","-n","-O","NAME","-j",str(image)],text=True).split():
                raise ValueError(f"The canonical mount does not use {image}")
            index=inspect_image(image)
            if encode_index(index)!=part["index_sha256"] or len(index)!=part["objects"]:
                raise ValueError(f"Invalid source member index {image}")
            mp=PARTS/f"p{n:04}"
            proc,dev=start_layer(exe,image,mp)
            live.append((mp,proc,dev))
            files[mp]=min(name for name,size in index.items() if size>MAX_BYTES)
        empty_mount_target(ROOT)
        lowers="lowerdir="+":".join(map(str,[fast,*[row[0] for row in live]]))
        subprocess.run(["mount","-t","overlay","-o","ro,nosuid,nodev,noexec,"+lowers,
                        "hp-frozen-original-40e56-fuse",str(ROOT)],check=True)
        mounted=True
        if not os.statvfs(ROOT).f_flag & os.ST_RDONLY:
            raise RuntimeError("Combined mount is not read-only")
        expected={name[len(PREFIX):] for name in published if name.endswith(".olean")}
        actual={str((Path(parent)/name).relative_to(ROOT)) for parent,_,leaves in os.walk(ROOT) for name in leaves}
        if len(actual)!=MODULES or actual!=expected:
            raise RuntimeError("Combined view differs from the complete pinned module set")
        control={}
        hit=small["overlay_controls"]["fast"]["name"]
        for source,name in [(fast,hit),*files.items()]:
            origin=mapped_origin(ROOT/name)
            if origin!=mapped_origin(source/name):
                raise RuntimeError(f"Wrong physical file origin for {name}")
            with (ROOT/name).open("rb") as stream:
                sha=hashlib.file_digest(stream,"sha256").hexdigest()
            if sha!=published[PREFIX+name].hex():
                raise ValueError(f"Frozen original checksum mismatch across FUSE overlay: {name}")
            control[source.name]={"name":name,"sha256":sha,"device":origin[0],"inode":origin[1]}
        # Check the actual user's ability to map both plain and fallback files through the final view.
        name=files[live[0][0]]
        subprocess.run(["runuser","-u","lenovo","--","python3","-c",
            "import mmap,sys; fs=[open(s,'rb') for s in sys.argv[1:]]; ms=[mmap.mmap(f.fileno(),0,access=mmap.ACCESS_COPY) for f in fs]; assert all(m[:5]==b'olean' for m in ms)",
            str(ROOT/hit),str(ROOT/name)],check=True)
        for entry in ("toolchain","packages"):
            link=HERE/entry
            if link.is_symlink():
                if link.resolve()!=(SUPPORT/entry).resolve():raise ValueError(f"Unexpected existing link {link}")
            elif link.exists():raise ValueError(f"Unexpected existing path {link}")
            else:link.symlink_to((SUPPORT/entry).resolve(),target_is_directory=True)
        durable_json(HERE/"verified.json",support)
        receipt={**small,"combined_root":str(ROOT),"complete_objects":len(actual),"backend":"squashfuse_ll 0.5.0",
                 "overlay_controls":{"fast":control[fast.name],"fallback":control[live[0][0].name]},
                 "read_ahead_kb":0,"source_layers":len(live),"sampled_sources":control}
        devices={}
        for mp,proc,dev in live:
            flag=(Path("/sys/class/bdi")/dev/"read_ahead_kb").read_text().strip()
            if proc.poll() is not None or flag!="0":raise ValueError(f"Unavailable or nonzero read-ahead mount: {mp}")
            devices[mp.name]={"bdi":dev,"reader_pid":proc.pid}
        receipt["reader_devices"]=devices
        durable_json(HERE/"originals-fast.json",receipt)
        rss_kb=sum(int(next(l.split()[1] for l in Path(f"/proc/{p.pid}/status").read_text().splitlines() if l.startswith("VmRSS:"))) for _,p,_ in live)
        print(f"Verified HP_NATIVE_SUPPORT={HERE}; complete original namespace {ROOT}; {len(actual)} objects; "
              f"{len(live)} dedicated read-only zero-readahead connections; {len(control)} source byte controls; "
              f"total reader RSS {rss_kb} KiB",flush=True)
        ready=True
        while True:
            for mp,proc,_ in live:
                if proc.poll() is not None:raise RuntimeError(f"Published reader exited: {mp}: {proc.returncode}")
            time.sleep(10)
    finally:
        # A published mount can be in use by an unrelated proof run; only roll back an unpublished attempt.
        if not ready:
            if mounted:subprocess.run(["umount",str(ROOT)],check=True)
            for mp,proc,_ in reversed(live):
                subprocess.run(["umount",str(mp)],check=True)
                if proc.poll() is None:proc.terminate()
                proc.wait()


if __name__=="__main__":
    materialize()

"""Pack the leased late interval of the frozen archive with Windows libarchive."""

import ctypes as c
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import time

from frozen_olean_image import ARCHIVE_SHA, ARCHIVE_SIZE, MIB, MODULES, PREFIX, read_manifest
from restore_frozen_layers import BACKING, CACHE, DIST_SCRIPT, LATE_START, PART_MEMBERS, RECEIPTS, WSL
from restore_frozen_layers import durable_json, encode_index


class NativeTar:
    def __init__(self, path):
        self.dll = c.CDLL(str(Path(os.environ["SystemRoot"]) / "System32/archiveint.dll"))
        self.handle = self.function("archive_read_new", c.c_void_p)()
        if not self.handle:
            raise MemoryError("archive_read_new")
        self.error = self.function("archive_error_string", c.c_char_p, c.c_void_p)
        self.free = self.function("archive_read_free", c.c_int, c.c_void_p)
        self.next = self.function("archive_read_next_header", c.c_int, c.c_void_p, c.POINTER(c.c_void_p))
        self.name = self.function("archive_entry_pathname", c.c_char_p, c.c_void_p)
        self.size = self.function("archive_entry_size", c.c_int64, c.c_void_p)
        self.kind = self.function("archive_entry_filetype", c.c_uint, c.c_void_p)
        self.read = self.function("archive_read_data", c.c_ssize_t, c.c_void_p, c.c_void_p, c.c_size_t)
        self.offset = self.function("archive_filter_bytes", c.c_int64, c.c_void_p, c.c_int)
        self.buffer = c.create_string_buffer(MIB)
        self.view = memoryview(self.buffer).cast("B")
        try:
            for name in ("archive_read_support_filter_zstd", "archive_read_support_format_tar"):
                self.check(self.function(name, c.c_int, c.c_void_p)(self.handle))
            opener = self.function("archive_read_open_filename_w", c.c_int, c.c_void_p, c.c_wchar_p, c.c_size_t)
            self.check(opener(self.handle, str(path), 8*MIB))
        except BaseException:
            self.free(self.handle)
            raise

    def function(self, name, result, *args):
        f = getattr(self.dll, name)
        f.restype, f.argtypes = result, args
        return f

    def check(self, result):
        if result < 0:
            raise OSError(result, self.error(self.handle))
        return result

    def headers(self):
        entry = c.c_void_p()
        while True:
            status = self.check(self.next(self.handle, c.byref(entry)))
            if status == 1:
                return
            yield self.name(entry).decode().removeprefix("./"), self.kind(entry), self.size(entry)

    def copy_verified(self, out, size, expected):
        checksum = hashlib.sha256()
        copied = 0
        while n := self.check(self.read(self.handle, self.buffer, len(self.buffer))):
            block = self.view[:n]
            checksum.update(block)
            if out:
                out.write(block)
            copied += n
        if copied != size or checksum.digest() != expected:
            raise ValueError("Source object length or SHA256 differs from the frozen release")


def pack_tail():
    raw = CACHE / "oleans.tar.zst"
    if raw.stat().st_size != ARCHIVE_SIZE or ARCHIVE_SHA not in (CACHE.parents[1] / "verification/frozen-archive-image.txt").read_text():
        raise ValueError("Missing the prior verification of the pinned compressed transport")
    manifest = read_manifest(CACHE / "olean-manifest.sha256", True)
    moment = time.monotonic()
    lease_file = (BACKING / "late.lock").as_posix()
    # The primary checks this kernel flock between consecutive layers. Closing
    # the Windows feeder releases the lease even if it exits abnormally.
    with subprocess.Popen([*WSL, "flock", "-n", "-x", lease_file, "sh", "-c", "echo LEASED; cat >/dev/null"],
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE) as lease:
        if lease.stdout.readline().strip() != b"LEASED":
            raise RuntimeError("Another late-interval writer is active")
        try:
            print(f"Reserved layers {LATE_START} onward; native header-skip from the pinned archive", flush=True)
            if (RECEIPTS / f"part-{LATE_START-1:04}.json").is_file():
                raise RuntimeError("The primary has already reached the late interval")
            source = NativeTar(raw)
            try:
                entries, writer, index = 0, None, {}
                previous = None
                for name, kind, size in source.headers():
                    if kind == 0o040000 and (name.rstrip("/") == PREFIX.rstrip("/") or name.startswith(PREFIX)):
                        continue
                    if kind != 0o100000 or name not in manifest:
                        raise ValueError(f"Unexpected or repeated published entry {name}")
                    expected = manifest.pop(name)
                    number = entries // PART_MEMBERS
                    entries += 1
                    if time.monotonic() - moment >= 60:
                        print(f"At source entry {entries}, {source.offset(source.handle,-1)} compressed bytes", flush=True)
                        moment = time.monotonic()
                    if number < LATE_START:
                        continue
                    receipt = RECEIPTS / f"part-{number:04}.json"
                    if previous != number:
                        previous, index = number, {}
                        already = receipt.is_file()
                        if not already:
                            if shutil.disk_usage(CACHE).free < 1024*MIB:
                                raise OSError("Less than 1 GiB of physical host storage remains")
                            target = (BACKING / f"part-{number:04}.late.partial").as_posix()
                            subprocess.run([*WSL, "python3", DIST_SCRIPT, "--prepare-late", str(number)], check=True)
                            writer = subprocess.Popen([*WSL, "nice", "-n", "8", "sqfstar", "-no-progress",
                                "-comp", "gzip", "-Xcompression-level", "1", "-b", "1M", "-processors", "3",
                                "-mem", "360M", "-all-root", "-no-xattrs", target], stdin=subprocess.PIPE,
                                bufsize=4*MIB, stdout=subprocess.DEVNULL)
                    if already:
                        continue
                    output = None
                    if name.endswith(".olean"):
                        rel = name[len(PREFIX):]
                        index[rel] = size
                        member = tarfile.TarInfo(rel)
                        member.size, member.mode = size, 0o444
                        writer.stdin.write(member.tobuf(format=tarfile.PAX_FORMAT))
                        output = writer.stdin
                    source.copy_verified(output, size, expected)
                    if output and size % 512:
                        output.write(bytes(512 - size % 512))
                    if entries % PART_MEMBERS == 0 or entries == 2*MODULES:
                        writer.stdin.write(bytes(10240))
                        writer.stdin.close()
                        if writer.wait():
                            raise RuntimeError(f"Failed to compress layer {number}")
                        writer = None
                        summary = json.loads(subprocess.check_output([*WSL, "python3", DIST_SCRIPT, "--seal-late",
                            str(number), str(len(index)), encode_index(index)], text=True))
                        summary["source_entries"] = entries - number*PART_MEMBERS
                        durable_json(receipt, summary)
                        print(f"Committed leased layer {number}, {len(index)} verified objects, "
                              f"{summary['image_bytes']} packed bytes", flush=True)
                if manifest or entries != 2*MODULES:
                    raise ValueError("Archive did not cover the complete, nonduplicated manifest")
            finally:
                if writer is not None and writer.poll() is None:
                    writer.kill()
                    writer.wait()
                source.free(source.handle)
        finally:
            lease.stdin.close()
    print("All reserved late layers sealed", flush=True)


if __name__ == "__main__":
    pack_tail()

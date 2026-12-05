#!/usr/bin/env bash
# Run under Ubuntu-24.04 as root; --hold keeps the WSL distribution awake.
set -euo pipefail
base=$(cd "$(dirname "$0")/.." && pwd)
image=$base/.lake/frozen-cache/original-objects.squashfs
target=/mnt/hilbert-polya-40e56
receipt=$base/.lake/frozen-cache/layers/complete.json
if [[ ${1-} == --wait ]]; then
    until [[ -f "$receipt" || -f "$image" ]]; do sleep 15; done
    shift
fi
if [[ -f "$receipt" ]]; then
    python3 -B "$base/upstream/restore_frozen_layers.py" --mount
    if [[ ${1-} == --hold ]]; then exec sleep infinity; fi
    exit 0
fi
test -f "$image"
mkdir -p "$target"
if mountpoint -q "$target"; then
    source_device=$(findmnt -n -o SOURCE "$target")
    losetup -j "$image" | cut -d : -f 1 | grep -Fxq "$source_device" || {
        echo "A different filesystem already occupies $target" >&2
        exit 1
    }
else
    if [[ -L "$target" || -n $(find "$target" -mindepth 1 -maxdepth 1 -print -quit) ]]; then
        echo "Unrelated contents exist at $target" >&2
        exit 1
    fi
    mount -t squashfs -o loop,ro,nodev,nosuid,noexec "$image" "$target"
fi
findmnt -no TARGET,FSTYPE,OPTIONS "$target"
test -r "$target/BuildAid/D1.olean"
# The longest object name is 236 characters. The Windows 4.33.1 Lean loader
# can address every object through \\wsl$\Ubuntu-24.04\hp (259 chars max).
short=/hp
if mountpoint -q "$short"; then
    [[ $(findmnt -n -o SOURCE "$short") == "$(findmnt -n -o SOURCE "$target")" ]]
else
    if [[ -e "$short" || -L "$short" ]]; then
        if [[ -L "$short" || ! -d "$short" || -n $(find "$short" -mindepth 1 -maxdepth 1 -print -quit) ]]; then
            echo "Unrelated path exists at $short" >&2
            exit 1
        fi
    else
        mkdir "$short"
    fi
    mount --bind "$target" "$short"
fi
findmnt -no TARGET,FSTYPE,OPTIONS "$short"
unsquashfs -lln "$image" | awk '
    /^-/ { files++; bytes += $3; if ($NF !~ /\.olean$/) unexpected++ }
    END {
        printf "Indexed %.0f native Lean objects, %.0f uncompressed bytes\n", files, bytes
        if (files != 175187 || unexpected != 0) exit 1
    }'
if [[ ${1-} == --hold ]]; then exec sleep infinity; fi

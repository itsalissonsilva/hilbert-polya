#!/usr/bin/env bash
# Mount only the workspace's support image. The release's ELF needs an executable mount.
set -euo pipefail
base=$(cd "$(dirname "$0")/.." && pwd)
stage=$base/.lake/frozen-linux-toolchain
target=/mnt/hilbert-polya-lean-support
core_only=false
ram=false
hold=false
for option in "$@"; do
    case $option in
        --core-only) core_only=true ;;
        --ram) ram=true ;;
        --hold) hold=true ;;
        *) echo "Unknown option: $option" >&2; exit 2 ;;
    esac
done
if $ram; then
    target=/mnt/hilbert-polya-lean-native
    ram_dir=/dev/shm/hilbert-polya-lean-support
    install -d -m 755 -o root -g root "$ram_dir"
    files=(native-core.squashfs)
    if ! $core_only; then files+=(native-packages.squashfs); fi
    for file in "${files[@]}"; do
        src=$stage/$file
        dst=$ram_dir/$file
        expected=$(tr -d '\r\n' < "$stage/${file%.squashfs}.sha256")
        if [[ ! -f $dst ]]; then
            size=$(stat -c %s "$src")
            avail=$(awk '/^MemAvailable:/ {print $2*1024}' /proc/meminfo)
            space=$(df --output=avail -B1 "$ram_dir" | tail -1)
            awk -v a="$avail" -v s="$size" -v f="$space" 'BEGIN {exit !(a>s+4000000000 && f>s)}' || {
                echo "Insufficient temporary RAM for $file" >&2; exit 1
            }
            cp -- "$src" "$dst.copying"
            b=$(sha256sum "$dst.copying")
            [[ $expected == ${b%% *} ]]
            chmod 444 "$dst.copying"
            mv -T -- "$dst.copying" "$dst"
            echo "Verified RAM copy of $file: $expected"
        else
            b=$(sha256sum "$dst")
            [[ $expected == ${b%% *} ]]
        fi
    done
    stage=$ram_dir
fi
checked_mount() {
    local image=$1 point=$2 options=$3 dev
    test -f "$image"
    mkdir -p "$point"
    if mountpoint -q "$point"; then
        dev=$(findmnt -n -o SOURCE "$point")
        losetup -j "$image" | cut -d : -f 1 | grep -Fxq "$dev"
    else
        mount -t squashfs -o "$options" "$image" "$point"
    fi
}
checked_mount "$stage/native-core.squashfs" "$target" loop,ro,nodev,nosuid
findmnt -no TARGET,FSTYPE,OPTIONS "$target"
if $core_only; then exit 0; fi
checked_mount "$stage/native-packages.squashfs" "$target/packages" loop,ro,nodev,nosuid,noexec
findmnt -no TARGET,FSTYPE,OPTIONS "$target/packages"
for f in toolchain/bin/lean toolchain/bin/lake toolchain/lib/lean/Init.olean packages/Mathlib.olean packages/support.json; do
    test -r "$target/$f"
done
test -x "$target/toolchain/bin/lean"
mathlib=$base/.lake/upstream-original/.lake/packages/mathlib/.lake/build/lib/lean
for module in Mathlib Mathlib/Analysis/InnerProductSpace/LinearPMap Mathlib/NumberTheory/ArithmeticFunction/VonMangoldt; do
    cmp --silent -- "$mathlib/$module.olean" "$target/packages/$module.olean"
done
cat "$target/packages/support.json"
if $hold; then exec sleep infinity; fi

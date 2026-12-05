#!/usr/bin/env bash
# Regenerate the gc lane's golden WAT from the reference compiler and print the
# unfolded lines that `Silmaril.Wasm.Wax.Full.Compile.Lower.GC.Tests` compares against.
#
# Usage: tests/wax-full/gc/golden.sh path/to/wax-linux-x86_64 path/to/SHA256SUMS
# The binary is the `v0.3.0` release asset of https://github.com/ocsigen/wax (commit
# a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047); its digest is checked against the release's
# SHA256SUMS. The script fails if gc.wat changes.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
wax="$1"; sums="$2"
expected="$(awk '$2 ~ /wax-linux-x86_64$/ {print $1}' "$sums")"
actual="$(sha256sum "$wax" | cut -d' ' -f1)"
[ "$expected" = "$actual" ] || { echo "error: $wax does not match SHA256SUMS" >&2; exit 1; }
tmp="$(mktemp)"
"$wax" "$here/gc.wax" -f wat -o "$tmp"
diff -u "$here/gc.wat" "$tmp"
python3 -I "$here/unfold.py" "$tmp"
rm -f "$tmp"

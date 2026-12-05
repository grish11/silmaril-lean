#!/bin/sh
# Check the handlers-lane fixture against the reference Wax compiler.
#
# Usage: check.sh path/to/wax-linux-x86_64
#
# The binary is the v0.3.0 release asset of https://github.com/ocsigen/wax
# (commit a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047); its SHA-256 is checked.
# 1. handlers.wax must compile (`--validate -f wat --unfold`) to exactly handlers.wat,
#    the text that Silmaril.Wasm.Wax.Full.Compile.Lower.Handlers.Tests compares with.
# 2. Each line of rejects.txt, appended to the type and tag declarations of
#    handlers.wax (its first 12 lines), must be rejected. The Lean tests reject
#    the same bodies.
set -eu
wax=$1
dir=$(dirname "$0")
want=b30db250acb3f50f38e46177120fe43de22a296fd263f8cef61681987dd7c9ed
got=$(sha256sum "$wax" | cut -d' ' -f1)
[ "$got" = "$want" ] || { echo "unexpected wax binary: $got" >&2; exit 1; }
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
"$wax" "$dir/handlers.wax" --validate -f wat --unfold 2>/dev/null > "$tmp/out.wat"
diff -u "$dir/handlers.wat" "$tmp/out.wat"
n=0
while IFS= read -r body; do
  n=$((n + 1))
  { head -n 12 "$dir/handlers.wax"; echo "$body"; } > "$tmp/r.wax"
  if "$wax" "$tmp/r.wax" --validate -f wat > /dev/null 2>&1; then
    echo "reject $n was accepted: $body" >&2
    exit 1
  fi
done < "$dir/rejects.txt"
echo "handlers.wat matches; $n bodies rejected"

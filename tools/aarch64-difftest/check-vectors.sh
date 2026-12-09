#!/usr/bin/env bash
# The recorded AArch64 vectors match their pins (no Docker, nothing is built or run).
#
#   bash tools/aarch64-difftest/check-vectors.sh
#
# 1. data/aarch64/difftest/vectors.native.txt has the sha256 in data/aarch64/difftest/SHA256SUMS
#    and in `rawSha256` of Silmaril/Machine/AArch64/Difftest/Defs.lean (Lake does not rebuild a
#    module when a file it reads with include_str changes; a new pin there forces the rebuild).
# 2. For cases.txt, driver.c and gen.py, the file's header line `# sha256 <file>: <hex>` equals
#    the sha256 of tools/aarch64-difftest/<file>: the vectors were made from these sources.
#
# Prints `ok`, or each failing item and exits 1. Paths are relative to the repository root.
set -euo pipefail
cd "$(dirname "$0")/../.."
vectors=data/aarch64/difftest/vectors.native.txt
defs=Silmaril/Machine/AArch64/Difftest/Defs.lean
sha() {
  if command -v sha256sum >/dev/null 2>&1; then sha256sum "$1"; else shasum -a 256 "$1"; fi |
    cut -d' ' -f1
}
status=0
have=$(sha "$vectors")
if [ "$(cat data/aarch64/difftest/SHA256SUMS)" != "$have  $vectors" ]; then
  echo "error: $vectors does not match data/aarch64/difftest/SHA256SUMS" >&2
  status=1
fi
if ! grep -qx "def rawSha256 : String := \"$have\"" "$defs"; then
  echo "error: $vectors has sha256 $have, which rawSha256 in $defs does not pin" >&2
  status=1
fi
for f in cases.txt driver.c gen.py; do
  pinned=$(sed -n "s/^# sha256 ${f//./\\.}: \([0-9a-f]\{64\}\)\$/\1/p" "$vectors")
  actual=$(sha "tools/aarch64-difftest/$f")
  if [ "$pinned" != "$actual" ]; then
    echo "error: tools/aarch64-difftest/$f has sha256 $actual, $vectors pins '${pinned}'" >&2
    status=1
  fi
done
if [ "$status" -eq 0 ]; then echo ok; fi
exit "$status"

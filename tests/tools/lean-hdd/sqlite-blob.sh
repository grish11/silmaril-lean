#!/usr/bin/env bash
# Run from the repository root with the pinned producer output as argument.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cp -- "${1:?expected path to libsqlite3.so}" "$tmp/libsqlite3.so"
sha=$(jq -er .sha256 tools/hdd-sqlite/pilot.elf.json)
(cd "$tmp" && echo "$sha  libsqlite3.so" | sha256sum -c -)
python3 tools/lean-hdd/lean_hdd.py generate "$tmp/libsqlite3.so" "$tmp/store" \
  --name SqliteS4096 --page-size 4096 --leaf-bytes 32768 --fanout 4
cp tests/tools/lean-hdd/SqliteBlob.lean "$tmp/"
lake build --wfail Silmaril.Machine.HDD.Blob.Thms Silmaril.Prelude.Bytes.Elab.Defs
lake env bash -eu -o pipefail -c '
  cd "$1/store"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  jq -er .source_path Registry.jsonl | while read -r src; do
    lean -DwarningAsError=true -o "${src%.lean}.olean" "$src"
  done
  cd ..
  lean -DwarningAsError=true -DautoImplicit=false ./SqliteBlob.lean
' bash "$tmp"

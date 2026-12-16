#!/usr/bin/env bash
set -euo pipefail
lib=$(realpath "${1:?Supply an x86-64 Linux libsqlite3.so}")
cd "$(dirname "$0")/../../.."
src=tests/formats/header-reflection
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

lake build --wfail +Silmaril.Elf.CAbi.Header.Reflect.Checks \
  +Silmaril.Formats.Sqlite.File.Header.Reflect.Checks
lake env lean -DwarningAsError=true "$src/Axioms.lean"

gcc -m32 -c -x c /dev/null -o "$tmp/rel.o"
python3 - "$tmp/db" <<'PY'
import sqlite3, sys
with sqlite3.connect(sys.argv[1]) as db:
    db.executescript("PRAGMA page_size=65536; CREATE TABLE t(x); PRAGMA user_version=16909060;")
PY

lake env lean -DwarningAsError=true --run "$src/Probe.lean" "$tmp/rel.o" "$lib" "$tmp/db" \
  > "$tmp/headers.c"
for cc in gcc clang; do
  "$cc" -std=c11 -Wall -Werror -fsyntax-only "$tmp/headers.c"
done
echo "Verified ELF32, ELF64 and SQLite file headers and both ELF layouts."

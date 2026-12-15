#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."

scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
amalg=corpus/sqlite/upstream/sqlite-amalgamation-3540100
gcc -O0 -DSQLITE_THREADSAFE=1 -I "$amalg" \
  "$amalg/shell.c" "$amalg/sqlite3.c" -ldl -lm -lpthread -o "$scratch/sqlite3"

lake build --wfail +Silmaril.Formats.Sqlite.Vacuum.Logical.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true tests/formats/sqlite-vacuum/Logical.lean
python3 tests/formats/sqlite-vacuum/logical_replay.py "$scratch/sqlite3"

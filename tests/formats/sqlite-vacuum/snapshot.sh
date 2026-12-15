#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."

scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
shell=${1:-$scratch/sqlite3}
if [[ $# -eq 0 ]]; then
  amalg=corpus/sqlite/upstream/sqlite-amalgamation-3540100
  gcc -O0 -DSQLITE_THREADSAFE=1 -I "$amalg" \
    "$amalg/shell.c" "$amalg/sqlite3.c" -ldl -lm -lpthread -o "$shell"
fi

python3 tests/formats/sqlite-vacuum/snapshot-fixtures.py "$shell" "$scratch"
lake build --wfail +Silmaril.Formats.Sqlite.Vdbe.Snapshot.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true --run tests/formats/sqlite-vacuum/Snapshot.lean "$scratch"
echo "sqlite-vacuum VDBE snapshot regression ok"

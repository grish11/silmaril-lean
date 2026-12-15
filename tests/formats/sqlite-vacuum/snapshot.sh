#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."

target=Silmaril.Formats.Sqlite.Vdbe.Snapshot.Thms
lake build --wfail "+$target"
lake env lean -DautoImplicit=false -DwarningAsError=true --run tests/formats/sqlite-vacuum/Snapshot.lean
echo "sqlite-vacuum VDBE snapshot regression ok"

#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
if (( $# != 1 )) || [[ $1 != --lean && $1 != --pinned ]]; then
  echo "usage: $0 --lean | --pinned" >&2
  exit 2
fi

lake build --wfail +Silmaril.Prelude.{CEnum,CUnion,ByteStruct}.{Thms,Derive} \
  +Silmaril.Prelude.CEnum.Finite.Thms +Silmaril.Formats.Sqlite.File.Header.Reflect.Thms \
  +Silmaril.Prelude.ValueFamily.{Axioms,Index,Algebra.Thms,CStruct.Thms,CStruct.Pair,CStruct.Index,CUnion.Thms,CUnion.Reflect}

src=tests/formats/value-family
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
(
  export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
  for m in ValueFixture ValueImports HeaderValues ValueAudit; do
    lake env lean -DwarningAsError=true -R "$src" -o "$tmp/$m.olean" "$src/$m.lean"
    SILMARIL_REPLAY_MODULE="$m" lake env lean -DwarningAsError=true tools/compiler-explorer/Replay.lean
  done
  if [[ $1 == --pinned ]]; then
    lake env leanchecker --fresh ValueAudit
  fi
)
if [[ $1 == --pinned ]]; then
  lake build --wfail +Silmaril.Prelude.ValueFamily.{IndexAxioms,Algebra.Axioms,CStruct.Axioms,CUnion.Axioms} \
    +Silmaril.Formats.Sqlite.ExtensionABI.CName.Axioms
  tests/formats/c-reflection/check.sh --pinned
fi

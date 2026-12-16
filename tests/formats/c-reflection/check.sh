#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
if (( $# != 1 )) || [[ $1 != --lean && $1 != --pinned ]]; then
  echo "usage: $0 --lean | --pinned" >&2
  exit 2
fi

lake build --wfail +Silmaril.Prelude.{ByteStruct,CUnion,CEnum}.Axioms \
  +Silmaril.Prelude.{ByteStruct.Array.Defs,LayoutTree.Normal.Family,CReflect.Typed,Pointer.Representation} \
  +Silmaril.Prelude.PointerMeta.{Shape,Storage,Pointer,Thms} \
  +Silmaril.Formats.Sqlite.{ABI.Layout.Thms,File.Header.Fields.Defs}

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
src=tests/formats/c-reflection
(
  export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
  for m in ReflectFixture ReflectImports ReflectFormats ReflectAudit; do
    lake env lean -DwarningAsError=true -R "$src" -o "$tmp/$m.olean" "$src/$m.lean"
    SILMARIL_REPLAY_MODULE="$m" lake env lean -DwarningAsError=true tools/compiler-explorer/Replay.lean
  done
  if [[ $1 == --pinned ]]; then
    lake env leanchecker --fresh ReflectAudit
  fi
)

if [[ $1 == --pinned ]]; then
  tests/formats/object-layout/check.sh --pinned
fi

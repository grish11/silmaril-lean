#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
if (( $# != 1 )) || [[ $1 != --quick && $1 != --pinned ]]; then
  echo "usage: $0 --quick | --pinned" >&2
  exit 2
fi

lake build --wfail +Silmaril.Formats.Sqlite.{ABI,ExtensionABI}.Axioms \
  +Silmaril.Prelude.{Layout,LayoutTree,LayoutTree.Normal,LayoutRep,ByteStruct,CLayout,CEnum}.Axioms \
  +Silmaril.Prelude.{CUnion,CUnion.Rep,CUnion.Bridge,LibC,RustLayout}.Axioms \
  +Silmaril.Prelude.Niche.Representation +Silmaril.Prelude.Unicode.Thms

# Keep the consumer and its replay outside the library and Lake's build tree.
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
src=tests/formats/object-layout
(
  export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
  for m in LayoutFixture LayoutImports; do
    lake env lean -DwarningAsError=true -R "$src" -o "$tmp/$m.olean" "$src/$m.lean"
    SILMARIL_REPLAY_MODULE="$m" lake env lean -DwarningAsError=true tools/compiler-explorer/Replay.lean
  done
)

tests/formats/c-layout/check.sh
if [[ $1 == --quick ]]; then
  scripts/check-sqlite-abi.sh
  exit 0
fi

for probe in c-union c-union-rep c-union-bridge rust-layout; do
  "tests/formats/$probe/check.sh"
done
scripts/libc-layout/check.sh
for version in 3.50.4 3.51.3 3.53.0 3.53.4 3.54.1; do
  scripts/check-sqlite-abi.sh --version "$version" --pinned
done
scripts/check-sqlite-extension-abi.sh --pinned

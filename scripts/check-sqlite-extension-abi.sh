#!/usr/bin/env bash
# Regenerate the declarations, then compile assertions emitted from the Lean trees.
set -euo pipefail
cd "$(dirname "$0")/.."

case ${1:-} in
  ""|--pinned) ;;
  *) echo "usage: $0 [--pinned]" >&2; exit 2 ;;
esac

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
args=()
if [[ -n ${SQLITE_ARCHIVES:-} ]]; then args=(--archives "$SQLITE_ARCHIVES"); fi
python3 scripts/sqlite-extension-declarations.py --work "$tmp" "${args[@]}" > "$tmp/Defs.lean"
diff -u Silmaril/Formats/Sqlite/ExtensionABI/Declarations/Defs.lean "$tmp/Defs.lean"
cmp corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.h "$tmp/3540100/sqlite3.h"

lake build --wfail +Silmaril.Formats.Sqlite.ExtensionABI.Axioms
for v in 35103 35300 35304 35401; do
  lake env lean -DwarningAsError=true --stdin > "$tmp/${v}00/slots.c" <<LEAN
module
meta import Silmaril.Formats.Sqlite.ExtensionABI.Checks
open Silmaril.SqliteABI.ExtensionABI
#eval Checks.emit V$v.table V$v.build
LEAN
done

cat > "$tmp/compile.sh" <<'COMPILE'
set -euo pipefail
export LC_ALL=C
flags=(-O2 -g0 -ffile-prefix-map=/build/sqlite=. -DSQLITE_THREADSAFE=1 -MMD -fPIC -Werror -fsyntax-only)
for cc in gcc "$1"; do
  "$cc" --version | sed -n '1p'
  for v in 3510300 3530000 3530400 3540100; do
    (
      cd "$v"
      # sqlite3.h alone must allow completion of its tag and must not declare the typedef.
      "$cc" "${flags[@]}" -x c - <<'HEADER'
#include "sqlite3.h"
_Static_assert(__builtin_types_compatible_p(sqlite3_api_routines, struct sqlite3_api_routines),
               "header tag");
struct sqlite3_api_routines { int probe; };
typedef int sqlite3_loadext_entry;
HEADER
      "$cc" "${flags[@]}" -DPROBE_CDECL=0 slots.c
      "$cc" "${flags[@]}" -DPROBE_CDECL=1 '-DSQLITE_CDECL=__attribute__((ms_abi))' slots.c
      echo "$v: $(grep -c '^_Static_assert' slots.c) assertions passed in both modes"
    )
  done
  # Check every missing field separately so one failure cannot mask another.
  for v in 3510300 3530000 3530400; do
    missing=(incomplete result_str)
    if [[ $v == 3510300 ]]; then missing+=(str_truncate str_free carray_bind carray_bind_v2); fi
    for name in "${missing[@]}"; do
      printf '#include "%s/sqlite3ext.h"\nint x = sizeof(((sqlite3_api_routines *)0)->%s);\n' \
        "$v" "$name" > missing.c
      if "$cc" "${flags[@]}" missing.c 2>missing.log; then
        echo "unexpected $name in $v" >&2
        exit 1
      fi
      grep -E "no member named .?$name" missing.log >/dev/null
    done
  done
done
COMPILE

if [[ ${1:-} == --pinned ]]; then
  docker build --network host --secret id=bootstrap_ca,src=/etc/ssl/certs/ca-certificates.crt \
    -t silmaril-sqlite-abi corpus/sqlite/equivalence/native-compilers
  docker run --network host --rm --user "$(id -u):$(id -g)" -v "$tmp:/build/sqlite" \
    -w /build/sqlite silmaril-sqlite-abi bash compile.sh clang-19
else
  (cd "$tmp" && bash compile.sh clang)
fi

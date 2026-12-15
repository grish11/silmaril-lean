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
for dir in "$tmp"/[0-9]*00; do
  v=$(basename "$dir" 00)
  lake env lean -DwarningAsError=true --stdin > "$dir/slots.c" <<LEAN
module
meta import Silmaril.Formats.Sqlite.ExtensionABI.Checks
open Silmaril.SqliteABI.ExtensionABI
#eval Checks.emit V$v.table V$v.build
LEAN
  # Match every asserted offset, in order, to the entire Clang record.
  sed -nE 's/^_Static_assert\(offsetof\(sqlite3_api_routines, ([a-zA-Z0-9_]+)\).*/\1/p' \
    "$dir/slots.c" > "$dir/asserted"
  diff -u "$dir/present" "$dir/asserted"
done

cat > "$tmp/compile.sh" <<'COMPILE'
set -euo pipefail
export LC_ALL=C
flags=(-O2 -g0 -ffile-prefix-map=/build/sqlite=. -DSQLITE_THREADSAFE=1 -MMD -fPIC -Werror -fsyntax-only)
# Fail closed if compilation succeeds or fails for an unrelated reason.
reject() {
  printf '#include "%s"\n%s\n' "$1" "$2" > negative.c
  if "$cc" "${flags[@]}" negative.c 2>negative.log || ! grep -Eq "$3" negative.log; then
    echo "$cc $v: expected $3" >&2
    cat negative.log >&2
    exit 1
  fi
}
for cc in gcc "$1"; do
  "$cc" --version | sed -n '1p'
  for v in [0-9]*00; do
    (
      cd "$v"
      "$cc" "${flags[@]}" -x c - <<'HEADER'
#include "sqlite3.h"
_Static_assert(__builtin_types_compatible_p(sqlite3_api_routines, struct sqlite3_api_routines),
               "header tag");
struct sqlite3_api_routines { int probe; };
HEADER
      reject sqlite3.h 'int x = sizeof(sqlite3_api_routines);' "incomplete type .*sqlite3_api_routines"
      reject sqlite3.h 'typedef sqlite3_loadext_entry probe;' "unknown type name .*sqlite3_loadext_entry"
      "$cc" "${flags[@]}" -DPROBE_CDECL=0 slots.c
      "$cc" "${flags[@]}" -DPROBE_CDECL=1 '-DSQLITE_CDECL=__attribute__((ms_abi))' slots.c
      while read -r name; do
        reject sqlite3ext.h "int x = sizeof(((sqlite3_api_routines *)0)->$name);" \
          "no member named .?$name([^a-zA-Z0-9_]|$)"
      done < absent
      echo "$v: $(grep -c '^_Static_assert' slots.c) assertions passed in both modes"
      echo "$v: header-only probes and $(wc -l < absent) missing-field probes passed"
    )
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

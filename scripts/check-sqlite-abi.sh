#!/usr/bin/env bash
# Compile Lean's assertions against the two separate SQLite translation units.
set -euo pipefail
cd "$(dirname "$0")/.."
emit() {
  lake env lean -DwarningAsError=true --stdin <<LEAN
module
meta import Silmaril.Formats.Sqlite.ABI.Checks
#eval Silmaril.SqliteABI.Checks.$1
LEAN
}

usage() {
  echo "usage: $0 [--version 3.50.4|3.51.3|3.53.0|3.53.4|3.54.1 | --previous] [--pinned] | --demo" >&2
  exit 2
}

version=3.54.1
case "${1:-}" in
  --version) [[ $# -ge 2 ]] || usage; version=$2; shift 2 ;;
  --previous) version=3.53.0; shift ;;
  --demo)
    [[ $# == 1 ]] || usage
    lake build --wfail +Silmaril.Formats.Sqlite.ABI.Checks
    emit demo
    exit
    ;;
esac
[[ $# == 0 || ( $# == 1 && ${1:-} == --pinned ) ]] || usage

year=2026
case "$version" in
  3.50.4) year=2025; archive=3500400; hash=1d3049dd0f830a025a53105fc79fd2ab9431aea99e137809d064d8ee8356b032 ;;
  3.51.3) archive=3510300; hash=acb1e6f5d832484bf6d32b681e858c38add8b2acdfd42ac5df24b8afb46552b4 ;;
  3.53.0) archive=3530000; hash=bf3733d7c71b3ab0f6fd8a9ea0052ad87fa037d94333e14ce09878ba3492c3b0 ;;
  3.53.4) archive=3530400; hash=1e71ddf93849c6a6ecf58b827c0692073d2dd7ee40196158068f7b29f422e87d ;;
  3.54.1) ;;
  *) usage ;;
esac
echo "Checking SQLite $version"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if [[ $version != 3.54.1 ]]; then
  curl -fsSL "https://sqlite.org/$year/sqlite-amalgamation-$archive.zip" -o "$tmp/source.zip"
  (cd "$tmp"
   echo "$hash  source.zip" | sha256sum -c
   unzip -jq source.zip '*/sqlite3.c' '*/sqlite3.h')
else
  src=corpus/sqlite/upstream/sqlite-amalgamation-3540100
  cp "$src"/sqlite3.{c,h} "$tmp/"
  (cd "$tmp" && sha256sum -c <<'HASHES'
0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52  sqlite3.c
d6c84557261893439b341d2e6c35187ae3ea24fbfd843ad94616f72d89242b8c  sqlite3.h
HASHES
  )
fi

lake build --wfail +Silmaril.Formats.Sqlite.ABI.Axioms
for unit in header internal; do
  ext=h
  internal=false
  if [[ $unit == internal ]]; then ext=c; internal=true; fi
  {
    echo "#include \"sqlite3.$ext\""
    echo '#include <stddef.h>'
    echo '#if !defined(__linux__) || !defined(__x86_64__) || !defined(__LP64__)'
    echo '#error expected x86-64 Linux LP64'
    echo '#endif'
    emit "versionChecks \"$version\" $internal"
  } > "$tmp/$unit.c"
done

# Check the source macros separately from the geometry model.
cat >> "$tmp/internal.c" <<'TAGS'
#if SQLITE_VERSION_NUMBER == 3050004 || SQLITE_VERSION_NUMBER == 3051003
# if P4_INT64 != -13 || P4_INTARRAY != -14
#  error unexpected P4 tags
# endif
#elif SQLITE_VERSION_NUMBER == 3053000 || SQLITE_VERSION_NUMBER == 3053004
# if P4_REAL != -13 || P4_INT64 != -14
#  error unexpected P4 tags
# endif
#elif SQLITE_VERSION_NUMBER == 3054001
# if P4_INTARRAY != -13 || P4_FUNCCTX != -14 || defined(P4_REAL) || defined(P4_INT64)
#  error unexpected P4 tags
# endif
#else
# error unsupported P4 tags
#endif
TAGS

cat > "$tmp/compile.sh" <<'COMPILE'
set -euo pipefail
export SOURCE_DATE_EPOCH=1762128000 LC_ALL=C TZ=UTC
flags=(-O2 -g0 -ffile-prefix-map=/build/sqlite=. -DSQLITE_THREADSAFE=1 -MMD -fPIC)
for cc in gcc "$1"; do
  "$cc" --version | sed -n '1p'
  for unit in header internal; do
    "$cc" "${flags[@]}" -Werror -fsyntax-only "$unit.c"
    echo "$unit: $(grep -c '^_Static_assert' "$unit.c") assertions passed"
  done
  # Check absent members separately. A shared union size cannot detect removed arms.
  absent() {
    local ty=$1 member=$2
    printf '#include "sqlite3.c"\nint probe = sizeof(((%s *)0)->%s);\n' "$ty" "$member" > absent.c
    if "$cc" "${flags[@]}" -fsyntax-only absent.c 2>wrong.log; then
      echo "unexpected $ty.$member" >&2
      exit 1
    fi
    grep -q "$member" wrong.log
    echo "verified absence of $ty.$member"
  }
  case "$2" in
    3.50.4|3.51.3) absent sqlite3_backup zDestDb; absent 'union p4union' pIdx ;;
    3.53.0) absent sqlite3_backup zDestDb ;;
    3.53.4) ;; # All the version-dependent members are present.
    3.54.1) absent 'union p4union' pI64; absent 'union p4union' pReal ;;
  esac
  # This option adds zComment. Require the actual size assertion to fail.
  if "$cc" "${flags[@]}" -DSQLITE_ENABLE_EXPLAIN_COMMENTS -fsyntax-only internal.c 2>wrong.log; then
    echo "unexpected success for non-stock VdbeOp" >&2
    exit 1
  fi
  grep -q 'sizeof VdbeOp' wrong.log
  echo 'rejected non-stock VdbeOp'

  "$cc" "${flags[@]}" -DSQLITE_DEBUG -Werror -fsyntax-only -x c - <<'DEBUG'
#include "sqlite3.c"
_Static_assert(sizeof(Mem) == 72, "debug Mem");
DEBUG

  # Cursor hints change the set of union arms without changing its size.
  cat > hints.c <<'HINTS'
#include "sqlite3.c"
_Static_assert(sizeof(union p4union) == 8, "p4 size");
_Static_assert(__builtin_types_compatible_p(__typeof__(((VdbeOp *)0)->p4.pExpr), Expr *),
               "p4.pExpr type");
HINTS
  "$cc" "${flags[@]}" -DSQLITE_ENABLE_CURSOR_HINTS -Werror -fsyntax-only hints.c
  if "$cc" "${flags[@]}" -fsyntax-only hints.c 2>wrong.log; then
    echo 'unexpected pExpr arm in stock p4union' >&2
    exit 1
  fi
  grep -q 'pExpr' wrong.log
  echo 'verified debug Mem size and cursor-hint-only pExpr arm'
done

# Dump the header alone, without the probe's artificial handle completions.
dump() {
  "$1" "${flags[@]}" -Werror -Xclang -fdump-record-layouts-complete -fsyntax-only -x c "${@:2}"
}
dump "$1" sqlite3.h > header.layouts
dump "$1" sqlite3.c > internal.layouts
dump "$1" -DSQLITE_ENABLE_CURSOR_HINTS sqlite3.c > hints.layouts
COMPILE

if [[ ${1:-} == --pinned ]]; then
  docker build --network host --secret id=bootstrap_ca,src=/etc/ssl/certs/ca-certificates.crt \
    -t silmaril-sqlite-abi corpus/sqlite/equivalence/native-compilers
  docker run --network host --rm -v "$tmp:/build/sqlite" -w /build/sqlite \
    silmaril-sqlite-abi bash compile.sh clang-19 "$version"
else
  (cd "$tmp" && bash compile.sh clang "$version")
fi
python3 scripts/check-sqlite-abi-members.py "$tmp"

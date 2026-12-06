#!/usr/bin/env bash
# Struct literals with stack holes, against wax v0.3.0 (`Elab.GC.structHoles`).
# Usage: tests/wax-full/gc/holes/holes.sh path/to/wax-linux-x86_64 path/to/wax-full-lean
# - holes.wax, holes_desc.wax: both compilers accept; their binaries must be byte-identical.
# - rejects.txt: both must reject.
# - known.txt: the reference accepts and wax-full-lean rejects (the documented gap).
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"; W="$1"; L="$2"; tmp="$(mktemp -d)"; bad=0
for f in holes holes_desc; do
  x=(); lx=(); [ "$f" = holes_desc ] && { x=(-X custom-descriptors); lx=(-X custom-descriptors=on); }
  "$W" "${x[@]}" "$here/$f.wax" -f wasm -o "$tmp/r.wasm"
  "$L" "$here/$f.wax" -f wasm -o "$tmp/c.wasm" "${lx[@]}"
  if cmp -s "$tmp/r.wasm" "$tmp/c.wasm"; then echo "accept $f: identical bytes"; else echo "accept $f: BYTES DIFFER"; bad=1; fi
done
run() { # file verdict-wanted-for-lean
  while IFS='|' read -r name flags src; do
    case "$name" in ''|\#*) continue;; esac
    printf '%b\n' "$src" > "$tmp/$name.wax"
    x=(); lx=(); [ "$flags" = custom-descriptors ] && { x=(-X custom-descriptors); lx=(-X custom-descriptors=on); }
    if "$W" "${x[@]}" "$tmp/$name.wax" -f wat >/dev/null 2>"$tmp/r.err"; then r=accept; else r=reject; fi
    if "$L" "$tmp/$name.wax" -f wat "${lx[@]}" >/dev/null 2>"$tmp/c.err"; then c=accept; else c=reject; fi
    echo "$name: reference $r ($(head -1 "$tmp/r.err" | sed 's/^Error: *//')), lean $c ($(head -1 "$tmp/c.err"))"
    [ "$r" = "$2" ] && [ "$c" = "$3" ] || { echo "  UNEXPECTED"; bad=1; }
  done < "$1"
}
run "$here/rejects.txt" reject reject
run "$here/known.txt" accept reject
rm -rf "$tmp"; exit $bad

#!/usr/bin/env bash
# Cross-boundary struct-hole cases (crossboundary.txt) against wax v0.3.0.
# Usage: tests/wax-full/gc/holes/crossboundary.sh path/to/wax-linux-x86_64 path/to/wax-full-lean
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"; W="$1"; L="$2"
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT
decls='type P = {a: i32, b: i32};\ntype Y = {y: i32, x: i32};\ntype In = {p: i32, q: i32};\ntype InR = {q: i32, p: i32};\ntype O = {i: &In, j: i32};\ntype OJ = {j: i32, i: &In};\ntype OR = {j: i32, i: &InR};\n'
cat_re() { case "$1:$2" in
  before_hole:*) echo "occurs before a hole" ;;
  missing_field:ref) echo "There is no field named" ;; missing_field:lean) echo "missing field" ;;
  field_count:ref) echo "This structure provides" ;; field_count:lean) echo "the struct provides" ;;
  *) echo "^$" ;; esac; }
bad=0
while IFS='|' read -r name ref lean cat src; do
  case "$name" in ''|\#*) continue;; esac
  f="$tmp/$name.wax"; printf '%b%s\n' "$decls" "$src" > "$f"
  if "$W" "$f" -f wasm -o "$tmp/r.wasm" 2>"$tmp/r.err"; then r=accept; else r=reject; fi
  if "$L" "$f" -f wasm -o "$tmp/c.wasm" 2>"$tmp/c.err"; then c=accept; else c=reject; fi
  want_c="$lean"; [ "$lean" = gap ] && want_c=reject
  ok=1; note=""
  [ "$r" = "$ref" ] && [ "$c" = "$want_c" ] || ok=0
  if [ "$r$c" = acceptaccept ]; then cmp -s "$tmp/r.wasm" "$tmp/c.wasm" && note="same bytes" || { note="BYTES DIFFER"; ok=0; }; fi
  if [ "$c" = reject ] && [ "$cat" != - ]; then grep -q "$(cat_re "$cat" lean)" "$tmp/c.err" || ok=0; fi
  if [ "$r" = reject ] && [ "$cat" != - ]; then grep -q "$(cat_re "$cat" ref)" "$tmp/r.err" || ok=0; fi
  # The same position for a before-hole error reported by both.
  if [ "$r$c" = rejectreject ] && [ "$cat" = before_hole ]; then
    rp="$(sed -n 's/.*──➤ *[^:]*:\([0-9]*\):\([0-9]*\).*/\1:\2/p' "$tmp/r.err" | head -1)"
    off="$(sed -n 's/^error: \([0-9]*\)-.*/\1/p' "$tmp/c.err" | head -1)"
    cp="$(python3 -I -c 'import sys; s=open(sys.argv[1],"rb").read()[:int(sys.argv[2])]; print(f"{s.count(10)+1}:{len(s)-(s.rfind(10)+1)+1}")' "$f" "$off")"
    note="at $rp / $cp"; [ "$rp" = "$cp" ] || ok=0
  fi
  echo "$name: reference $r, lean $c${note:+ ($note)}"
  [ $ok = 1 ] || { echo "  UNEXPECTED"; bad=1; }
done < "$here/crossboundary.txt"
exit $bad

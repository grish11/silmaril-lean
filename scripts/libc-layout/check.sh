#!/usr/bin/env bash
# Opt-in Linux amd64 oracle. Only the generated probe enters the container.
set -euo pipefail
cd "$(dirname "$0")/../.."
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT

lake build --wfail +Silmaril.Prelude.LibC.Axioms
for m in Silmaril.Prelude.LibC.{Defs,Thms,Examples,Axioms}; do
  SILMARIL_REPLAY_MODULE="$m" lake env lean -DwarningAsError=true tools/compiler-explorer/Replay.lean
done
lake env lean -DwarningAsError=true --run scripts/libc-layout/Emit.lean "$dir/lean" > "$dir/probe.c"
# Guard against missing fixtures, even when both outputs would agree.
test "$(wc -l < "$dir/lean")" -eq 5174
test "$(grep -c '^_Static_assert' "$dir/probe.c")" -eq 30

docker build --network host --platform linux/amd64 --iidfile "$dir/image" scripts/libc-layout
docker run --rm --network host --platform linux/amd64 --user "$(id -u):$(id -g)" \
  --mount "type=bind,src=$dir,dst=/probe,readonly" "$(cat "$dir/image")" sh -eu -c '
    dpkg-query -W gcc-14 clang-19 libc6-dev
    for cc in gcc-14 clang-19; do
      "$cc" -m64 -std=c11 -Wall -Wextra -Werror /probe/probe.c -o /tmp/probe
      /tmp/probe > /tmp/actual
      diff -u /probe/lean /tmp/actual
      echo "$cc passed 30 type checks and $(wc -l < /tmp/actual) layout comparisons"
    done
  '

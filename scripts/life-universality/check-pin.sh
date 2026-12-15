#!/usr/bin/env bash
# The annotated tag keeps the source commit reachable after its branch is retired.
set -euo pipefail

tag=refs/tags/lean-theory-life-72c23d1-silmaril.1
package=$(jq -ce '[.packages[] | select(.name == "LeanTheory")] |
  if length == 1 then .[0] else error("expected one LeanTheory dependency") end' lake-manifest.json)
url=$(jq -er '.url | strings | select(length > 0)' <<< "$package")
rev=$(jq -er '.rev | strings | select(test("^[0-9a-f]{40}$"))' <<< "$package")
retained=$(git ls-remote --exit-code -- "$url" "$tag^{}")
if [[ "$retained" != "$rev"$'\t'"$tag^{}" ]]; then
  echo "$tag does not retain the manifest's LeanTheory commit $rev" >&2
  exit 1
fi
echo "LeanTheory $rev is retained by $tag."

#!/usr/bin/env bash
set -euo pipefail
sparse=$(realpath "${1:?path to Go sparse-formats.tar}")
echo "3dfc8596ba248ba48e18fc2c635753d033bfe8987d34121cea69a4a3a8e2ef40  $sparse" | sha256sum -c -
star=$(realpath "${2:?path to Go star.tar}")
echo "a178aeda2cd08b0f738b53120ebd9c27767546736e03ca47516c80ceec1d299c  $star" | sha256sum -c -
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
(
  cd "$dir"
  export LC_ALL=C
  unset TAR_OPTIONS
  mkdir dir
  ustar=dir/$(printf 'a%.0s' {1..100})
  pax=$(printf 'b%.0s' {1..120})
  printf data > file
  cp file "$ustar"
  cp file "$pax"
  make_tar() {
    tar -cb 1 --numeric-owner --group=0 --mtime=@0 "$@"
  }
  make_tar --format=v7 --owner=0 --mode=0000 -f v7.tar file
  make_tar --format=ustar --owner=0 --mode=7777 -f ustar.tar "$ustar"
  make_tar --format=gnu --owner=2097410 -f gnu.tar file
  make_tar --format=gnu --owner=0 -f long.tar "$pax"
  cp "$star" star.tar
  cp "$sparse" sparse.tar
  make_tar --format=pax --owner=0 --pax-option=delete=atime,delete=ctime -f pax.tar "$pax"
)
lake env lean -DautoImplicit=false -DwarningAsError=true --run tests/formats/tar/Archives.lean "$dir"

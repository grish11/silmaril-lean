# Starlark character classifier provenance

Go 1.25.14 uses Unicode 15.0.0. The generator enumerates valid Unicode
scalars through `unicode.IsLetter` and `unicode.IsDigit`, groups adjacent
accepted scalars into inclusive intervals, and recursively places each
median interval at the top of its subtree. Lean consumes the checked-in tree.
The generated source SHA-256 is
`50f5eadaa9cca530561fa2daf1453ee2fd5b5a5b0934a869c19ff3e5363a31f3`.
[Pinned Go tables](https://github.com/golang/go/blob/go1.25.14/src/unicode/tables.go) · [Letter implementation](https://github.com/golang/go/blob/go1.25.14/src/unicode/graphic.go) · [Decimal Digit implementation](https://github.com/golang/go/blob/go1.25.14/src/unicode/digit.go) · [Unicode 15.0.0](https://www.unicode.org/versions/Unicode15.0.0/)

Run from the repository root with Go 1.25.14 and the repository Lean
toolchain. Both Go drivers check the exact Go and Unicode versions.
The Go oracle runs the actual bound methods at Starlark-Go revision
`4f4267fb140d1e8b91c9bce55cee2f809e8840dd` and separately checks each
result against its standard-library classifier. The Lean driver checks
the scalar classifier against the corresponding singleton-string scan.
Each output byte records `isalpha` in bit 0, `isdigit` in bit 1, and
`isalnum` in bit 2 for one Unicode scalar in ascending order. Surrogate
code points are skipped.
[Pinned Starlark-Go methods](https://github.com/google/starlark-go/blob/4f4267fb140d1e8b91c9bce55cee2f809e8840dd/starlark/library.go#L1563-L1604)

```bash
set -euo pipefail
starlark_repo=$PWD
starlark_unicode_check=$(mktemp -d)
trap 'rm -rf "$starlark_unicode_check"' EXIT
go run scripts/starlark/unicode/generate.go > "$starlark_unicode_check/Tables.lean"
cmp "$starlark_unicode_check/Tables.lean" \
  Silmaril/Languages/Starlark/Functions/Builtins/StringCharacter/Unicode/Tables.lean
lake build --wfail +Silmaril.Languages.Starlark.Functions.Builtins.StringCharacter.Defs
lake env lean -DautoImplicit=false -DwarningAsError=true --run scripts/starlark/unicode/Classifier.lean \
  "$starlark_unicode_check/lean.bin"
git init -q "$starlark_unicode_check/oracle"
git -C "$starlark_unicode_check/oracle" fetch -q --depth 1 \
  https://github.com/google/starlark-go.git 4f4267fb140d1e8b91c9bce55cee2f809e8840dd
git -C "$starlark_unicode_check/oracle" checkout -q --detach FETCH_HEAD
(
  cd "$starlark_unicode_check/oracle"
  go run "$starlark_repo/scripts/starlark/unicode/oracle.go"
) > "$starlark_unicode_check/go.bin"
test "$(wc -c < "$starlark_unicode_check/go.bin")" -eq 1112064
cmp "$starlark_unicode_check/go.bin" "$starlark_unicode_check/lean.bin"
```

The binary search theorem proves membership in the generated intervals.
The exhaustive experiment checks the correspondence of those intervals
and the bound method results to the pinned Go reference.

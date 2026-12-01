# Local JSONL page source emitter

The emitter uses the [multipart JSONL planner and page schema](multipart-jsonl.md).
It plans the original bytes, slices each group at the planned wire offsets, and
calls the existing JSONL parser with the group's absolute item and byte origins.
It renders the resulting AST constructors as Lean source. Lean checks the page's
byte length, record count and parser equality by reduction.

## Generate a tree

From the repository root, build the shared imports and run the emitter against a
local file. Give the output directory a new name under an existing parent.

```sh
lake build --wfail +Silmaril.Formats.Multipart.Jsonl.Defs +Silmaril.Data.IncludeBytes
output="$(mktemp -d)/generated"
lake env lean -DautoImplicit=false -DwarningAsError=true --run \
  tools/multipart-jsonl/MultipartJsonlEmit.lean \
  examples/multipart-jsonl/source.jsonl "$output" Demo 2 12
```

The last three arguments are a label of 1–64 ASCII letters or digits, a positive
item cap and a positive wire-byte cap. The tool prefixes the label with `Jsonl`.
It uses zero-based page ordinals to name modules, so this invocation writes
`JsonlDemo.Page0` and `JsonlDemo.Page1`, alongside `JsonlDemo.Index`,
`JsonlDemo.Concordance` and `lakefile.toml`. Use distinct labels when importing
several generated trees in one environment.

- **Page modules** export literal wire bytes and reducible `Jsonl.Page` values.
  The wire includes all CR, LF and UTF-8 bytes. The record text spans are absolute
  and exclude LF. The AST constructors preserve exact decimals, UTF-16 units and
  ordered duplicate object members.
- **Index** exports the `silmaril.multipart/1` manifest with the resolved input
  path, byte count, bounds, parser and format identities, and ordered group
  addresses. The optional digest field is empty. Index imports only the manifest
  schema.
- **Concordance** imports the pages and index and reads the original source via
  `include_bytes`. It checks exact byte equality, source length, planned layout,
  page-to-index references and parser convention. The generated Lake config
  tracks the same file as a binary `input_file` in this library's `needs`.

The emitter reads the whole input and validates the plan and every page before
creating the output directory. An oversized row is reported by its zero-based
ordinal and wire length including LF, when present. Content errors report the
item and its absolute half-open text range. An empty file emits an index and
concordance for zero pages. The tool performs local reads and exclusive creation
of the specified output tree. Use a fresh output directory to regenerate after a
change. A file edit causes Lake to check concordance again. Regeneration is a
separate CLI step.

With the same resolved input path, bytes, label and bounds, generated file
contents are identical across output locations. Concordance refers to that
resolved path. Regenerate after moving the input or to bind concordance to a
different file.

## Check generated modules

The generated Lake targets are `Pages` and `Concordance`. The replay builds with
the pinned toolchain and the shared imports already built above. To use the
generated Lake file directly with the same prebuilt imports, link the shared
library outputs into the new workspace. Run these commands from the repository
root with Bash.

```bash
lib="$output/.lake/build/lib/lean"
mkdir -p "$lib"
ln -s "$PWD/.lake/build/lib/lean/Silmaril" "$lib/Silmaril"
IFS=: read -r -a lean_paths <<< "$(lake env printenv LEAN_PATH)"
for path in "${lean_paths[@]}"; do
  [[ -d "$path" && "$path" != "$PWD/.lake/build/lib/lean" ]] || continue
  for entry in "$path"/*; do
    link="$lib/${entry##*/}"
    if [[ -e "$entry" && ! -e "$link" && ! -L "$link" ]]; then
      ln -s "$entry" "$link"
    fi
  done
done
cp lean-toolchain "$output/"
lake -d "$output" build --wfail --no-cache +JsonlDemo.Page0
lake -d "$output" build --wfail --no-cache Pages Concordance
```

In a consumer module, `import JsonlDemo.Page0` is enough to use
`JsonlDemo.Page0.page.tokens`. Use the pinned shared build throughout a replay.
The emitted pages use the path-independent page API, so they can also be imported
in a Lake project with Silmaril as a dependency.

The maintained check and the optional multi-size report run the actual emitter
and compile its outputs in fresh Lake workspaces.

```sh
make multipart-jsonl-check
python3 -I scripts/multipart-jsonl/check-emitter.py --report /tmp/jsonl-emitter.json
```

The report measures 4, 32 and 128 rows with fixed caps of 2 items and 44 wire
bytes. One workspace builds an exact two-record readback through a single page
import. A second builds index alone, then all pages, then concordance. Separate
`#reduce` runs time a selected token lookup and the lookup plus all-page token
counts and source length. Timings are end-to-end wall times, including startup
and imports, using one Lean thread and existing shared dependency artifacts.
The reported bytes are the public `.olean` files of generated modules and the
consumer. On the four-row corpus the check edits one decimal in the binary input
and requires the old exact equality to fail. It then emits from the changed
input, builds again, and checks the new decimal and exact source correspondence.

This first emitter keeps the source and rendered pages in memory. Group limits
bound the wire and items per page. Lean's elaboration cost also depends on each
row's AST, and the full-source checks in concordance grow with total input size.
Concordance uses local, finite recursion and heartbeat budgets. Large corpora
or deep individual values can exceed Lean's budgets even after emission.

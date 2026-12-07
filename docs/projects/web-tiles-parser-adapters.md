# Web Tiles parser adapters

## Stack and dependency pins

This is a clearly marked stacked draft integration branch. It carries the following reviewed
dependency heads as commits so the adapter can be built before those drafts merge.

| dependency | head |
| --- | --- |
| Web Tiles foundation #9458 | `45a971c0c2eb1aeb60c09ce21173e627b9a1d38b` |
| relational parser #9472 | `513ae9c4855f0fcfbd24af71746446fb3e5ef9da` |
| MASL Web Tiles slice #9462 | `86f03285c70328517854177654fc770f47826c9d` |
| MASL duplicate-member follow-up | `86f03285c70328517854177654fc770f47826c9d` |
| bounded HTML #9456 | `94d900815d5cccbd5d7a18ca20d733bcd6c20b3a` |

The MASL head includes its preceding implementation commit `bc9fb54a78982f9d93d97b717c643794a9736670`.
The dependency order is parser, MASL implementation, MASL duplicate-member fix, bounded HTML,
then this adapter. When the dependency PRs merge, rebase this branch onto their merge result,
drop the carried dependency commits, and retain the adapter commits. The existing Web Tiles PR
remains unchanged.

## Adapter boundary

`Silmaril.Formats.WebTiles.Adapters` parses actual MASL bytes with the MASL `parse?` function,
requires its Web Tiles Bundle Mode predicate, and loads every declared resource through
`ResourceLookup`, a caller-supplied `Cid → Option (List UInt8)` function. The result retains the
manifest bytes, validated MASL model, resource path, declared CID and metadata, optional declared
media type, and fetched resource bytes. The validated manifest is a subtype carrying the root
resource invariant.

The lookup is intentionally an acquisition boundary. This draft does not verify CID content,
implement CAR membership, perform AT blob checks, or claim that a fetched byte string came from a
particular transport. Those obligations remain with the caller until the corresponding interfaces
stabilise.

`ResourceMode.preserveRaw` selects raw bytes explicitly. `ResourceMode.parseTyped` selects a
typed parser and exact media type. A selected parser failure returns `TypedResourceError.parseFailed`.
It never silently becomes a raw resource. The HTML adapter uses the bounded HTML parser's
`Document` AST and `text/html` classification. Other AST families can be added through the same
typed parser structure.

## Byte fixtures and checks

`Adapters.Examples` renders a MASL value to bytes, parses those bytes through the raw tile adapter,
loads a declared HTML resource through a caller lookup, checks typed HTML adaptation, and checks
that malformed HTML fails in typed mode. The examples use a syntactically accepted fixture CID and
make no content-addressing claim.

The targeted command in the pinned container is:

```sh
docker run --network host --user root --rm -v /work/repo:/src:ro \
  silmaril-lean-webtiles-check bash -lc \
  'rm -rf /tmp/repo && cp -a /src /tmp/repo && cd /tmp/repo && \
   export HOME=/home/vscode PATH=/home/vscode/.elan/bin:$PATH && \
   lake build --wfail Silmaril.Formats.WebTiles.Adapters.Examples'
```

The adapter definitions and theorem headers are in `Silmaril.Formats.WebTiles.Adapters`. No
concrete JavaScript semantics are imported.

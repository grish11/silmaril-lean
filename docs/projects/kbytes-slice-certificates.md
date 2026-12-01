# Checked KBytes literal certificates

Import `Silmaril.Prelude.Bytes.Literal.Elab` publicly in the producer.

```lean
namespace Demo
kbytes_literal bytes block_size 4 size 18
  chunks [0x04030201, 0x08070605, 0x0c0b0a09, 0x100f0e0d, 0x1211]
  blocks [3, 4] windows [(4, 8), (7, 11)]
end Demo
```

The declaration `Demo.bytes` exports its type and keeps its body inside the producer. The command
emits `Demo.bytes_3`, `Demo.bytes_4`, `Demo.bytes_4_to_8` and `Demo.bytes_7_to_11`, each with a
checked `_eq` theorem. A consumer can use those names directly or resolve a certificate with
`byte_cert% Demo.bytes block 3` or `rw [byte_cert% Demo.bytes window 7 to 11]`. Rewrite uses Lean's
ordinary matching and propagates its errors. Registration adds no `simp` rules. See the two-module
[producer](../../Silmaril/Data/KBytesLiteral/Producer.lean) and
[consumer](../../Silmaril/Data/KBytesLiteral/Tests.lean).

## Coordinates and layout

Windows use checked, zero-based, half-open raw byte offsets `[start, stop)`. A reversed range or
an endpoint past the logical size returns `none`. An empty window at the end succeeds. Block
indices count fixed-width blocks. Their starts are `index * blockSize`, and the last block ends
at the logical byte size if it is short. Byte offsets, block or page indices, and decoded units
are distinct coordinates. See [the byte convention](../conventions/bytes.md#42-bounds-and-checked-slicing-never-silently-clamp).

The literal's dense extent is `[0, bytes.len)`. A short final block carries exactly the remaining
logical bytes. The producer checks the chunk count and rejects packed values with digits past
their logical width. The extent includes no implicit block padding or holes. `Literal.ofKBytes?`
validates a positive block size and all cached lengths. A `Literal` carries those proofs, so each
selection checks its bounds and can use the caches directly. `Literal.window?_spec` gives the
selected bytes, their length and well-formedness.

The producer uses the landed left-balanced `KBytes.ofChunks` layout with binary fanout and up to
64 levels of internal nodes. For a node starting at `start`, the child boundary is
`start + left.len`, and the right child ends at
`start + node.len`. Well-formed caches make these child extents consecutive and exhaustive.
The producer checks the advertised equations against this tree. A leaf-width bound on
exponentiation applies locally to each generated proof. The command materializes only the
requested block and window values, so a long selected window can still have a large result.

A PageLike adapter can apply a format's page-size, alignment and tail checks to a selected block
or window before constructing a page. A page-map adapter can carry an independent mapped extent,
padding or hole policy and translate page addresses to checked logical byte windows. The pilot uses
landed KBytes and leaves those policies to the adapters.

## Registration hook

`Silmaril.SliceCert.Key` uses the fully qualified root and operation names and the canonical, typed
Lean arguments after the root. `SliceCert.register key theoremName` checks for a public theorem
whose equality left side is exactly that application. It rejects duplicate keys. `SliceCert.proof
key` looks up the name in persistent indexed metadata and returns the original theorem term.
Missing or conflicting entries fail with the keyed application in the diagnostic.

A producer that already emits named equations can call the same hook. For example, a future JSON
producer can supply its own operation and the canonical term of its own typed path, with index
and key arguments preserved by the path constructors. Each producer chooses its result type and
equation right side. The pilot supports closed, monomorphic equations with the root as the first
argument. The producer accepts inline numeric chunks. File input and shared declarations for
overlapping large selections are follow-up work.

```sh
lake build --wfail +Silmaril.Data.KBytesLiteral.Tests
```

The target is included in the library's Lean CI through the `Silmaril.Data.+` glob.

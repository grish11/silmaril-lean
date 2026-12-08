module

public import Silmaril.Formats.Compression.Lossless.Thms
public import Silmaril.Formats.Compression.Lossless.Morphism.Thms
public import Silmaril.Formats.Compression.Lossless.Order.Thms
public import Silmaril.Formats.Compression.Lossless.Category.Thms
public import Silmaril.Formats.Compression.Lossless.Lawful.Thms

/-! # Lossless compression: the generic relational foundation

This root only re-exports the format-independent layer in
`Silmaril.Formats.Compression.Lossless`:

- `Defs`/`Thms`: codec extensions (stored bytes related to plain bytes), finite
  codec tables from ids to extensions, their order, joins and meets;
- `Morphism`: table homomorphisms and renamings;
- `Order`: the extension, family and partial-registry lattices, and the
  bottom-fill adjunctions;
- `Category`: the named-family category and its exact (renaming) subcategory;
- `Lawful`: lawful (right-unique) extensions, compatibility, and relational
  validity of encoder and decoder implementations.

It deliberately does not import concrete codecs or format-specific adapters.
`Lossless.Codecs` names the repository's codec relations (DEFLATE, GZIP, LZ4,
Snappy, ZSTD) as extensions and is imported on its own. Parquet, Feather and
HTTP tables live in their own format modules. The existing `Compression.Format`
and per-codec modules stay where they are.
-/

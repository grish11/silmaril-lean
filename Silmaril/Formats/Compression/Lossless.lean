module

public import Silmaril.Formats.Compression.Lossless.Rel.Thms
public import Silmaril.Formats.Compression.Lossless.Thms
public import Silmaril.Formats.Compression.Lossless.Morphism.Thms
public import Silmaril.Formats.Compression.Lossless.Order.Thms
public import Silmaril.Formats.Compression.Lossless.Category.Thms
public import Silmaril.Formats.Compression.Lossless.Lawful.Thms

/-! # Lossless compression: the generic relational foundation

This root only re-exports the format-independent layer in
`Silmaril.Formats.Compression.Lossless`:

- `Rel`: lossless relations `Rel α` from the fixed byte representation `Bytes`
  to a generic plaintext `α`; lawfulness (right uniqueness), compatibility,
  coverage (`Covers`, `EncodableWithin`, `EncodableUpTo`), and their behaviour
  under meets and joins;
- `Defs`/`Thms`: byte codec extensions (`Extension := Rel Bytes`), finite
  codec tables from ids to extensions, their order, joins and meets;
- `Morphism`: table homomorphisms and renamings;
- `Order`: the extension, family and partial-registry lattices, and the
  bottom-fill adjunctions;
- `Category`: the named-family category and its exact (renaming) subcategory;
- `Lawful`: relational validity of encoder and decoder implementations
  (`Run ε I O`, generic in the plaintext), and table lawfulness.

It deliberately does not import concrete codecs or format-specific adapters.
The collection `Lossless.Codecs` (thin adapters to the existing DEFLATE, GZIP,
legacy LZ4, LZ4_RAW, Snappy and scoped one-frame Zstandard wire relations) sits
in the same area, below the Parquet/Feather/HTTP consumers, and is imported on
its own. Parquet, Feather and
HTTP tables live in their own format modules. The existing `Compression.Format`
and per-codec modules stay where they are.
-/

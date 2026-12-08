module

public import Silmaril.Formats.Compression.CodecTable.Lawful.Defs
public import Silmaril.Formats.Compression.ContainerSpec.Defs
public import Silmaril.Formats.Compression.Snappy.Wire.Defs
public import Silmaril.Formats.Compression.Zstd.Format.Defs
public import Silmaril.Formats.Compression.Lz4Hadoop.Defs

/-! The repository's decoder-independent codec relations as `Extension`s.

These are generic compression formats, not tied to any container that uses
them. `Thms.lean` proves which ones are lawful (right-unique) from the existing
source-backed theory, and separately proves relational decoder soundness for
the existing readers.

| Extension | Relation | Lawful |
| --- | --- | --- |
| `identity` | `plain = stored` | yes |
| `deflate` | `DeflateSpec.Stream .strict stored plain []` | yes (`Stream.functional`) |
| `gzipFile` | `ContainerSpec.GzipFile` (RFC 1952 file) | yes (`gzipDecompress_iff`) |
| `lz4Hadoop` | `Lz4Hadoop.Frames` | yes (sizes in the stored frames) |
| `lz4Raw` | `Lz4Raw.Wire` with `Lz4Raw.Denotes` | open: no functional lemma yet |
| `snappy` | `Snappy.Wire.Decodes` | open: reader completeness not proved |
| `zstd` | `Zstd.Format.Decodes` | open: no functional lemma yet | -/

@[expose] public section

namespace Silmaril.Formats.Compression.CodecTable.Codecs

def identity : Extension := fun stored plain => plain = stored

def deflate : Extension := fun stored plain => DeflateSpec.Stream .strict stored plain []

def gzipFile : Extension := fun stored plain => ContainerSpec.GzipFile stored plain

def lz4Raw : Extension := fun stored plain =>
  ∃ block, Lz4Raw.Wire stored block ∧ Lz4Raw.Denotes none [] block plain

def lz4Hadoop : Extension := fun stored plain => Lz4Hadoop.Frames stored plain

def snappy : Extension := fun stored plain => Snappy.Wire.Decodes stored plain

def zstd : Extension := fun stored plain => Zstd.Format.Decodes stored plain

end Silmaril.Formats.Compression.CodecTable.Codecs

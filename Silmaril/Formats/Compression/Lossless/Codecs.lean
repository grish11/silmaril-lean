module

public import Silmaril.Formats.Compression.Lossless.Codecs.Thms

/-! # Concrete lossless codecs

The collection of concrete byte codecs as `Lossless.Extension`s: thin adapters
to the repository's existing independent wire relations (raw DEFLATE, RFC 1952
GZIP files, Hadoop-framed legacy LZ4, LZ4_RAW, raw Snappy, and one-frame
dictionary-free Zstandard), with lawfulness and reader/encoder soundness where
proved. Kept apart from the foundational `Silmaril.Formats.Compression.Lossless`
root so that importing the generic layer pulls in no codec. -/

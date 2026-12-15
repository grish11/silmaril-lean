module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout.Thms
public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Examples
public import Silmaril.Formats.Parquet.DictionaryChunk.V2.Examples
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout.Checks

public section

namespace Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Examples

open WholeFile.Ordered.Codec.V2Plain.Layout (GroupTotals DisjointChunks)
open DictionaryChunk.V2 (ColumnWire Block)

/-- Both original 41-byte chunks are accounted for, separate and read through EOS. -/
theorem strict_layout :
    ∃ f : File limits, f.bytes = source ∧ f.metadata = metadata ∧ f.LocalLayout ∧ f.LayoutRead ∧
      (readAll limits (ToIpc.schema f.fields) source).collect = .ok ⟨f.denote, .eos⟩ :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout.Checks.strict

/-- The stored group total is optional. Touching spans may occur in either
order. Using the first chunk twice violates local separation. -/
theorem group_limits :
    GroupTotals { group true with totalCompressedSize := some 41 } ∧
    ¬ GroupTotals { group true with totalCompressedSize := some 40 } ∧
    ¬ GroupTotals { group true with totalByteSize := 40 } ∧
    DisjointChunks 86 [group true, group false] ∧ ¬ DisjointChunks 86 [group false, group false] :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout.Checks.group_limits

/-- The separate PyArrow prefix carries two optional masks. Dropping RLE
leaves the native slots intact but fails coverage of the actual frames. -/
theorem optional_levels (tail : List UInt8) :
    let m := DictionaryChunk.V2.Examples.column
    ∃ d bs, ColumnWire DictionaryChunk.V2.Examples.limits (DictionaryChunk.V2.Examples.source tail)
      84 ⟨"x", .optional⟩ 8 m ⟨4, 84⟩ d bs ∧
      Layout.extent d bs = 80 ∧ Layout.Accounted m (d.frame :: bs.map Block.frame) ∧
      ¬ (∀ f ∈ d.frame :: bs.map Block.frame, Layout.Advertises [0, 8] f) ∧
      DictionaryChunk.scanColumn DictionaryChunk.V2.Examples.limits (DictionaryChunk.V2.Examples.source tail)
        84 ⟨"x", .optional⟩ 8 { m with encodings := [0, 8] } = .ok DictionaryChunk.V2.Examples.slots :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout.Checks.optional tail

/-- The required chunk needs both page tags, in either order, and
the full 41 bytes. It has no separate level section. -/
theorem column_limits :
    let m := (chunk true).metadata
    Layout.Declared .required 1 { m with encodings := [8, 0] } ∧
    ¬ Layout.Declared .required 1 { m with encodings := [3, 8] } ∧
    ¬ Layout.Declared .required 1 { m with encodings := [0, 3, 5] } ∧
    ¬ Layout.Declared .required 1 { m with totalUncompressedSize := 40 } := by
  simp [Layout.Declared, Layout.Covers, chunk]

end Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Examples

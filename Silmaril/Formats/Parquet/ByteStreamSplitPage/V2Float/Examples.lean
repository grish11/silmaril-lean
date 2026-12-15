module

public import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Float.Thms
public import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Float.ExampleBytes
import Silmaril.Proofs.Formats.Parquet.ByteStreamSplitPage.V2Float.Fixture

public section

namespace Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Float.Examples

open Page.HeaderWire

/-- The original two definition bytes and sixteen lane bytes recover both signed
zeros and two distinct NaN payloads around a null. The suffix is arbitrary. -/
theorem original (tail : List UInt8) :
    let s := source tail false
    ChunkFrames framing s ⟨4, 46⟩ [frame false] ∧ FrameSlots (limits false) .optional s (frame false) slots ∧
    Page.readChunk framing s ⟨4, 46⟩ = .ok [frame false] ∧
    ∃ a, FlatColumn.pageParameters .optional 0 (frame false).value = some a ∧
      ByteStreamSplitPage.decode leaf .float a (limits false) (FlatColumn.frameBody s (frame false)) =
        .ok ⟨.floatBits, slots⟩ :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Float.original tail

/-- The existing optional FLOAT callback reads the original chunk at the bound ordinal. -/
theorem original_column {sn : Snapshot.Checked} (b : FlatColumn.Binding sn ⟨"f", .float, .optional⟩)
    {g : Footer.RowGroup} {c : Footer.ColumnChunk} {tail : List UInt8}
    (src : sn.bytes = source tail false) (group : sn.groupAt 0 = some g)
    (atColumn : g.columns[b.columnOrdinal]? = some c) (arity : b.leaf.numChildren.getD 0 = 0)
    (rows : g.numRows = 5) (descriptor : c.metadata = metadata) (bounds : Footer.ColumnBounds sn.footer.start c) :
    FlatColumn.readColumn b columnLimits MixedBooleanFloat.floatPolicy
      (MixedBooleanFloat.decodeFloat columnLimits) 0 = .ok slots :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Float.original_column b src group atColumn arity rows descriptor bounds

/-- Synthetic padding passes Compact framing, both revised header sizes and
all budgets. The value decoder rejects the extra zero octet. -/
theorem padded (tail : List UInt8) :
    let s := source tail true
    Page.readChunk framing s ⟨4, 47⟩ = .ok [frame true] ∧
    ∃ a, FlatColumn.pageParameters .optional 0 (frame true).value = some a ∧
      ByteStreamSplitPage.decode leaf .float a (limits true) (FlatColumn.frameBody s (frame true)) =
        .error (.scalar .trailingBytes) :=
  Proofs.Formats.Parquet.ByteStreamSplitPage.V2Float.padded tail

end Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Float.Examples

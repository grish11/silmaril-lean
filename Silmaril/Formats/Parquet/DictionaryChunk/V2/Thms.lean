module

public import Silmaril.Formats.Parquet.DictionaryChunk.V2.Defs
public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.Defs
import Silmaril.Proofs.Formats.Parquet.DictionaryChunk.V2

/-! Native admission from codec-0 flat V2 INT32 dictionary bytes. -/

public section

namespace Silmaril.Formats.Parquet.DictionaryChunk.V2

variable {l : Limits} {s : Bytes} {layout : FlatPage.Layout} {d : Dictionary} {b : Block}

/-- The whole width-prefixed suffix gives exactly one in-range ID per present slot. -/
theorem readIndices_wire {entries : Array Int32} (w : b.Wire s layout entries) (fits : b.Fits l) :
    DictionaryIndex.readIndices l.indices (b.slots.filterMap id).length
      (.ofList (b.width :: b.runs)) = .ok b.indices ∧
    b.indices.length = (b.slots.filterMap id).length ∧ ∀ i ∈ b.indices, i < entries.size :=
  Proofs.Formats.Parquet.DictionaryChunk.V2.indices w fits

/-- Page admission and decoding use the same dictionary and preserve the exact mask. -/
theorem decodePage_wire (w : b.Wire s layout d.entries) (fits : b.Fits l) :
    Internal.admitData l layout (some d) b.frame = .ok (b.page layout) ∧
      Internal.decodePage l s (some d) (b.page layout) = .ok b.slots :=
  Proofs.Formats.Parquet.DictionaryChunk.V2.page w fits

variable {footerStart rows : Nat} {field : FlatScan.Field} {column : Footer.ColumnMetadata}
  {span : Footer.Span} {blocks : List Block}

/-- Native framing and admission retain exactly one leading dictionary and the data pages in order. -/
theorem read_wire (w : ColumnWire l s footerStart field rows column span d blocks) :
    DictionaryChunk.read l s footerStart field rows column =
      .ok ⟨span, some d, blocks.map (·.page field.layout)⟩ :=
  Proofs.Formats.Parquet.DictionaryChunk.V2.read w

/-- Only data pages contribute rows. Required presence follows from the raw level masks. -/
theorem scanColumn_wire (w : ColumnWire l s footerStart field rows column span d blocks) :
    DictionaryChunk.scanColumn l s footerStart field rows column = .ok (blocks.flatMap Block.slots) :=
  Proofs.Formats.Parquet.DictionaryChunk.V2.scanColumn w

/-- The opt-in snapshot reader dispatches this column to the dictionary scanner. -/
theorem readColumn_wire {limits : Snapshot.FlatInt32Dictionary.Limits} {chunk : Footer.ColumnChunk}
    (w : ColumnWire limits.dictionary s footerStart field rows chunk.metadata span d blocks) :
    ∃ values, Snapshot.FlatInt32Dictionary.Internal.readColumn limits s footerStart field rows chunk =
      .ok values ∧ values.cells.toList = blocks.flatMap Block.slots :=
  Proofs.Formats.Parquet.DictionaryChunk.V2.readColumn w

end Silmaril.Formats.Parquet.DictionaryChunk.V2

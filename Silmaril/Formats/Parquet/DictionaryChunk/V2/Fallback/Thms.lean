module

public import Silmaril.Formats.Parquet.DictionaryChunk.V2.Fallback.Defs
public import Silmaril.Formats.Parquet.DictionaryChunk.V2.Thms
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Thms
import Silmaril.Proofs.Formats.Parquet.DictionaryChunk.V2.Fallback.Column

public section

namespace Silmaril.Formats.Parquet.DictionaryChunk.V2.Fallback

variable {l : Limits} {s : Bytes} {layout : FlatPage.Layout} {b : PlainBlock}

/-- Nulls consume no word. The body contains only the raw definitions
and four bytes for each present INT32 in order. -/
theorem PlainBlock.Wire.words_length (w : b.Wire s layout) :
    b.words.length = 4 * (b.slots.filterMap id).length :=
  FlatColumn.Expanded.plainInt32_length w.values

/-- PLAIN admission and decoding are independent of the dictionary.
Indexed pages use `V2.decodePage_wire` and `V2.readIndices_wire`. -/
theorem plain_wire (w : b.Wire s layout) (fits : b.Fits l) (dict : Option Dictionary) :
    Internal.admitData l layout dict b.frame = .ok (b.page layout) ∧
    Internal.decodePage l s dict (b.page layout) = .ok b.slots :=
  Proofs.Formats.Parquet.DictionaryChunk.V2.Fallback.plain w fits dict

variable {footerStart rows : Nat} {field : FlatScan.Field} {column : Footer.ColumnMetadata}
  {span : Footer.Span} {d : Dictionary} {blocks : List Data}

/-- The dictionary-only profile embeds with all of its original limits and bytes. -/
theorem of_indexed {bs : List Block} (w : V2.ColumnWire l s footerStart field rows column span d bs) :
    ColumnWire l s footerStart field rows column span d (bs.map Data.indexed) :=
  Proofs.Formats.Parquet.DictionaryChunk.V2.Fallback.of_indexed w

/-- Every original page retains its encoding and position. The chunk has
one dictionary regardless of where PLAIN pages occur. -/
theorem read_wire (w : ColumnWire l s footerStart field rows column span d blocks) :
    DictionaryChunk.read l s footerStart field rows column =
      .ok ⟨span, some d, blocks.map (Data.page field.layout)⟩ :=
  (Proofs.Formats.Parquet.DictionaryChunk.V2.Fallback.read w).1

/-- Each indexed page resolves against the original entries. A PLAIN page
may introduce new values. Both contribute all their slots in wire order. -/
theorem scanColumn_wire (w : ColumnWire l s footerStart field rows column span d blocks) :
    DictionaryChunk.scanColumn l s footerStart field rows column = .ok (blocks.flatMap Data.slots) :=
  (Proofs.Formats.Parquet.DictionaryChunk.V2.Fallback.read w).2

/-- Column dispatch in the opt-in snapshot reader preserves the same slots. -/
theorem readColumn_wire {limits : Snapshot.FlatInt32Dictionary.Limits} {c : Footer.ColumnChunk}
    (w : ColumnWire limits.dictionary s footerStart field rows c.metadata span d blocks) :
    ∃ values, Snapshot.FlatInt32Dictionary.Internal.readColumn limits s footerStart field rows c =
      .ok values ∧ values.cells.toList = blocks.flatMap Data.slots :=
  Proofs.Formats.Parquet.DictionaryChunk.V2.Fallback.readColumn w

end Silmaril.Formats.Parquet.DictionaryChunk.V2.Fallback

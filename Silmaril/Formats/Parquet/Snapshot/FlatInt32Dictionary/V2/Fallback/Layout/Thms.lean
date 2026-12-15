module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Fallback.Layout.Defs
public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Fallback.Thms
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Fallback.Layout.Column
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout.File

public section

namespace Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Fallback

open DictionaryChunk (Dictionary)
open DictionaryChunk.V2.Fallback (ColumnWire Data)
open RecursiveSchema.Repeated.Chunk (storedChunkBytes rawChunkBytes)

namespace Layout

variable {l : DictionaryChunk.Limits} {s : Bytes} {start rows : Nat} {field : FlatScan.Field}
  {m : Footer.ColumnMetadata} {span : Footer.Span} {d : Dictionary} {bs : List Data}

/-- Inclusion of the tags used by the leading dictionary, the actual
data pages and their nonempty raw level sections. -/
theorem covers_iff (w : ColumnWire l s start field rows m span d bs) (codes : List Int) :
    Covers field.layout rows bs codes ↔ ∀ f ∈ d.frame :: bs.map Data.frame, V2.Layout.Advertises codes f :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Fallback.Layout.covers_iff w codes

/-- Both totals include the original page headers. The stored declaration
follows from the span. The expanded declaration needs a separate comparison. -/
theorem sizes (w : ColumnWire l s start field rows m span d bs) :
    let fs := d.frame :: bs.map Data.frame
    storedChunkBytes fs = extent d bs ∧ rawChunkBytes fs = extent d bs ∧
      m.totalCompressedSize = (extent d bs : Int) :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Fallback.Layout.sizes w

theorem declared_iff (w : ColumnWire l s start field rows m span d bs) :
    Declared field.layout rows bs m ↔ V2.Layout.Accounted m (d.frame :: bs.map Data.frame) :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Fallback.Layout.declared_iff w

/-- To establish `File.LocalLayout.columns` at one ordinal it suffices
to check a single independent wire. All others have identical original frames. -/
theorem declared_of_wire (w : ColumnWire l s start field rows m span d bs)
    (h : Declared field.layout rows bs m) :
    ∀ pos e cs, ColumnWire l s start field rows m pos e cs → Declared field.layout rows cs m :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Fallback.Layout.declared_of_wire w h

end Layout

variable {l : Limits} (file : File l)

/-- Exact declarations, group sums and pairwise separation of original
local spans are equivalent to accounting on the reader's ordered frames. -/
theorem File.layout_iff : file.LocalLayout ↔ file.LayoutRead :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout.fallback_layout_iff file

/-- Independent layout checks and budgeted source EOS are separate facts. -/
theorem File.layout_eos (layout : file.LocalLayout) (fits : file.Fits) :
    file.LayoutRead ∧
    readAll l (ToIpc.schema file.fields) file.bytes =
      .ok ⟨ToIpc.schema file.fields, ⟨file.parts.map Silmaril.Relational.AlignedColumns.ofRows, .eos⟩⟩ ∧
    (readAll l (ToIpc.schema file.fields) file.bytes).collect = .ok ⟨file.denote, .eos⟩ :=
  ⟨file.layout_iff.mp layout, file.readAll_eos fits⟩

end Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Fallback

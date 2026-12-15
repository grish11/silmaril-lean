module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout.Defs
public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Thms
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout.Column
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout.File

public section

namespace Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2

open DictionaryChunk (Dictionary)
open DictionaryChunk.V2 (Block ColumnWire)
open RecursiveSchema.Repeated.Chunk (storedChunkBytes rawChunkBytes)
open WholeFile.Ordered.Codec.V2Plain.Layout (Chunk GroupTotals FrameTotals)

namespace Layout

variable {l : DictionaryChunk.Limits} {s : Bytes} {start rows : Nat} {field : FlatScan.Field}
  {m : Footer.ColumnMetadata} {span : Footer.Span} {d : Dictionary} {bs : List Block}

/-- Coverage of the actual page and nonempty level encodings depends only
on the layout and row count. Even an all-null optional page needs levels. -/
theorem covers_iff (w : ColumnWire l s start field rows m span d bs) (codes : List Int) :
    Covers field.layout rows codes ↔ ∀ f ∈ d.frame :: bs.map Block.frame, Advertises codes f :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout.covers_iff w codes

/-- The two physical totals are equal and recover the stored declaration.
The footer's expanded declaration still requires an independent comparison. -/
theorem sizes (w : ColumnWire l s start field rows m span d bs) :
    let fs := d.frame :: bs.map Block.frame
    storedChunkBytes fs = extent d bs ∧ rawChunkBytes fs = extent d bs ∧
      m.totalCompressedSize = (extent d bs : Int) :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout.sizes w

/-- The additional footer checks are equivalent to accounting over every
original dictionary and data frame. -/
theorem declared_iff (w : ColumnWire l s start field rows m span d bs) :
    Declared field.layout rows m ↔ Accounted m (d.frame :: bs.map Block.frame) :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout.declared_iff w

/-- The native chunk scanner ignores these two footer declarations. Other
layers, including strict footer validation, can still reject a modified file. -/
theorem scanColumn_declarations (codes : List Int) (expanded : Int) :
    DictionaryChunk.scanColumn l s start field rows
      { m with encodings := codes, totalUncompressedSize := expanded } =
    DictionaryChunk.scanColumn l s start field rows m := rfl

/-- Sum the original chunks once for each column position. The stored
row-group total constrains the sum only when present. -/
theorem groupTotals_iff {g : Footer.RowGroup} {ps : List Chunk}
    (all : List.Forall₂ (fun c p => Accounted c.metadata p.frames) g.columns ps) :
    GroupTotals g ↔ FrameTotals g ps :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout.groupTotals_iff all

end Layout

variable {l : Limits} (file : File l)

/-- The independent layout conditions are equivalent to complete frame
accounting and separation across the actual chunks in footer order. -/
theorem File.layout_iff : file.LocalLayout ↔ file.LayoutRead :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Layout.layout_iff file

/-- The bounded native source still emits one batch per footer group and
recovers the independent table through EOS. -/
theorem File.layout_eos (layout : file.LocalLayout) (fits : file.Fits) :
    file.LayoutRead ∧
    readAll l (ToIpc.schema file.fields) file.bytes =
      .ok ⟨ToIpc.schema file.fields, ⟨file.parts.map Silmaril.Relational.AlignedColumns.ofRows, .eos⟩⟩ ∧
    (readAll l (ToIpc.schema file.fields) file.bytes).collect = .ok ⟨file.denote, .eos⟩ :=
  ⟨file.layout_iff.mp layout, file.readAll_eos fits⟩

end Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2

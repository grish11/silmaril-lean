module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Layout.Defs
public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Thms
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Layout.Column
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Layout.File

public section

namespace Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed

open RecursiveSchema.Repeated.Chunk (storedChunkBytes rawChunkBytes)

namespace Layout

variable {l : Limits} {s : Bytes} {start rows : Nat} {field : FlatScan.Field}
  {m : Footer.ColumnMetadata} {chunk : Chunk}

/-- The strict span is positive even for a zero-row column. -/
theorem plain_nonempty {p : FlatInt32.Limits} {span : Footer.Span} {bs : List DictionaryChunk.V2.Fallback.PlainBlock}
    (w : PlainWire p s start field rows m span bs) : bs ≠ [] :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Layout.plain_nonempty w

/-- No local interval is admitted for a zero-byte declaration. -/
theorem empty_span (h : m.totalCompressedSize = 0) : Page.columnSpan start m = none := by
  simp [Page.columnSpan, Footer.checkDataSpan, h]

/-- Every original page tag and every nonempty V2 level section is covered.
The test imposes no order or minimality on the advertised list. -/
theorem covers_iff (w : chunk.Wire l s start field rows m) (codes : List Int) :
    Covers field.layout rows chunk codes ↔ ∀ f ∈ chunk.frames, V2.Layout.Advertises codes f :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Layout.covers_iff w codes

/-- Stored and expanded frame bytes both equal the stored footer total.
The expanded footer total requires an independent check. -/
theorem sizes (w : chunk.Wire l s start field rows m) :
    storedChunkBytes chunk.frames = extent chunk ∧ rawChunkBytes chunk.frames = extent chunk ∧
      m.totalCompressedSize = (extent chunk : Int) :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Layout.sizes w

theorem declared_iff (w : chunk.Wire l s start field rows m) :
    Declared field.layout rows chunk m ↔ V2.Layout.Accounted m chunk.frames :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Layout.declared_iff w

/-- One witness suffices to verify the declarations at an ordinal. -/
theorem declared_of_wire (w : chunk.Wire l s start field rows m) (h : Declared field.layout rows chunk m) :
    ∀ other : Chunk, other.Wire l s start field rows m → Declared field.layout rows other m :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Layout.declared_of_wire w h

/-- Advertising only PLAIN leaves optional slots readable, even though
the nonempty raw definition sections also require tag 3 for coverage. -/
theorem plain_without_levels_tag {c : Footer.ColumnChunk} {span : Footer.Span}
    {bs : List DictionaryChunk.V2.Fallback.PlainBlock}
    (w : PlainWire l.plain s start field rows c.metadata span bs)
    (opt : field.layout = .optional) (pos : 0 < rows) :
    let changed := { c with metadata := { c.metadata with encodings := [0] } }
    (∃ v, Internal.readColumn l s start field rows changed = .ok v ∧
      v.cells.toList = (Chunk.plain span bs).slots) ∧
    ¬ V2.Layout.Accounted changed.metadata (Chunk.plain span bs).frames :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Layout.plain_without_levels_tag w opt pos

end Layout

variable {l : Limits} (file : File l)

/-- All local restrictions are equivalent to accounting on the native
frames at every original position, using the corresponding scanner limits. -/
theorem File.layout_iff : file.LocalLayout ↔ file.LayoutRead :=
  Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Layout.layout_iff file

/-- Layout and source admission have independent premises. -/
theorem File.layout_eos (layout : file.LocalLayout) (fits : file.Fits) :
    file.LayoutRead ∧
    readAll l (ToIpc.schema file.fields) file.bytes =
      .ok ⟨ToIpc.schema file.fields, ⟨file.parts.map Silmaril.Relational.AlignedColumns.ofRows, .eos⟩⟩ ∧
    (readAll l (ToIpc.schema file.fields) file.bytes).collect = .ok ⟨file.denote, .eos⟩ :=
  ⟨file.layout_iff.mp layout, file.readAll_eos fits⟩

end Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed

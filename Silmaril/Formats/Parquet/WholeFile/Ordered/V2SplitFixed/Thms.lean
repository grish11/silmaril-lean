module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Defs
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Column
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.File

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed

open Silmaril.Relational
open ByteStreamSplitPage.V2Fixed (FrameSlots)

/-- The V2-only column policy accepts independently framed fixed-width cells at
either layout. The callback returns the opaque bytes and original null mask. -/
theorem column {width : Nat} {layout : FlatColumn.Layout} {col : FlatColumn.Limits} {xs : List (Option Bytes)}
    {sn : Snapshot.Checked} {name : String}
    (b : FlatColumn.Binding sn ⟨name, .fixedLenByteArray, layout⟩) {j : Nat} {g : Footer.RowGroup} {c : Footer.ColumnChunk}
    (field : ByteStreamSplitPage.V2Fixed.Leaf b.leaf layout width)
    (atGroup : sn.groupAt j = some g) (atColumn : g.columns[b.columnOrdinal]? = some c)
    (path : c.metadata.pathInSchema = [name]) (physical : c.metadata.physicalType = .fixedLenByteArray)
    (bounds : Footer.ColumnBounds sn.footer.start c)
    (w : Chunk col sn.bytes ⟨layout, width⟩ g c.metadata xs) :
    FlatColumn.readColumn b col policy (decodePage col layout) j = .ok xs ∧
      FlatColumn.ColumnWireWith .uncompressed b col (fun _ => FrameSlots width (pageLimits col) layout) j g xs :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.column b field atGroup atColumn path physical bounds w

/-- A width or ordinal mismatch prevents binding even when no page has present cells. -/
theorem bindLeaves_position {s : Snapshot.Checked} {schema : Schema} {bs : Bindings s schema}
    (bound : bindLeaves s schema = .ok bs) (i : Fin schema.width) :
    (bs i).columnOrdinal = i.val ∧
      (s.metadata.schema[i.val + 1]?).bind (·.typeLength) = some ((schema.kind i).2.width : Int) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.bindLeaves_position bound i

variable {l : Limits} {r : Root}

/-- At the original group and leaf ordinal, the positive stored span begins at
the data offset and ends before or at the footer. Chunk binds its raw
frames, encoding declarations, counts and nullable values. -/
theorem File.chunk_at (f : File l r) (j : Nat) (hj : j < f.groups.length) (i : Fin f.schema.width) :
    let g := f.metadata.rowGroups[j]'(f.ordered.length_eq.symm ▸ hj)
    ∃ c, g.columns[i.val]? = some c ∧ c.metadata.pathInSchema = [(f.schema.kind i).1] ∧
      c.metadata.physicalType = .fixedLenByteArray ∧ Footer.ColumnBounds f.footer.start c ∧
      Footer.DataInterval f.footer.start c.metadata.dataPageOffset c.metadata.totalCompressedSize ∧
      Chunk l.column f.bytes (f.schema.kind i).2 g c.metadata (f.groups[j].values i) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.chunk_at f j hj i

/-- Checked snapshot, original bindings and exact slots of every footer group and leaf. -/
theorem File.read_columns (f : File l r) :
    ∃ s, Snapshot.check (Failure := Error) l.snapshot f.bytes = .ok s ∧
      s.bytes = f.bytes ∧ s.footer = f.footer ∧ s.metadata = f.metadata ∧
      ∃ bs, bindLeaves s f.schema = .ok bs ∧
        (∀ i, (bs i).columnOrdinal = i.val ∧ (bs i).leaf = leaf (f.schema.kind i)) ∧
        ∀ j (hj : j < f.groups.length) i,
          FlatColumn.readColumn (bs i) l.column policy (decodePage l.column (f.schema.kind i).2.layout) j =
            .ok (f.groups[j].values i) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.columns f

/-- Batch sizes and their combined row count agree with the signed footer counts. -/
theorem File.counts (f : File l r) :
    f.groups.map (·.rowCount) = f.metadata.rowGroups.map (·.numRows.toNat) ∧
      f.metadata.numRows = (f.denote.rows.length : Int) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.counts f

/-- One exact batch per original group, and the corresponding flattened ordered table. -/
theorem File.readAll_eos (f : File l r) :
    readAll l f.schema f.bytes = .ok ⟨f.schema, ⟨f.groups, .eos⟩⟩ ∧
      (readAll l f.schema f.bytes).collect = .ok ⟨f.denote, .eos⟩ :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.events f

/-- The original mask of every required leaf contains only present slots. -/
theorem File.required (f : File l r) (g : Scan.Columns f.schema Cell) (mem : g ∈ f.groups)
    (i : Fin f.schema.width) (req : (f.schema.kind i).2.layout = .required)
    (v : Option Bytes) (hv : v ∈ g.values i) : v.isSome :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.required f g mem i req v hv

/-- Each present cell has the width of its original schema leaf. -/
theorem File.cell_width (f : File l r) (g : Scan.Columns f.schema Cell) (mem : g ∈ f.groups)
    (i : Fin f.schema.width) (v : Bytes) (hv : some v ∈ g.values i) :
    v.length = (f.schema.kind i).2.width :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.cell_width f g mem i v hv

/-- Zero rows erase all cuts when flattened. The event stream has no batches
exactly when the footer has no groups, even if every group has zero rows. -/
theorem File.empty (f : File l r) :
    (readAll l f.schema f.bytes = .ok ⟨f.schema, ⟨[], .eos⟩⟩ ↔ f.metadata.rowGroups = []) ∧
    (f.denote.rows = [] ↔ f.metadata.numRows = 0) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.empty f

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed

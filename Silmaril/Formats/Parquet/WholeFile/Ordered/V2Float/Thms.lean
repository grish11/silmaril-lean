module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Float.Defs
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Float.Column
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Float.File

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Float

open Silmaril.Relational
open ByteStreamSplitPage.V2Float (FrameSlots pageLimits)

/-- The optional case uses exactly the independent chunk evidence of the
existing optional FLOAT column theorem. -/
theorem Chunk.optional_iff {col : FlatColumn.Limits} {s : Bytes} {g : Footer.RowGroup}
    {m : Footer.ColumnMetadata} {xs : List (Option UInt32)} :
    Chunk col s .optional g m xs ↔ ByteStreamSplitPage.V2Float.Chunk col s g m xs := by
  constructor <;> intro w <;>
    exact ⟨w.count, w.codec, w.declared, w.tags, w.dictionary, w.index, w.stored, w.expanded, w.rows, w.length, w.pages⟩

/-- The V2-only column policy accepts independently framed FLOAT slots at
either layout. Each callback returns the original bits and null mask. -/
theorem column {layout : FlatColumn.Layout} {col : FlatColumn.Limits} {xs : List (Option UInt32)}
    {sn : Snapshot.Checked} {name : String}
    (b : FlatColumn.Binding sn ⟨name, .float, layout⟩) {j : Nat} {g : Footer.RowGroup} {c : Footer.ColumnChunk}
    (arity : b.leaf.numChildren.getD 0 = 0)
    (atGroup : sn.groupAt j = some g) (atColumn : g.columns[b.columnOrdinal]? = some c)
    (path : c.metadata.pathInSchema = [name]) (physical : c.metadata.physicalType = .float)
    (bounds : Footer.ColumnBounds sn.footer.start c)
    (w : Chunk col sn.bytes layout g c.metadata xs) :
    FlatColumn.readColumn b col policy (decodePage col layout) j = .ok xs ∧
      FlatColumn.ColumnWireWith .uncompressed b col (fun _ => FrameSlots (pageLimits col) layout) j g xs :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Float.column b arity atGroup atColumn path physical bounds w

variable {l : Limits} {r : Root}

/-- Checked snapshot, original bindings and exact slots of every footer group and leaf. -/
theorem File.read_columns (f : File l r) :
    ∃ s, Snapshot.check (Failure := Error) l.snapshot f.bytes = .ok s ∧
      s.bytes = f.bytes ∧ s.footer = f.footer ∧ s.metadata = f.metadata ∧
      ∃ bs, bindLeaves s f.schema = .ok bs ∧ (∀ i, (bs i).columnOrdinal = i.val) ∧
        ∀ j (hj : j < f.groups.length) i,
          FlatColumn.readColumn (bs i) l.column policy (decodePage l.column (f.schema.kind i).2) j =
            .ok (f.groups[j].values i) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Float.columns f

/-- Batch sizes and their combined row count agree with the signed footer counts. -/
theorem File.counts (f : File l r) :
    f.groups.map (·.rowCount) = f.metadata.rowGroups.map (·.numRows.toNat) ∧
      f.metadata.numRows = (f.denote.rows.length : Int) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Float.counts f

/-- One exact batch per original group, and the corresponding flattened ordered table. -/
theorem File.readAll_eos (f : File l r) :
    readAll l f.schema f.bytes = .ok ⟨f.schema, ⟨f.groups, .eos⟩⟩ ∧
      (readAll l f.schema f.bytes).collect = .ok ⟨f.denote, .eos⟩ :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Float.events f

/-- The original mask of every required leaf contains only present slots. -/
theorem File.required (f : File l r) (g : Scan.Columns f.schema Cell) (mem : g ∈ f.groups)
    (i : Fin f.schema.width) (req : (f.schema.kind i).2 = .required)
    (v : Option UInt32) (hv : v ∈ g.values i) : v.isSome :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Float.required f g mem i req v hv

/-- Zero rows erase all cuts when flattened. The event stream has no batches
exactly when the footer has no groups, even if every group has zero rows. -/
theorem File.empty (f : File l r) :
    (readAll l f.schema f.bytes = .ok ⟨f.schema, ⟨[], .eos⟩⟩ ↔ f.metadata.rowGroups = []) ∧
    (f.denote.rows = [] ↔ f.metadata.numRows = 0) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Float.empty f

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Float

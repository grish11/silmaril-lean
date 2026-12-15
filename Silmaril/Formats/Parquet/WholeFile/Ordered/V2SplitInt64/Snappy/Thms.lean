module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Defs
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Column
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.File

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy

open Silmaril.Relational
open ByteStreamSplitPage.V2Int64.Snappy (FrameSlots)

/-- The V2-only column policy accepts independently framed INT64 slots at
either layout. The callback returns the signed values and original null mask. -/
theorem column {layout : FlatColumn.Layout} {caps : PageCaps} {col : FlatColumn.Limits} {xs : List (Option Int64)}
    {sn : Snapshot.Checked} {name : String}
    (b : FlatColumn.Binding sn ⟨name, .int64, layout⟩) {j : Nat} {g : Footer.RowGroup} {c : Footer.ColumnChunk}
    (arity : b.leaf.numChildren.getD 0 = 0)
    (atGroup : sn.groupAt j = some g) (atColumn : g.columns[b.columnOrdinal]? = some c)
    (path : c.metadata.pathInSchema = [name]) (physical : c.metadata.physicalType = .int64)
    (bounds : Footer.ColumnBounds sn.footer.start c)
    (w : Chunk caps col sn.bytes layout g c.metadata xs) :
    FlatColumn.readColumnFor .snappy b col policy (boundedPage caps col layout) j = .ok xs ∧
      FlatColumn.ColumnWireWith .snappy b col (fun _ => FrameSlots (pageLimits col) layout) j g xs :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.column b arity atGroup atColumn path physical bounds w

variable {l : Limits} {r : Root}

/-- Traversal law after opening and binding. Given the individual outcomes,
only complete earlier groups survive. No suffix outcome is needed. -/
theorem first_error {schema : Schema} {bytes : Bytes} {s : Snapshot.Checked} {bs : Bindings s schema}
    (size : bytes.length ≤ l.maxFileBytes) (checked : Snapshot.check (Failure := Error) l.snapshot bytes = .ok s)
    (fit : Fits l schema s.metadata) (binds : bindLeaves s schema = .ok bs)
    {before after : List Nat} {j : Nat} {groups : List (Scan.Columns schema Cell)} {reason : Snapshot.Error Error}
    (order : List.range s.groupCount = before ++ j :: after)
    (earlier : before.mapM (s.readGroup (fun _ => group l bs)) = .ok (groups.map AlignedColumns.toRows))
    (failed : s.readGroup (fun _ => group l bs) j = .error reason) :
    readAll l schema bytes = .ok ⟨schema, ⟨groups, .readError reason⟩⟩ :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.first_error size checked fit binds order earlier failed

/-- At the original group and leaf ordinal, the positive stored span begins at
the data offset and ends before or at the footer. Chunk binds its raw
frames, encoding declarations, counts and nullable values. -/
theorem File.chunk_at (f : File l r) (j : Nat) (hj : j < f.groups.length) (i : Fin f.schema.width) :
    let g := f.metadata.rowGroups[j]'(f.ordered.length_eq.symm ▸ hj)
    ∃ c, g.columns[i.val]? = some c ∧ c.metadata.pathInSchema = [(f.schema.kind i).1] ∧
      c.metadata.physicalType = .int64 ∧ Footer.ColumnBounds f.footer.start c ∧
      Footer.DataInterval f.footer.start c.metadata.dataPageOffset c.metadata.totalCompressedSize ∧
      Chunk l.page l.column f.bytes (f.schema.kind i).2 g c.metadata (f.groups[j].values i) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.chunk_at f j hj i

/-- Checked snapshot, original bindings and exact slots of every footer group and leaf. -/
theorem File.read_columns (f : File l r) :
    ∃ s, Snapshot.check (Failure := Error) l.snapshot f.bytes = .ok s ∧
      s.bytes = f.bytes ∧ s.footer = f.footer ∧ s.metadata = f.metadata ∧
      ∃ bs, bindLeaves s f.schema = .ok bs ∧
        (∀ i, (bs i).columnOrdinal = i.val ∧ (bs i).leaf = leaf (f.schema.kind i)) ∧
        ∀ j (hj : j < f.groups.length) i,
          FlatColumn.readColumnFor .snappy (bs i) l.column policy (boundedPage l.page l.column (f.schema.kind i).2) j =
            .ok (f.groups[j].values i) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.columns f

/-- Batch sizes and their combined row count agree with the signed footer counts. -/
theorem File.counts (f : File l r) :
    f.groups.map (·.rowCount) = f.metadata.rowGroups.map (·.numRows.toNat) ∧
      f.metadata.numRows = (f.denote.rows.length : Int) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.counts f

/-- One exact batch per original group, and the corresponding flattened ordered table. -/
theorem File.readAll_eos (f : File l r) (admit : f.admitted) :
    readAll l f.schema f.bytes = .ok ⟨f.schema, ⟨f.groups, .eos⟩⟩ ∧
      (readAll l f.schema f.bytes).collect = .ok ⟨f.denote, .eos⟩ :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.events f admit

/-- The aggregate gates bound the actual input, batch count, ordered row count and total cells. -/
theorem File.budgets (f : File l r) (admit : f.admitted) :
    f.bytes.length ≤ l.maxFileBytes ∧ f.groups.length ≤ l.maxGroups ∧
      f.denote.rows.length ≤ l.maxRows ∧ f.denote.rows.length * f.schema.width ≤ l.maxCells :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.budgets f admit

/-- A short aggregate budget rejects the file before group traversal. -/
theorem File.over_budget (f : File l r) (other : Limits) (same : other.snapshot = l.snapshot)
    (short : ¬(f.bytes.length ≤ other.maxFileBytes ∧ Fits other f.schema f.metadata)) :
    readAll other f.schema f.bytes = .error (.input .budget) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.over_budget f other same short

/-- The original mask of every required leaf contains only present slots. -/
theorem File.required (f : File l r) (g : Scan.Columns f.schema Cell) (mem : g ∈ f.groups)
    (i : Fin f.schema.width) (req : (f.schema.kind i).2 = .required)
    (v : Option Int64) (hv : v ∈ g.values i) : v.isSome :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.required f g mem i req v hv

/-- Zero rows erase all cuts when flattened. The event stream has no batches
exactly when the footer has no groups, even if every group has zero rows. -/
theorem File.empty (f : File l r) (admit : f.admitted) :
    (readAll l f.schema f.bytes = .ok ⟨f.schema, ⟨[], .eos⟩⟩ ↔ f.metadata.rowGroups = []) ∧
    (f.denote.rows = [] ↔ f.metadata.numRows = 0) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.empty f admit

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy

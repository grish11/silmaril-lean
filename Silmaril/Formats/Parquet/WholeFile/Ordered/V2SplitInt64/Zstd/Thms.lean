module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Zstd.Defs
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Zstd.Column
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Zstd.File

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Zstd

open Silmaril.Relational
open ByteStreamSplitPage.V2Int64.Zstd (FrameSlots)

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
    FlatColumn.readColumnFor .zstd b col policy (boundedPage caps col layout) j = .ok xs ∧
      FlatColumn.ColumnWireWith .zstd b col (fun _ => FrameSlots caps.compression (pageLimits col) layout) j g xs :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Zstd.column b arity atGroup atColumn path physical bounds w

variable {l : Limits} {r : Root}

/-- The original footer alone suffices for opening and all positional bindings. -/
theorem Origin.opened (f : Origin l r) :
    ∃ s, Snapshot.check (Failure := Error) l.snapshot f.bytes = .ok s ∧
      s.bytes = f.bytes ∧ s.footer = f.footer ∧ s.metadata = f.metadata ∧
      ∃ bs, bindLeaves s f.schema = .ok bs ∧
        ∀ i, (bs i).columnOrdinal = i.val ∧ (bs i).leaf = leaf (f.schema.kind i) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Zstd.opened f

/-- Witness only the complete earlier groups. The remaining premise is an
indexed failure of the next group on the matched snapshot. No later group
is needed. Opening, binding and all earlier reads are derived. -/
theorem Origin.prefix_error (src : Origin l r) (size : src.bytes.length ≤ l.maxFileBytes)
    (fit : Fits l src.schema src.metadata) {j : Nat} (hj : j < src.metadata.rowGroups.length)
    {done : List (Scan.Columns src.schema Cell)}
    (earlier : List.Forall₂ (GroupWire l src.bytes src.schema) (src.metadata.rowGroups.take j) done)
    {reason : Error}
    (failed : ∀ (s : Snapshot.Checked) (bs : Bindings s src.schema),
      s.bytes = src.bytes → s.footer = src.footer → s.metadata = src.metadata →
      (∀ i, (bs i).columnOrdinal = i.val ∧ (bs i).leaf = leaf (src.schema.kind i)) →
      s.groupAt j = some src.metadata.rowGroups[j] → group l bs j src.metadata.rowGroups[j] = .error reason) :
    done.length = j ∧ readAll l src.schema src.bytes = .ok ⟨src.schema, ⟨done, .readError (.decode j reason)⟩⟩ :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Zstd.prefix_error src size fit hj earlier failed

/-- At the original group and leaf ordinal, the positive stored span begins at
the data offset and ends before or at the footer. Chunk binds its raw
frames, encoding declarations, counts and nullable values. -/
theorem File.chunk_at (f : File l r) (j : Nat) (hj : j < f.groups.length) (i : Fin f.schema.width) :
    let g := f.metadata.rowGroups[j]'(f.ordered.length_eq.symm ▸ hj)
    ∃ c, g.columns[i.val]? = some c ∧ c.metadata.pathInSchema = [(f.schema.kind i).1] ∧
      c.metadata.physicalType = .int64 ∧ Footer.ColumnBounds f.footer.start c ∧
      Footer.DataInterval f.footer.start c.metadata.dataPageOffset c.metadata.totalCompressedSize ∧
      Chunk l.page l.column f.bytes (f.schema.kind i).2 g c.metadata (f.groups[j].values i) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Zstd.chunk_at f j hj i

/-- Checked snapshot, original bindings and exact slots of every footer group and leaf. -/
theorem File.read_columns (f : File l r) :
    ∃ s, Snapshot.check (Failure := Error) l.snapshot f.bytes = .ok s ∧
      s.bytes = f.bytes ∧ s.footer = f.footer ∧ s.metadata = f.metadata ∧
      ∃ bs, bindLeaves s f.schema = .ok bs ∧
        (∀ i, (bs i).columnOrdinal = i.val ∧ (bs i).leaf = leaf (f.schema.kind i)) ∧
        ∀ j (hj : j < f.groups.length) i,
          FlatColumn.readColumnFor .zstd (bs i) l.column policy (boundedPage l.page l.column (f.schema.kind i).2) j =
            .ok (f.groups[j].values i) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Zstd.columns f

/-- Batch sizes and their combined row count agree with the signed footer counts. -/
theorem File.counts (f : File l r) :
    f.groups.map (·.rowCount) = f.metadata.rowGroups.map (·.numRows.toNat) ∧
      f.metadata.numRows = (f.denote.rows.length : Int) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Zstd.counts f

/-- One exact batch per original group, and the corresponding flattened ordered table. -/
theorem File.readAll_eos (f : File l r) (admit : f.admitted) :
    readAll l f.schema f.bytes = .ok ⟨f.schema, ⟨f.groups, .eos⟩⟩ ∧
      (readAll l f.schema f.bytes).collect = .ok ⟨f.denote, .eos⟩ :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Zstd.events f admit

/-- The aggregate gates bound the actual input, batch count, ordered row count and total cells. -/
theorem File.budgets (f : File l r) (admit : f.admitted) :
    f.bytes.length ≤ l.maxFileBytes ∧ f.groups.length ≤ l.maxGroups ∧
      f.denote.rows.length ≤ l.maxRows ∧ f.denote.rows.length * f.schema.width ≤ l.maxCells :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Zstd.budgets f admit

/-- A short aggregate budget rejects the file before group traversal. -/
theorem File.over_budget (f : File l r) (other : Limits) (same : other.snapshot = l.snapshot)
    (short : ¬(f.bytes.length ≤ other.maxFileBytes ∧ Fits other f.schema f.metadata)) :
    readAll other f.schema f.bytes = .error (.input .budget) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Zstd.over_budget f other same short

/-- The original mask of every required leaf contains only present slots. -/
theorem File.required (f : File l r) (g : Scan.Columns f.schema Cell) (mem : g ∈ f.groups)
    (i : Fin f.schema.width) (req : (f.schema.kind i).2 = .required)
    (v : Option Int64) (hv : v ∈ g.values i) : v.isSome :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Zstd.required f g mem i req v hv

/-- Zero rows erase all cuts when flattened. The event stream has no batches
exactly when the footer has no groups, even if every group has zero rows. -/
theorem File.empty (f : File l r) (admit : f.admitted) :
    (readAll l f.schema f.bytes = .ok ⟨f.schema, ⟨[], .eos⟩⟩ ↔ f.metadata.rowGroups = []) ∧
    (f.denote.rows = [] ↔ f.metadata.numRows = 0) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Zstd.empty f admit

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Zstd

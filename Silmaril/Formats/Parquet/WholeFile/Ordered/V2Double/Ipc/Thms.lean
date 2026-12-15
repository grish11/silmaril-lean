module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Double.Thms
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.Budget
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.Stream

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc

open Silmaril.Relational
open Arrow.MetadataWriter hiding wireSize emit
open Float64Schema (Binding)
open Record (fields Required carrier)
open Arrow.RecursiveSchema.Stream (Completed drainWith)
open Arrow.RecursiveSchema.Binary.Stream (observer)

variable {o : Output} {s : Schema} {gs : List (Scan.Columns s Cell)}

/-- The outer option distinguishes an absent ordinal from a null DOUBLE slot. -/
theorem position (g : Scan.Columns s Cell) (i : Fin s.width) :
    (fields s)[i.val]? = some ⟨(s.kind i).1, (s.kind i).2 == .optional⟩ ∧
      (batch g).rows.map (·[i.val]?) = (g.values i).map some :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.position g i

/-- The cumulative check counts batches, rows, cells and all serialized bytes. -/
theorem preflight_iff (ns : List Nat) :
    preflight o s ns = .ok () ↔ ns.length ≤ o.arrow.schema.ipc.batches ∧
      ns.sum ≤ o.totalRows ∧ s.width * ns.sum ≤ o.totalCells ∧ wireSize s ns ≤ o.maxBytes :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.preflight_iff ns

/-- Every returned stream satisfies the cumulative limits, including the
actual serialized length. This does not bound peak allocation. -/
theorem emit_checked {bytes : KBytes} (ok : emit o gs = .ok bytes) :
    read o bytes = .ok (fields s, gs.map batch) ∧
    gs.length ≤ o.arrow.schema.ipc.batches ∧ (cuts gs).sum ≤ o.totalRows ∧
      s.width * (cuts gs).sum ≤ o.totalCells ∧ bytes.len ≤ o.maxBytes :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.emit_checked ok

/-- Count the schema, all framed records with padding, and explicit EOS. -/
theorem wire_extent (present : ∀ g ∈ gs, Required g) (h : Bounds o s (cuts gs)) :
    (wire gs).wf = true ∧ (wire gs).len = wireSize s (cuts gs) ∧ (wire gs).len ≤ o.maxBytes :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.wire_extent present h

/-- On the independent bytes the native loop exhausts the stream at EOS
and recovers every group, including zero-row records. -/
theorem native_groups (present : ∀ g ∈ gs, Required g) (h : Bounds o s (cuts gs)) :
    let input := wire gs
    ∃ (wf : input.wf = true) (b : Binding o.arrow.schema.ipc input),
      Float64Schema.bindSchema o.arrow.schema.ipc input = .ok b ∧
      b.fields = fields s ∧ b.next = 8 + Float64Schema.schemaSize (fields s) ∧
      ∃ done, drainWith observer o.arrow (carrier b) input wf o.arrow.schema.ipc.batches 0 b.next [] =
        (done, .eos gs.length (input.len - 8)) ∧ done.map Completed.observed = gs.map physical :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.native_groups present h

/-- Schema, cuts and nullable words survive checked readback. -/
theorem read_groups (present : ∀ g ∈ gs, Required g) (h : Bounds o s (cuts gs)) :
    read o (wire gs) = .ok (fields s, gs.map batch) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.read_groups present h

/-- Numeric and presence bounds discharge the checked writer and comparison. -/
theorem emit_groups (present : ∀ g ∈ gs, Required g) (h : Bounds o s (cuts gs)) :
    emit o gs = .ok (wire gs) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.emit_groups present h

/-- An empty group list yields only the schema and EOS. -/
theorem no_records (h : Bounds o s []) :
    let bytes := Float64Schema.header (fields s) ++ Arrow.StreamWriter.eos
    emit (s := s) o [] = .ok bytes ∧ read o bytes = .ok (fields s, []) :=
  ⟨emit_groups (gs := []) (by simp) h, read_groups (gs := []) (by simp) h⟩

/-- An empty record adds exactly its envelope and metadata. -/
theorem zero_record (g : Scan.Columns s Cell) (zero : g.rowCount = 0) (h : Bounds o s (cuts [g])) :
    emit o [g] = .ok (wire [g]) ∧ read o (wire [g]) = .ok (fields s, [⟨0, []⟩]) ∧
      (wire [g]).len = (wire (s := s) []).len + 8 + V2Int64.Ipc.Record.metadataSize s.width ∧
      wire [g] ≠ wire (s := s) [] :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.zero_record g zero h

variable {l : Limits} {r : Root}

/-- Even outside the witnessed profile, returned bytes imply source EOS,
exact checked IPC observations and cumulative budget compliance. -/
theorem convert_checked {source bytes} (ok : convert l o s source = .ok bytes) :
    ∃ (got : Schema) (groups : List (Scan.Columns got Cell)),
      readAll l s source = .ok ⟨got, ⟨groups, .eos⟩⟩ ∧
      read o bytes = .ok (fields got, groups.map batch) ∧
      groups.length ≤ o.arrow.schema.ipc.batches ∧ (cuts groups).sum ≤ o.totalRows ∧
      got.width * (cuts groups).sum ≤ o.totalCells ∧ bytes.len ≤ o.maxBytes :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.convert_checked ok

/-- Both independent root grammars give exact IPC from the original bytes
under bounds on the footer counts. The separate Parquet layout certificate
is neither required nor inferred. Flattening alone discards group boundaries. -/
theorem convert_file (f : File l r) (bounds : Bounds o f.schema (f.metadata.rowGroups.map (·.numRows.toNat))) :
    let bytes := wire f.groups
    let bs := f.groups.map batch
    convert l o f.schema f.bytes = .ok bytes ∧ read o bytes = .ok (fields f.schema, bs) ∧
      bs.map Batch.count = f.metadata.rowGroups.map (·.numRows.toNat) ∧
      bs.flatMap Batch.rows = f.denote.rows.map List.ofFn ∧
      bytes.len = wireSize f.schema (f.metadata.rowGroups.map (·.numRows.toNat)) ∧ bytes.len ≤ o.maxBytes :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.convert_file f bounds

/-- Even a late source error with a complete prefix takes precedence over
every IPC budget and returns no bytes. -/
theorem read_error {bytes : Bytes} {got : Schema} {prior : List (Scan.Columns got Cell)}
    {e : Snapshot.Error V2Double.Error}
    (failed : readAll l s bytes = .ok ⟨got, ⟨prior, .readError e⟩⟩) :
    convert l o s bytes = .error (.source e) := by
  unfold convert
  rw [failed]

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc

module

public import Silmaril.Formats.Parquet.ListFile.V2Plain.Arrow.Defs
public import Silmaril.Formats.Parquet.ListFile.V2Plain.Thms
import Silmaril.Proofs.Formats.Parquet.ListFile.V2Plain.Arrow.Projection
import Silmaril.Proofs.Formats.Parquet.ListFile.V2Plain.Arrow.Bridge

/-! Independent Parquet admission suffices for typed recursive Arrow
events. IPC readback additionally requires the existing writer to emit. -/

public section

namespace Silmaril.Formats.Parquet.ListFile.V2Plain.ToArrow

open Arrow.RecursiveSchema.Stream

theorem names {l : Limits} {r : Root} (o : Origin l r) :
    ∃ outer leaf : Footer.SchemaElement,
      o.metadata.schema[1]? = some outer ∧ o.metadata.schema[3]? = some leaf ∧
      outer.repetition = some .optional ∧ leaf.repetition = some .optional ∧
      leaf.physicalType = some .int32 ∧ leaf.name = "element" ∧
      Events.declarations (Events.signature (schema o.names.outer).fields) =
        [(some outer.name, .node (some outer.name) true .list [.node (some leaf.name) true .int32 []])] :=
  Silmaril.Proofs.Formats.Parquet.ListFile.V2Plain.ToArrow.names o

/-- Erasing the types loses no distinctions among nullable parents or children. -/
theorem cell_injective : Function.Injective cell :=
  Silmaril.Proofs.Formats.Parquet.ListFile.V2Plain.ToArrow.cell_injective

theorem erase_batch (name : String) (rows : List ListPage.Row) :
    Events.eraseBatch (batch name rows) = observation rows :=
  Silmaril.Proofs.Formats.Parquet.ListFile.V2Plain.ToArrow.erase_batch name rows

theorem erase_table (name : String) (groups : Groups) :
    (groups.flatMap fun rows => Events.rowsOfBatch (schema name).fields (observation rows)
      (rows_fit name rows)).map Events.eraseRow = (observation groups.flatten).rows :=
  Silmaril.Proofs.Formats.Parquet.ListFile.V2Plain.ToArrow.erase_table name groups

theorem cuts {l : Limits} {r : Root} (f : File l r) :
    ((f.parts.map groupRows).map (batch f.names.outer)).map (·.rowCount) =
      f.metadata.rowGroups.map (·.numRows.toNat) :=
  Silmaril.Proofs.Formats.Parquet.ListFile.V2Plain.ToArrow.cuts f

theorem empty_group {l : Limits} {r : Root} (f : File l r)
    (i : Nat) (hi : i < f.metadata.rowGroups.length) (zero : f.metadata.rowGroups[i].numRows = 0) :
    ∃ hp : i < f.parts.length, f.parts[i] ≠ [] ∧
      ((f.parts.map groupRows).map (batch f.names.outer))[i]? = some (batch f.names.outer []) :=
  Silmaril.Proofs.Formats.Parquet.ListFile.V2Plain.ToArrow.empty_group f i hi zero

theorem project {r : Root} {l : Limits} {src : Bytes} {name : String} {parts : List Pages}
    {term : Arrow.Events.Termination Failure} (obs : Observes r l src name parts term) :
    Exact (read r l src) name (parts.map groupRows) term :=
  Silmaril.Proofs.Formats.Parquet.ListFile.V2Plain.ToArrow.project obs

variable {r : Root} {l : Limits} {src : Bytes} {name : String}

/-- No source read or target write premise. -/
theorem eos (f : File l r) (admit : f.toOrigin.admitted) :
    Exact (read r l f.bytes) f.names.outer (f.parts.map groupRows) .eos :=
  project (V2Plain.eos f admit)

theorem absent (o : Origin l r) (admit : o.admitted) (noGroups : o.metadata.rowGroups = []) :
    Exact (read r l o.bytes) o.names.outer [] .eos :=
  project (V2Plain.absent o admit noGroups)

variable (ipc : Arrow.RecursiveSchema.Batch.Limits)

theorem open_error {e : Failure} (failed : readAll r l src = .error e) :
    read r l src = .error e ∧ convert r l ipc src = .error (.openError e) := by
  have e' : read r l src = .error e := by rw [read, failed]
  exact ⟨e', by rw [convert, e']; rfl⟩

/-- Any completed prefix survives in the events and error payload. No bytes are returned. -/
theorem source_error {ps : List Pages} {e : Failure}
    (obs : Observes r l src name ps (.readError e)) :
    Exact (read r l src) name (ps.map groupRows) (.readError e) ∧
      convert r l ipc src = .error (.readError e ((ps.map groupRows).map observation)) :=
  Silmaril.Proofs.Formats.Parquet.ListFile.V2Plain.ToArrow.source_error ipc obs

/-- Derive the failure from original framing and a mismatching stored-body checksum. -/
theorem crc_error (o : Origin l r) (admit : o.admitted) {before after : List Footer.RowGroup} {g : Footer.RowGroup}
    (order : o.metadata.rowGroups = before ++ g :: after) {done : List Pages}
    (earlier : List.Forall₂ o.Group before done) {c : Footer.ColumnChunk} {s : Footer.Span}
    (h : Local o.names o.footer.start g c s) {pos : Nat} {ps : Pages}
    (completePages : Chain l.file o.bytes s s.start pos ps) (room : ps.length < l.file.framing.maxPages)
    (atPage : pos < s.stop) {f : Page.Frame} {i : Page.DataV2}
    (wire : Page.HeaderWire.WireFrame l.file.framing o.bytes s pos f)
    (kind : f.value.kind = .dataV2 i) (plain : i.encoding = 0)
    (sizes : f.value.uncompressedSize = f.value.compressedSize)
    (cap : f.value.compressedSize ≤ l.file.page.maxBodyBytes) {digest : UInt32}
    (declared : f.value.crc = some digest)
    (wrong : Compression.crc32Spec (Page.Checksum.payloadBytes o.bytes f).toList ≠ digest) :
    let cause := Failure.group before.length (.page ps.length pos (.checksum
      (.mismatch digest (Compression.crc32Spec (Page.Checksum.payloadBytes o.bytes f).toList))))
    Exact (read r l o.bytes) o.names.outer (done.map groupRows) (.readError cause) ∧
      convert r l ipc o.bytes = .error (.readError cause ((done.map groupRows).map observation)) :=
  source_error ipc (V2Plain.crc_error o admit order earlier h completePages room atPage wire
    kind plain sizes cap declared wrong)

/-- After EOS the result is exactly the checked recursive writer result, including any refusal. -/
theorem convert_eq (f : File l r) (admit : f.toOrigin.admitted) :
    convert r l ipc f.bytes = (Writer.emit ipc (schema f.names.outer)
      ((f.parts.map groupRows).map observation)).mapError Events.ToIpc.Error.writer :=
  Silmaril.Proofs.Formats.Parquet.ListFile.V2Plain.ToArrow.convert_eq ipc f admit

theorem short_batches (f : File l r) (admit : f.toOrigin.admitted)
    (short : ipc.schema.ipc.batches < f.metadata.rowGroups.length) :
    convert r l ipc f.bytes = .error (.writer (.batchLimit f.metadata.rowGroups.length ipc.schema.ipc.batches)) :=
  Silmaril.Proofs.Formats.Parquet.ListFile.V2Plain.ToArrow.short_batches ipc f admit short

/-- Only target emission is conditional. The native typed read and terminal EOS follow. -/
theorem readback (f : File l r) (admit : f.toOrigin.admitted) {wire : KBytes}
    (emitted : Writer.emit ipc (schema f.names.outer) ((f.parts.map groupRows).map observation) = .ok wire) :
    convert r l ipc f.bytes = .ok wire ∧
      Writer.Construction ipc (schema f.names.outer) ((f.parts.map groupRows).map observation) wire ∧
      Writer.Readback ipc (schema f.names.outer) ((f.parts.map groupRows).map observation) wire ∧
      Exact (Events.read ipc wire) f.names.outer (f.parts.map groupRows) .eos :=
  Silmaril.Proofs.Formats.Parquet.ListFile.V2Plain.ToArrow.readback ipc f admit emitted

end Silmaril.Formats.Parquet.ListFile.V2Plain.ToArrow

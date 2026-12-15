module

public import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Defs
public import Silmaril.Formats.Parquet.MapFile.V2Plain.Thms
import Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.Arrow.Projection
import Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.Arrow.Bridge

/-! Exact typed events on the unique-key domain. Source failures keep
native groups in the error and take precedence over duplicate refusal. -/

public section

namespace Silmaril.Formats.Parquet.MapFile.V2Plain.ToArrow

open Arrow.RecursiveSchema.Stream

variable {l : Limits} {r : Root}

theorem names (o : Origin l r) :
    o.metadata.schema[1]? = some o.names.parent ∧ o.metadata.schema[2]? = some wrapper ∧
    o.metadata.schema[3]? = some keyNode ∧ o.metadata.schema[4]? = some valueNode ∧
    Events.declarations (Events.signature (schema o.names.outer).fields) =
      [(some o.names.parent.name, .node (some o.names.parent.name) true (.map false)
        [.node (some "entries") false .struct
          [.node (some keyNode.name) false .int32 [], .node (some valueNode.name) true .int32 []]])] :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.names o

theorem fits_iff (name : String) (row : Row) : FitsMap (parent name) row ↔ Unique row := by
  constructor
  · intro h; cases h with | map _ _ unique => exact unique
  · exact .map name row

theorem lookup_eq (k : Int32) (xs : List Entry) (unique : Unique (some xs)) :
    find k xs = lookup k xs :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.lookup_eq k xs unique

theorem erase_batch (name : String) (rs : List Row) (ok : ∀ row ∈ rs, Unique row) :
    Events.eraseBatchWith (batch name rs ok) = observation rs :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.erase_batch name rs ok

theorem erase_groups (name : String) (parts : Groups) (ok : Admitted parts) :
    (batches name parts ok).map Events.eraseBatchWith = parts.map observation :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.erase_groups name parts ok

theorem erase_table (name : String) (parts : Groups) (ok : Admitted parts) :
    ((batches name parts ok).flatMap (·.toRows)).map Events.untypeRow =
      (observation parts.flatten).rows :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.erase_table name parts ok

theorem cuts (f : File l r) (ok : Admitted f.parts) :
    (batches f.names.outer f.parts ok).map (·.rowCount) = f.metadata.rowGroups.map (·.numRows.toNat) :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.cuts f ok

theorem empty_group (f : File l r) (ok : Admitted f.parts)
    (i : Nat) (hi : i < f.metadata.rowGroups.length) (zero : f.metadata.rowGroups[i].numRows = 0) :
    ∃ hp : i < f.parts.length, f.parts[i] = [] ∧
      ((batches f.names.outer f.parts ok).map Events.eraseBatchWith)[i]? = some (observation []) :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.empty_group f ok i hi zero

theorem find_missing (k : Int32) (xs : List Entry) (unique : Unique (some xs)) :
    find k xs = none ↔ ∀ e ∈ xs, e.1 ≠ k := by
  rw [lookup_eq k xs unique, missing_iff]

theorem find_last (k : Int32) (v : Option Int32) (before after : List Entry)
    (unique : Unique (some (before ++ (k, v) :: after))) (last : ∀ e ∈ after, e.1 ≠ k) :
    find k (before ++ (k, v) :: after) = some v := by
  rw [lookup_eq k _ unique, last_wins k v before after last]

variable {src : Bytes} {name : String} {parts : Groups} {term : Arrow.Events.Termination Failure}

theorem open_error {err : Failure} (failed : readAll r l src = .error err) :
    read r l src = .error (.opening err) := by rw [read, failed]

theorem project (obs : Observes r l src name parts term) :
    read r l src = finish name parts term :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.project obs

theorem eos (f : File l r) (bound : f.toOrigin.admitted) (ok : Admitted f.parts) :
    Exact (read r l f.bytes) f.names.outer f.parts ok :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.eos f bound ok

theorem duplicate_iff (f : File l r) (bound : f.toOrigin.admitted) :
    read r l f.bytes = .error .duplicate ↔ ¬ Admitted f.parts :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.duplicate_iff f bound

theorem absent (o : Origin l r) (bound : o.admitted) (noGroups : o.metadata.rowGroups = []) :
    Exact (read r l o.bytes) o.names.outer [] (by simp [Admitted]) :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.absent o bound noGroups

theorem source_error {err : Failure} (obs : Observes r l src name parts (.readError err)) :
    read r l src = .error (.reading err parts) :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.source_error obs

theorem alignment_error (o : Origin l r) (bound : o.admitted)
    {before after : List Footer.RowGroup} {g : Footer.RowGroup}
    (order : o.metadata.rowGroups = before ++ g :: after) {done : Groups}
    (earlier : List.Forall₂ o.Group before done) {b : Binding}
    (h : Local o.names o.footer.start g b) {ks vs : MapPage.V2Plain.Pages}
    (k : MapPage.V2Plain.Chunk .key o.bytes (leaf l.file b.keys) ks)
    (v : MapPage.V2Plain.Chunk .value o.bytes (leaf l.file b.values) vs)
    (different : (MapPage.V2Plain.rows ks).map MapPage.V2Plain.shape ≠
      (MapPage.V2Plain.rows vs).map MapPage.V2Plain.shape) :
    read r l o.bytes = .error (.reading (.group before.length (.pair .alignment)) done) :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.alignment_error o bound order earlier h k v different

open MapPage.V2Plain (Side Chunk)

/-- No uniqueness premise on any preceding group, including when a value CRC fails. -/
theorem crc_error (o : Origin l r) (admit : o.admitted) {before after : List Footer.RowGroup} {g : Footer.RowGroup}
    (order : o.metadata.rowGroups = before ++ g :: after) {done : List (List Row)}
    (earlier : List.Forall₂ o.Group before done) {b : Binding}
    (h : Local o.names o.footer.start g b) (side : Side)
    (first : side = .value → ∃ ks, Chunk .key o.bytes (leaf l.file b.keys) ks)
    {pos n : Nat} (completePages : Before side o.bytes (leaf l.file (b.span side)) (b.span side).start pos n)
    (room : n < l.file.framing.maxPages) (atPage : pos < (b.span side).stop) {f : Page.Frame} {i : Page.DataV2}
    (wire : Page.HeaderWire.WireFrame l.file.framing o.bytes (b.span side) pos f)
    (kind : f.value.kind = .dataV2 i) (plain : i.encoding = 0)
    (sizes : f.value.uncompressedSize = f.value.compressedSize)
    (cap : f.value.compressedSize ≤ l.file.page.maxBodyBytes) {digest : UInt32}
    (declared : f.value.crc = some digest)
    (wrong : Compression.crc32Spec (Page.Checksum.payloadBytes o.bytes f).toList ≠ digest) :
    read r l o.bytes = .error (.reading (.group before.length
      (.pair (.page side pos (.checksum (.mismatch digest
        (Compression.crc32Spec (Page.Checksum.payloadBytes o.bytes f).toList)))))) done) :=
  source_error (MapFile.V2Plain.crc_error o admit order earlier h side first completePages room
    atPage wire kind plain sizes cap declared wrong)

end Silmaril.Formats.Parquet.MapFile.V2Plain.ToArrow

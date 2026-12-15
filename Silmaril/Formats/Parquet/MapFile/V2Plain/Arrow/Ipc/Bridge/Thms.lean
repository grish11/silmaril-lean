module

public import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.Bridge.Defs
public import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.StreamWriter.Thms
import Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.Bridge.Conversion

/-! Original Compact footer and sibling evidence under either root policy.
Source validation precedes per-map uniqueness, then target admission. -/

public section

namespace Silmaril.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.Bridge

variable {t : Caps} {n : Nat} {l : Limits} {r : Root}

theorem encode_events {name : String} {ps : Groups} (ok : Admitted ps) :
    encode t n (events name ps ok) = (StreamWriter.emit t n name ps).mapError .target :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.Bridge.encode_events ok

/-- Applies in particular to ToArrow.crc_error and ToArrow.alignment_error.
Neither the completed prefix nor the target caps need be admissible. -/
theorem input_error {src : Bytes} {cause : ToArrow.Refusal}
    (bad : ToArrow.read r l src = .error cause) :
    convert r l t n src = .error (.input cause) := by rw [convert, bad]; rfl

theorem indexed_error {src : Bytes} {name : String} {done : Groups} {j : Nat} {fault : Fault}
    (obs : Observes r l src name done (.readError (.group j fault))) :
    convert r l t n src = .error (.input (.reading (.group j fault) done)) :=
  input_error (ToArrow.source_error obs)

theorem alignment_error (o : Origin l r) (bound : o.admitted)
    {before after : List Footer.RowGroup} {g : Footer.RowGroup}
    (order : o.metadata.rowGroups = before ++ g :: after) {done : Groups}
    (earlier : List.Forall₂ o.Group before done) {b : Binding}
    (h : Local o.names o.footer.start g b) {ks vs : MapPage.V2Plain.Pages}
    (k : MapPage.V2Plain.Chunk .key o.bytes (leaf l.file b.keys) ks)
    (v : MapPage.V2Plain.Chunk .value o.bytes (leaf l.file b.values) vs)
    (different : (MapPage.V2Plain.rows ks).map MapPage.V2Plain.shape ≠
      (MapPage.V2Plain.rows vs).map MapPage.V2Plain.shape) :
    done.length = before.length ∧
      convert r l t n o.bytes = .error (.input (.reading (.group before.length (.pair .alignment)) done)) :=
  ⟨earlier.length_eq.symm, input_error (ToArrow.alignment_error o bound order earlier h k v different)⟩

open MapPage.V2Plain (Side Chunk)

/-- No uniqueness premise on any preceding group, including when a value CRC fails. -/
theorem crc_error (o : Origin l r) (admit : o.admitted) {before after : List Footer.RowGroup} {g : Footer.RowGroup}
    (order : o.metadata.rowGroups = before ++ g :: after) {done : List (List Row)}
    (earlier : List.Forall₂ o.Group before done) {b : Binding}
    (h : Local o.names o.footer.start g b) (side : Side)
    (first : side = .value → ∃ ks, Chunk .key o.bytes (leaf l.file b.keys) ks)
    {pos pages : Nat} (completePages : Before side o.bytes (leaf l.file (b.span side)) (b.span side).start pos pages)
    (room : pages < l.file.framing.maxPages) (atPage : pos < (b.span side).stop) {f : Page.Frame} {i : Page.DataV2}
    (wire : Page.HeaderWire.WireFrame l.file.framing o.bytes (b.span side) pos f)
    (kind : f.value.kind = .dataV2 i) (plain : i.encoding = 0)
    (sizes : f.value.uncompressedSize = f.value.compressedSize)
    (cap : f.value.compressedSize ≤ l.file.page.maxBodyBytes) {digest : UInt32}
    (declared : f.value.crc = some digest)
    (wrong : Compression.crc32Spec (Page.Checksum.payloadBytes o.bytes f).toList ≠ digest) :
    done.length = before.length ∧
      convert r l t n o.bytes = .error (.input (.reading (.group before.length
        (.pair (.page side pos (.checksum (.mismatch digest
          (Compression.crc32Spec (Page.Checksum.payloadBytes o.bytes f).toList)))))) done)) :=
  ⟨earlier.length_eq.symm, input_error (ToArrow.crc_error o admit order earlier h side first
    completePages room atPage wire kind plain sizes cap declared wrong)⟩

theorem absent (o : Origin l r) (bound : o.admitted) (none_ : o.metadata.rowGroups = [])
    (fit : StreamWriter.Fits t n o.names.outer []) :
    convert r l t n o.bytes = .ok (StreamWriter.bytes o.names.outer []) := by
  rw [convert, (ToArrow.absent o bound none_).1, encode_events, (StreamWriter.readback fit).1]
  rfl

variable (f : File l r) (bound : f.toOrigin.admitted)
include bound

theorem duplicate (bad : ¬ Admitted f.parts) :
    convert r l t n f.bytes = .error (.input .duplicate) :=
  input_error ((ToArrow.duplicate_iff f bound).mpr bad)

theorem convert_iff {out : KBytes} :
    convert r l t n f.bytes = .ok out ↔
      Admitted f.parts ∧ StreamWriter.Fits t n f.names.outer f.parts ∧
        out = StreamWriter.bytes f.names.outer f.parts :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.Bridge.convert_iff f bound

/-- Also transfers the writer's exact indexed refusals. -/
theorem checked (ok : Admitted f.parts) :
    convert r l t n f.bytes = (StreamWriter.emit t n f.names.outer f.parts).mapError .target := by
  rw [convert, (ToArrow.eos f bound ok).1, encode_events]

theorem target_error (ok : Admitted f.parts) (short : ¬ StreamWriter.Fits t n f.names.outer f.parts) :
    ∃ cause, convert r l t n f.bytes = .error (.target cause) :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.Bridge.target_error f bound ok short

/-- The wire binds the nonempty original name to the canonical Map field.
Its terminal envelope ends at the byte length of this very output. -/
theorem roundtrip (ok : Admitted f.parts) (fit : StreamWriter.Fits t n f.names.outer f.parts) :
    let name := f.names.outer
    let out := StreamWriter.bytes name f.parts
    convert r l t n f.bytes = .ok out ∧
      Wire t out name (SchemaWriter.size name.utf8ByteSize) (StreamWriter.cursor name f.parts)
        (StreamWriter.batches name f.parts) ∧
      Ipc.read t out = .ok ⟨name, f.parts, ok⟩ ∧
      (Ipc.read t out).map Logical.events = .ok (ToArrow.read r l f.bytes) :=
  ⟨(convert_iff f bound).mpr ⟨ok, fit, rfl⟩, StreamWriter.wire fit, (StreamWriter.typed fit ok).1,
    Ipc.agreement (StreamWriter.wire fit) f bound rfl (StreamWriter.observations _ _).1 ok⟩

theorem budgets (fit : StreamWriter.Fits t n f.names.outer f.parts) :
    let out := StreamWriter.bytes f.names.outer f.parts
    f.parts.length ≤ l.maxGroups ∧ StreamWriter.rowCount f.parts ≤ l.maxRows ∧
      (f.parts.map (fun rs => 2 * leafSlots rs)).sum ≤ l.maxSlots ∧
      StreamWriter.PerRecord t n f.parts ∧ out.len = StreamWriter.byteSize f.names.outer f.parts ∧
      out.len ≤ t.maxBytes ∧ f.parts.length ≤ t.record.ipc.batches ∧
      StreamWriter.rowCount f.parts ≤ t.record.totalRows ∧ StreamWriter.entryCount f.parts ≤ t.record.totalChildren :=
  let limits := MapFile.V2Plain.bounds f bound
  ⟨limits.1, limits.2.1, limits.2.2, fit.2, StreamWriter.extent _ _, StreamWriter.budgets fit⟩

omit bound in
/-- Physical cuts coincide with the original footer, including zero rows.
ToArrow.cuts gives the same counts for the typed trace. -/
theorem cuts :
    (groups (StreamWriter.batches f.names.outer f.parts)).map List.length =
      f.metadata.rowGroups.map (·.numRows.toNat) := by
  rw [(StreamWriter.observations _ _).1]
  exact (MapFile.V2Plain.counts f.toOrigin f.ordered).1

omit bound in
/-- At a declared zero-row ordinal both source siblings have frames
and the target retains the empty cut. -/
theorem empty_group (i : Nat) (hi : i < f.metadata.rowGroups.length)
    (zero : f.metadata.rowGroups[i].numRows = 0) :
    (groups (StreamWriter.batches f.names.outer f.parts))[i]? = some [] := by
  obtain ⟨hp, _, _, _, w⟩ := group_at f i hi
  rw [(StreamWriter.observations _ _).1, List.getElem?_eq_getElem hp, (zero_rows f.toOrigin w zero).1]

end Silmaril.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.Bridge

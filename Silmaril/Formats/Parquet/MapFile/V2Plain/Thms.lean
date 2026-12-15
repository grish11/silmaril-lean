module

public import Silmaril.Formats.Parquet.MapFile.V2Plain.Wire
public import Silmaril.Formats.Parquet.MapPage.V2Plain.Thms
import Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.Open
import Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.Group
import Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.File

/-! Original-byte sufficiency for one canonical INT32 MAP. The root policy
changes only how root repetition is admitted. No layout certificate is used. -/

public section

namespace Silmaril.Formats.Parquet.MapFile.V2Plain

open Silmaril.Relational

variable {l : Limits} {r : Root} (o : Origin l r)

theorem original_leaves {α : Type} (project : List (Nat × String) → Footer.PhysicalType → α) :
    Footer.schemaLeavesWith project l.file.snapshot.maxSchemaDepth o.metadata.schema =
      .ok [project [(1, o.names.outer), (2, "key_value"), (3, "key")] .int32,
        project [(1, o.names.outer), (2, "key_value"), (4, "value")] .int32] := by
  obtain ⟨_, w⟩ := o.wire
  rw [w.schema]
  exact Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.leaves project o.names o.depth

theorem footer_read (o : Origin l r) :
    Footer.readFooter l.file.snapshot.footer o.bytes = .ok (o.footer, o.metadata) :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.footer_read o

theorem opened (o : Origin l r) (size : o.bytes.length ≤ l.file.maxFileBytes) :
    ∃ snap, openFile l.file o.bytes = .ok (snap, o.names) ∧
      snap.bytes = o.bytes ∧ snap.footer = o.footer ∧ snap.metadata = o.metadata :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.opened o size

theorem open_eq (size : o.bytes.length ≤ l.file.maxFileBytes) :
    openSource r l o.bytes = if Fits l o.metadata.rowGroups then
      .ok ⟨signature o.names.outer, source l o.bytes o.footer.start o.names.outer o.metadata.rowGroups⟩
      else .error .budget :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.open_eq o size

theorem strict_refusal (size : o.bytes.length ≤ l.file.maxFileBytes)
    (required : o.names.explicitRoot = true) : readAll .strict l o.bytes = .error .shape :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.strict_refusal o size required

theorem short_file (src : Bytes) (short : l.file.maxFileBytes < src.length) :
    readAll r l src = .error .fileLimit :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.short_file src short

theorem short_budget (size : o.bytes.length ≤ l.file.maxFileBytes) (short : ¬ Fits l o.metadata.rowGroups) :
    readAll r l o.bytes = .error .budget := by
  rw [readAll, open_eq o size, ite_eq_right short]
  rfl

/-- Position in the original RowGroup list, including zero-row cuts. -/
theorem group_at (f : File l r) (i : Nat) (hi : i < f.metadata.rowGroups.length) :
    ∃ hp : i < f.parts.length, f.toOrigin.Group f.metadata.rowGroups[i] f.parts[i] :=
  ⟨f.ordered.length_eq ▸ hi, f.ordered.get hi _⟩

open MapPage.V2Plain (Pages Side Chunk)
export MapPage.V2Plain (last_wins missing_iff)

section
variable {g : Footer.RowGroup} {b : Binding} {rs : List Row}

theorem span {start : Nat} {path : List String} {c : Footer.ColumnChunk} {s : Footer.Span}
    (h : Column start path c s) : Page.columnSpan start c.metadata = some s :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.span h

theorem reconciled {o : Origin l r} {ks vs : Pages} (h : Paired o g b ks vs rs) :
    (leafSlots rs : Int) = b.key.metadata.numValues ∧ (leafSlots rs : Int) = b.value.metadata.numValues :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.reconciled h

theorem group_read (o : Origin l r) (w : o.Group g rs) :
    readGroup l.file o.bytes o.footer.start g = .ok rs ∧
      rs.length = g.numRows.toNat ∧ 2 * leafSlots rs = slotCount g :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.group_read o w

/-- Valid siblings can disagree on null versus empty or entry counts by row. -/
theorem alignment_error {ks vs : Pages} (h : Local o.names o.footer.start g b)
    (k : Chunk .key o.bytes (leaf l.file b.keys) ks) (v : Chunk .value o.bytes (leaf l.file b.values) vs)
    (different : (MapPage.V2Plain.rows ks).map MapPage.V2Plain.shape ≠
      (MapPage.V2Plain.rows vs).map MapPage.V2Plain.shape) :
    readGroup l.file o.bytes o.footer.start g = .error (.pair .alignment) :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.pair_error o h ((MapPage.V2Plain.shape_error k v).mpr different)

end

/-- Every complete group yields one batch. Collection concatenates its nested rows. -/
theorem eos (f : File l r) (admit : f.toOrigin.admitted) :
    Observes r l f.bytes f.names.outer f.parts .eos :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.eos f admit

theorem counts {gs : List Footer.RowGroup} {ps : List (List Row)} (hs : List.Forall₂ o.Group gs ps) :
    ps.map (fun p => p.length) = gs.map (·.numRows.toNat) ∧
    ps.map (fun p => 2 * leafSlots p) = gs.map slotCount :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.counts o hs

/-- Bounded output counts. Footer preflight is separate from per-page decoding limits. -/
theorem bounds (f : File l r) (admit : f.toOrigin.admitted) :
    f.parts.length ≤ l.maxGroups ∧ (f.parts.map (fun p => p.length)).sum ≤ l.maxRows ∧
      (f.parts.map (fun p => 2 * leafSlots p)).sum ≤ l.maxSlots :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.bounds f admit

/-- The complete group cuts account for the signed file-level row total. -/
theorem file_rows (f : File l r) :
    (f.parts.flatten.length : Int) = f.metadata.numRows :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.file_rows f

theorem batch (name : String) (ps : List Row) (i : Fin (signature name).width) :
    (AlignedColumns.ofRows (table name ps)).rowCount = ps.length ∧
      (AlignedColumns.ofRows (table name ps)).values i = ps :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.batch name ps i

/-- A declared zero-row chunk still requires at least one complete frame. -/
theorem zero_rows {g : Footer.RowGroup} {b : Binding} {ks vs : Pages} {rs : List Row}
    (w : Paired o g b ks vs rs) (zero : g.numRows = 0) :
    rs = [] ∧ ks ≠ [] ∧ vs ≠ [] ∧ MapPage.V2Plain.slots ks = [] ∧ MapPage.V2Plain.slots vs = [] :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.zero_rows o w zero

theorem absent (admit : o.admitted) (none_ : o.metadata.rowGroups = []) :
    Observes r l o.bytes o.names.outer [] .eos :=
  eos ⟨o, [], by rw [none_]; exact .nil⟩ admit

/-- A group error discards all pages in that group. This propagation law takes the error as input. -/
theorem prefix_error (admit : o.admitted) {before after : List Footer.RowGroup} {g : Footer.RowGroup}
    (order : o.metadata.rowGroups = before ++ g :: after) {done : List (List Row)}
    (earlier : List.Forall₂ o.Group before done) {err : Fault}
    (failed : readGroup l.file o.bytes o.footer.start g = .error err) :
    done.length = before.length ∧
      Observes r l o.bytes o.names.outer done (.readError (.group before.length err)) :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.prefix_error o admit order earlier failed

/-- A mismatching digest on the original stored body derives the indexed error without a decoder premise. -/
theorem crc_error (admit : o.admitted) {before after : List Footer.RowGroup} {g : Footer.RowGroup}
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
    Observes r l o.bytes o.names.outer done (.readError (.group before.length
      (.pair (.page side pos (.checksum (.mismatch digest
        (Compression.crc32Spec (Page.Checksum.payloadBytes o.bytes f).toList))))))) :=
  Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.crc_error o admit order earlier h side first completePages room
    atPage wire kind plain sizes cap declared wrong

end Silmaril.Formats.Parquet.MapFile.V2Plain

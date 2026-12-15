module

public import Silmaril.Formats.Parquet.ListFile.V2Plain.Wire
import Silmaril.Proofs.Formats.Parquet.ListFile.V2Plain.Open
import Silmaril.Proofs.Formats.Parquet.ListFile.V2Plain.Group
import Silmaril.Proofs.Formats.Parquet.ListFile.V2Plain.File

/-! Original-byte sufficiency for one nullable INT32 LIST. The root policy
changes only how root repetition is admitted. No layout certificate is used. -/

public section

namespace Silmaril.Formats.Parquet.ListFile.V2Plain

open Silmaril.Relational

variable {l : Limits} {r : Root} (o : Origin l r)

theorem original_leaf {α : Type} (project : List (Nat × String) → Footer.PhysicalType → α) :
    Footer.schemaLeavesWith project l.file.snapshot.maxSchemaDepth o.metadata.schema =
      .ok [project [(1, o.names.outer), (2, "list"), (3, "element")] .int32] := by
  obtain ⟨_, w⟩ := o.wire
  rw [w.schema]
  exact Silmaril.Proofs.Formats.Parquet.ListFile.V2Plain.leaf project o.names o.depth

theorem footer_read (o : Origin l r) :
    Footer.readFooter l.file.snapshot.footer o.bytes = .ok (o.footer, o.metadata) :=
  Silmaril.Proofs.Formats.Parquet.ListFile.V2Plain.footer_read o

theorem opened (o : Origin l r) (size : o.bytes.length ≤ l.file.maxFileBytes) :
    ∃ checked, ListFile.openFile l.file o.bytes = .ok checked ∧
      checked.snapshot.bytes = o.bytes ∧ checked.snapshot.footer = o.footer ∧
      checked.snapshot.metadata = o.metadata ∧ checked.shape = o.names.shape ∧ checked.limits = l.file :=
  Silmaril.Proofs.Formats.Parquet.ListFile.V2Plain.opened o size

theorem open_eq (size : o.bytes.length ≤ l.file.maxFileBytes) :
    openSource r l o.bytes = if Fits l o.metadata.rowGroups then
      .ok ⟨signature o.names.outer, source l o.bytes o.footer.start o.names.outer o.metadata.rowGroups⟩
      else .error .budget :=
  Silmaril.Proofs.Formats.Parquet.ListFile.V2Plain.open_eq o size

theorem strict_refusal (size : o.bytes.length ≤ l.file.maxFileBytes)
    (required : o.names.explicitRoot = true) : readAll .strict l o.bytes = .error .shape :=
  Silmaril.Proofs.Formats.Parquet.ListFile.V2Plain.strict_refusal o size required

theorem short_file (src : Bytes) (short : l.file.maxFileBytes < src.length) :
    readAll r l src = .error (.opening .fileLimit) :=
  Silmaril.Proofs.Formats.Parquet.ListFile.V2Plain.short_file src short

theorem short_budget (size : o.bytes.length ≤ l.file.maxFileBytes) (short : ¬ Fits l o.metadata.rowGroups) :
    readAll r l o.bytes = .error .budget := by
  rw [readAll, open_eq o size, ite_eq_right short]
  rfl

/-- Position in the original RowGroup list, including zero-row cuts. -/
theorem group_at (f : File l r) (i : Nat) (hi : i < f.metadata.rowGroups.length) :
    ∃ hp : i < f.parts.length, f.toOrigin.Group f.metadata.rowGroups[i] f.parts[i] :=
  ⟨f.ordered.length_eq ▸ hi, f.ordered.get hi _⟩

section
variable {caps : Limits} {g : Footer.RowGroup} {c : Footer.ColumnChunk} {s : Footer.Span}
variable {pos : Nat} {ps : Pages}

theorem span {n : Names} {start : Nat} (h : Local n start g c s) :
    Page.columnSpan start c.metadata = some s :=
  Silmaril.Proofs.Formats.Parquet.ListFile.V2Plain.span h

theorem group_read (o : Origin caps r) (w : o.Group g ps) :
    readGroup caps.file o.bytes o.footer.start g = .ok ps ∧
      groupSlots ps = (groupRows ps).flatMap ListPage.rowEvents ∧
      (groupRows ps).length = g.numRows.toNat ∧ (groupSlots ps).length = slotCount g :=
  Silmaril.Proofs.Formats.Parquet.ListFile.V2Plain.group_read o w

theorem page_error (o : Origin caps r) (h : Local o.names o.footer.start g c s)
    (before : Chain caps.file o.bytes s s.start pos ps)
    (room : ps.length < caps.file.framing.maxPages) (atPage : pos < s.stop)
    {reason : ListPage.V2Plain.Failure}
    (bad : ListPage.V2Plain.read caps.file.framing caps.file.page 0 o.bytes s pos = .error reason) :
    readGroup caps.file o.bytes o.footer.start g = .error (.page ps.length pos reason) :=
  Silmaril.Proofs.Formats.Parquet.ListFile.V2Plain.page_error o h before room atPage bad

end

/-- Every complete group yields one batch. Collection concatenates its nested rows. -/
theorem eos (f : File l r) (admit : f.toOrigin.admitted) :
    Observes r l f.bytes f.names.outer f.parts .eos :=
  Silmaril.Proofs.Formats.Parquet.ListFile.V2Plain.eos f admit

theorem counts {gs : List Footer.RowGroup} {ps : List Pages} (hs : List.Forall₂ o.Group gs ps) :
    ps.map (fun p => (groupRows p).length) = gs.map (·.numRows.toNat) ∧
    ps.map (fun p => (groupSlots p).length) = gs.map slotCount :=
  Silmaril.Proofs.Formats.Parquet.ListFile.V2Plain.counts o hs

/-- Bounded output counts. Footer preflight is separate from per-page decoding limits. -/
theorem bounds (f : File l r) (admit : f.toOrigin.admitted) :
    f.parts.length ≤ l.maxGroups ∧ (f.parts.map (fun p => (groupRows p).length)).sum ≤ l.maxRows ∧
      (f.parts.map (fun p => (groupSlots p).length)).sum ≤ l.maxSlots :=
  Silmaril.Proofs.Formats.Parquet.ListFile.V2Plain.bounds f admit

/-- The complete group cuts account for the signed file-level row total. -/
theorem file_rows (f : File l r) :
    ((f.parts.flatMap groupRows).length : Int) = f.metadata.numRows :=
  Silmaril.Proofs.Formats.Parquet.ListFile.V2Plain.file_rows f

theorem batch (name : String) (ps : Pages) (i : Fin (signature name).width) :
    (AlignedColumns.ofRows (table name ps)).rowCount = (groupRows ps).length ∧
      (AlignedColumns.ofRows (table name ps)).values i = groupRows ps :=
  Silmaril.Proofs.Formats.Parquet.ListFile.V2Plain.batch name ps i

/-- A declared zero-row chunk still requires at least one complete frame. -/
theorem zero_rows {g : Footer.RowGroup} {ps : Pages} (w : o.Group g ps) (zero : g.numRows = 0) :
    ps ≠ [] ∧ groupRows ps = [] ∧ groupSlots ps = [] :=
  Silmaril.Proofs.Formats.Parquet.ListFile.V2Plain.zero_rows o w zero

theorem absent (admit : o.admitted) (none_ : o.metadata.rowGroups = []) :
    Observes r l o.bytes o.names.outer [] .eos :=
  eos ⟨o, [], by rw [none_]; exact .nil⟩ admit

/-- A group error discards all pages in that group. This propagation law takes the error as input. -/
theorem prefix_error (admit : o.admitted) {before after : List Footer.RowGroup} {g : Footer.RowGroup}
    (order : o.metadata.rowGroups = before ++ g :: after) {done : List Pages}
    (earlier : List.Forall₂ o.Group before done) {err : Fault}
    (failed : readGroup l.file o.bytes o.footer.start g = .error err) :
    done.length = before.length ∧
      Observes r l o.bytes o.names.outer done (.readError (.group before.length err)) :=
  Silmaril.Proofs.Formats.Parquet.ListFile.V2Plain.prefix_error o admit order earlier failed

/-- A mismatching digest on the original stored body derives the indexed error without a decoder premise. -/
theorem crc_error (admit : o.admitted) {before after : List Footer.RowGroup} {g : Footer.RowGroup}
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
    Observes r l o.bytes o.names.outer done (.readError (.group before.length
      (.page ps.length pos (.checksum (.mismatch digest
        (Compression.crc32Spec (Page.Checksum.payloadBytes o.bytes f).toList)))))) :=
  Silmaril.Proofs.Formats.Parquet.ListFile.V2Plain.crc_error o admit order earlier h completePages room
    atPage wire kind plain sizes cap declared wrong

end Silmaril.Formats.Parquet.ListFile.V2Plain

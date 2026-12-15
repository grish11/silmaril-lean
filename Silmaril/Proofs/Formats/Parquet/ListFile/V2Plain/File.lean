module

public import Silmaril.Formats.Parquet.ListFile.V2Plain.Wire
import Silmaril.Proofs.Formats.Parquet.ListFile.V2Plain.Open
import Silmaril.Proofs.Formats.Parquet.ListFile.V2Plain.Group
import Silmaril.Formats.Parquet.Reader.Thms
import Silmaril.Formats.Parquet.ListPage.V2Plain.Thms
import all Silmaril.Formats.Parquet.ListFile.Defs

namespace Silmaril.Proofs.Formats.Parquet.ListFile.V2Plain

open Silmaril.Formats Parquet ListFile.V2Plain Silmaril.Relational

variable {l : Limits} {r : Root} (o : Origin l r)

private theorem allowed : ¬(r = .strict ∧ o.names.shape.root.repetition.isSome) := by
  rintro ⟨strict, explicit_⟩
  simp [Names.shape, o.root strict] at explicit_

public theorem open_eq (size : o.bytes.length ≤ l.file.maxFileBytes) :
    openSource r l o.bytes = if Fits l o.metadata.rowGroups then
      .ok ⟨signature o.names.outer, source l o.bytes o.footer.start o.names.outer o.metadata.rowGroups⟩
      else .error .budget := by
  obtain ⟨s, checked, _, footer, md, shape, _⟩ := opened o size
  simp only [openSource, checked, Except.mapError, bind, Except.bind, footer, md, shape, allowed o, ↓reduceIte]
  by_cases fit : Fits l o.metadata.rowGroups <;> simp [fit, Names.shape, pure, Except.pure]
  · rw [shape]; exact ⟨rfl, HEq.rfl⟩
  · rfl

public theorem strict_refusal (size : o.bytes.length ≤ l.file.maxFileBytes)
    (required : o.names.explicitRoot = true) : readAll .strict l o.bytes = .error .shape := by
  obtain ⟨_, checked, _, _, _, shape, _⟩ := opened o size
  simp [readAll, openSource, checked, shape, Names.shape, required, Except.mapError, bind, Except.bind]
  rfl

public theorem short_file (src : Bytes) (short : l.file.maxFileBytes < src.length) :
    readAll r l src = .error (.opening .fileLimit) := by
  simp [readAll, openSource, ListFile.openFile, ListFile.openFileFor, short, Except.mapError, bind, Except.bind]
  rfl

private def stream := source l o.bytes o.footer.start o.names.outer o.metadata.rowGroups

private theorem observes (admit : o.admitted) {ps : List Pages} {term : Arrow.Events.Termination Failure}
    (done : Reader.denoteGroups (stream o).readGroup (stream o).groups = (ps.map (table o.names.outer), term)) :
    Observes r l o.bytes o.names.outer ps term := by
  have op := open_eq o admit.1
  rw [ite_eq_left admit.2] at op
  change openSource _ _ _ = .ok ⟨signature _, stream o⟩ at op
  unfold Observes readAll
  rw [Reader.collect_readAll, op, Reader.readAll_opened, done]
  simp [Reader.denote, Except.map, done]

private theorem ordered_prefix {gs : List Footer.RowGroup} {ps : List Pages}
    (hs : List.Forall₂ o.Group gs ps) (tail : List Footer.RowGroup) (k : Nat) :
    let remaining := Reader.denoteGroups (stream o).readGroup (tail.zipIdx (k + gs.length))
    Reader.denoteGroups (stream o).readGroup ((gs ++ tail).zipIdx k) =
      (ps.map (table o.names.outer) ++ remaining.1, remaining.2) := by
  induction hs generalizing k with
  | nil => simp
  | @cons g xs gs ps here more ih =>
    have one : (stream o).readGroup (g, k) = .ok (table o.names.outer xs) := by
      simp [stream, source, (group_read o here).1, Except.map, Except.mapError]
    simp [List.zipIdx_cons, Reader.denoteGroups, one, ih, Nat.add_assoc, Nat.add_comm 1]

public theorem eos (f : File l r) (admit : f.toOrigin.admitted) :
    Observes r l f.bytes f.names.outer f.parts .eos := by
  apply observes f.toOrigin admit
  change Reader.denoteGroups _ (f.metadata.rowGroups.zipIdx 0) = _
  simpa [Reader.denoteGroups] using ordered_prefix f.toOrigin f.ordered [] 0

public theorem prefix_error (admit : o.admitted) {before after : List Footer.RowGroup} {g : Footer.RowGroup}
    (order : o.metadata.rowGroups = before ++ g :: after) {done : List Pages}
    (earlier : List.Forall₂ o.Group before done) {err : Fault}
    (failed : readGroup l.file o.bytes o.footer.start g = .error err) :
    done.length = before.length ∧
      Observes r l o.bytes o.names.outer done (.readError (.group before.length err)) := by
  refine ⟨earlier.length_eq.symm, observes o admit ?_⟩
  change Reader.denoteGroups _ (o.metadata.rowGroups.zipIdx 0) = _
  rw [order, ordered_prefix o earlier]
  simp [Reader.denoteGroups, List.zipIdx_cons, stream, source, failed, Except.mapError, Except.map]

public theorem counts {gs : List Footer.RowGroup} {ps : List Pages} (hs : List.Forall₂ o.Group gs ps) :
    ps.map (fun p => (groupRows p).length) = gs.map (·.numRows.toNat) ∧
    ps.map (fun p => (groupSlots p).length) = gs.map slotCount := by
  induction hs with
  | nil => exact ⟨rfl, rfl⟩
  | cons here _ ih =>
    obtain ⟨_, _, rows, slots⟩ := group_read o here
    simp [rows, slots, ih.1, ih.2]

private theorem sum_rows {gs : List Footer.RowGroup} {ps : List Pages}
    (order : List.Forall₂ o.Group gs ps) :
    (((ps.flatMap groupRows).length : Nat) : Int) = (gs.map (·.numRows)).sum := by
  induction order with
  | nil => rfl
  | cons here _ ih =>
    obtain ⟨_, _, _, _, _, rows, _⟩ := here
    simp only [List.flatMap_cons, List.length_append, Int.natCast_add, List.map_cons, List.sum_cons, rows, ih]

public theorem file_rows (f : File l r) :
    ((f.parts.flatMap groupRows).length : Int) = f.metadata.numRows :=
  (sum_rows f.toOrigin f.ordered).trans f.rows.symm

public theorem batch (name : String) (ps : Pages) (i : Fin (signature name).width) :
    (AlignedColumns.ofRows (table name ps)).rowCount = (groupRows ps).length ∧
      (AlignedColumns.ofRows (table name ps)).values i = groupRows ps := by
  simp [AlignedColumns.ofRows, table, Function.comp_def]

public theorem bounds (f : File l r) (admit : f.toOrigin.admitted) :
    f.parts.length ≤ l.maxGroups ∧ (f.parts.map (fun p => (groupRows p).length)).sum ≤ l.maxRows ∧
      (f.parts.map (fun p => (groupSlots p).length)).sum ≤ l.maxSlots := by
  obtain ⟨rows, slots⟩ := counts f.toOrigin f.ordered
  rw [← f.ordered.length_eq, rows, slots]
  exact admit.2

public theorem zero_rows {g : Footer.RowGroup} {ps : Pages} (w : o.Group g ps) (zero : g.numRows = 0) :
    ps ≠ [] ∧ groupRows ps = [] ∧ groupSlots ps = [] := by
  obtain ⟨_, events, rows, _⟩ := group_read o w
  have empty : groupRows ps = [] := List.length_eq_zero_iff.mp (by simp [rows, zero])
  refine ⟨?_, empty, by simp [events, empty]⟩
  obtain ⟨_, s, h, chain, _⟩ := w
  intro e
  have same {a b} (ch : Chain l.file o.bytes s a b []) : a = b := by cases ch; rfl
  have := same (e ▸ chain)
  have := h.interval
  omega

public theorem crc_error (admit : o.admitted) {before after : List Footer.RowGroup} {g : Footer.RowGroup}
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
        (Compression.crc32Spec (Page.Checksum.payloadBytes o.bytes f).toList)))))) := by
  have bad := ListPage.V2Plain.crc_mismatch (inside o h) wire kind plain sizes cap declared wrong
  exact (prefix_error o admit order earlier (page_error o h completePages room atPage bad)).2

end Silmaril.Proofs.Formats.Parquet.ListFile.V2Plain

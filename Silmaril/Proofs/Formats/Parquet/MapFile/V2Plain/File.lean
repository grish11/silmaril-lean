module

public import Silmaril.Formats.Parquet.MapFile.V2Plain.Wire
import Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.Open
import Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.Group
import Silmaril.Formats.Parquet.Reader.Thms
import Silmaril.Formats.Parquet.MapPage.V2Plain.Thms

namespace Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain

open Silmaril.Formats Parquet MapFile.V2Plain Silmaril.Relational

variable {l : Limits} {r : Root} (o : Origin l r)

private theorem allowed : ¬(r = .strict ∧ o.names.explicitRoot) := by
  rintro ⟨strict, explicit_⟩
  simp [o.root strict] at explicit_

public theorem open_eq (size : o.bytes.length ≤ l.file.maxFileBytes) :
    openSource r l o.bytes = if Fits l o.metadata.rowGroups then
      .ok ⟨signature o.names.outer, source l o.bytes o.footer.start o.names.outer o.metadata.rowGroups⟩
      else .error .budget := by
  obtain ⟨s, checked, _, footer, md⟩ := opened o size
  simp only [openSource, checked, bind, Except.bind, footer, md, allowed o, ↓reduceIte]
  by_cases fit : Fits l o.metadata.rowGroups <;> simp [fit, pure, Except.pure]
  · rfl

public theorem strict_refusal (size : o.bytes.length ≤ l.file.maxFileBytes)
    (required : o.names.explicitRoot = true) : readAll .strict l o.bytes = .error .shape := by
  obtain ⟨_, checked, _⟩ := opened o size
  simp [readAll, openSource, checked, required, bind, Except.bind]
  rfl

public theorem short_file (src : Bytes) (short : l.file.maxFileBytes < src.length) :
    readAll r l src = .error .fileLimit := by
  simp [readAll, openSource, openFile, short, bind, Except.bind]
  rfl

private def stream := source l o.bytes o.footer.start o.names.outer o.metadata.rowGroups

private theorem observes (admit : o.admitted) {ps : List (List Row)} {term : Arrow.Events.Termination Failure}
    (done : Reader.denoteGroups (stream o).readGroup (stream o).groups = (ps.map (table o.names.outer), term)) :
    Observes r l o.bytes o.names.outer ps term := by
  have op := open_eq o admit.1
  rw [ite_eq_left admit.2] at op
  change openSource _ _ _ = .ok ⟨signature _, stream o⟩ at op
  unfold Observes readAll
  rw [Reader.collect_readAll, op, Reader.readAll_opened, done]
  simp [Reader.denote, Except.map, done]

private theorem ordered_prefix {gs : List Footer.RowGroup} {ps : List (List Row)}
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
    (order : o.metadata.rowGroups = before ++ g :: after) {done : List (List Row)}
    (earlier : List.Forall₂ o.Group before done) {err : Fault}
    (failed : readGroup l.file o.bytes o.footer.start g = .error err) :
    done.length = before.length ∧
      Observes r l o.bytes o.names.outer done (.readError (.group before.length err)) := by
  refine ⟨earlier.length_eq.symm, observes o admit ?_⟩
  change Reader.denoteGroups _ (o.metadata.rowGroups.zipIdx 0) = _
  rw [order, ordered_prefix o earlier]
  simp [Reader.denoteGroups, List.zipIdx_cons, stream, source, failed, Except.mapError, Except.map]

public theorem counts {gs : List Footer.RowGroup} {ps : List (List Row)} (hs : List.Forall₂ o.Group gs ps) :
    ps.map (fun p => p.length) = gs.map (·.numRows.toNat) ∧
    ps.map (fun p => 2 * leafSlots p) = gs.map slotCount := by
  induction hs with
  | nil => exact ⟨rfl, rfl⟩
  | cons here _ ih =>
    obtain ⟨_, rows, slots⟩ := group_read o here
    simp [rows, slots, ih.1, ih.2]

private theorem sum_rows {gs : List Footer.RowGroup} {ps : List (List Row)}
    (order : List.Forall₂ o.Group gs ps) :
    (((ps.flatten).length : Nat) : Int) = (gs.map (·.numRows)).sum := by
  induction order with
  | nil => rfl
  | cons here _ ih =>
    obtain ⟨_, _, _, h⟩ := here
    have rows := h.rows
    simp only [List.flatten_cons, List.length_append, Int.natCast_add, List.map_cons, List.sum_cons, rows, ih]

public theorem file_rows (f : File l r) :
    ((f.parts.flatten).length : Int) = f.metadata.numRows :=
  (sum_rows f.toOrigin f.ordered).trans f.rows.symm

public theorem batch (name : String) (ps : List Row) (i : Fin (signature name).width) :
    (AlignedColumns.ofRows (table name ps)).rowCount = ps.length ∧
      (AlignedColumns.ofRows (table name ps)).values i = ps := by
  simp [AlignedColumns.ofRows, table, Function.comp_def]

public theorem bounds (f : File l r) (admit : f.toOrigin.admitted) :
    f.parts.length ≤ l.maxGroups ∧ (f.parts.map (fun p => p.length)).sum ≤ l.maxRows ∧
      (f.parts.map (fun p => 2 * leafSlots p)).sum ≤ l.maxSlots := by
  obtain ⟨rows, slots⟩ := counts f.toOrigin f.ordered
  rw [← f.ordered.length_eq, rows, slots]
  exact admit.2

open MapPage.V2Plain (Pages Side Chunk)

public theorem zero_rows {g : Footer.RowGroup} {b : Binding} {ks vs : Pages} {rs : List Row}
    (w : Paired o g b ks vs rs) (zero : g.numRows = 0) :
    rs = [] ∧ ks ≠ [] ∧ vs ≠ [] ∧ MapPage.V2Plain.slots ks = [] ∧ MapPage.V2Plain.slots vs = [] := by
  have rows := w.rows
  have empty : rs = [] := List.length_eq_zero_iff.mp (by omega)
  have ne {side : Side} {x : MapPage.V2Plain.Leaf} {ps : Pages} (h : Chunk side o.bytes x ps) : ps ≠ [] := by
    intro eq
    have stop := (MapPage.V2Plain.chunk h).2.2
    have := h.positive
    simp [eq] at stop
    omega
  exact ⟨empty, ne w.key, ne w.value, by simp [(MapPage.V2Plain.chunk w.key).2.1, w.keys, empty],
    by simp [(MapPage.V2Plain.chunk w.value).2.1, w.values, empty]⟩

public theorem crc_error (admit : o.admitted) {before after : List Footer.RowGroup} {g : Footer.RowGroup}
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
        (Compression.crc32Spec (Page.Checksum.payloadBytes o.bytes f).toList))))))) := by
  have interval : (b.span side).start < (b.span side).stop ∧ (b.span side).stop ≤ o.footer.start := by
    cases side
    · exact h.key.interval.2.2.2
    · exact h.value.interval.2.2.2
  have inside : (b.span side).stop ≤ o.bytes.length := by
    have := o.framed.stop
    have := o.framed.nonempty
    omega
  have bad := MapPage.V2Plain.crc_mismatch (side := side) (l := leaf l.file (b.span side))
    inside wire kind plain sizes cap declared wrong
  have failed := chunk_error (x := leaf l.file (b.span side)) interval.1 inside completePages room atPage bad
  refine (prefix_error o admit order earlier (pair_error o h ?_)).2
  cases side with
  | key =>
    simp only [Binding.span] at failed
    simp [MapPage.V2Plain.readPair, failed, bind, Except.bind]
  | value =>
    obtain ⟨_, k⟩ := first rfl
    simp only [Binding.span] at failed
    simp [MapPage.V2Plain.readPair, (MapPage.V2Plain.chunk k).1, failed, bind, Except.bind]

end Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain

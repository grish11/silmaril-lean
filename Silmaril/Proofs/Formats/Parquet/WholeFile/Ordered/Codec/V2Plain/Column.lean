module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Defs
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Page
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms
import Silmaril.Formats.Parquet.Page.Checksum.Thms
import all Silmaril.Formats.Parquet.FlatColumn.Defs

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain

open Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Formats.Parquet.WholeFile
open Silmaril.Formats.Parquet.WholeFile.Ordered.Codec
open Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain
open Int32ByteArrayGroup (Limits decodeByteArray)
open Int32ByteArrayGroup.V2Plain (ChunkFits)
open Plain.ByteArray.File (policy)
open FlatColumn (admitPage runPage pageSlots)

variable {limits : Limits} {snapshot : Snapshot.Checked} {index : Nat}
  {g : Footer.RowGroup} {c : Footer.ColumnChunk} {codec : ChunkCodec} {span : Footer.Span}

private theorem read_frames {α ε : Type} {decode : FlatColumn.DecodePage α ε}
    {sel : FlatColumn.Selection} (b : FlatColumn.Binding snapshot sel)
    {frames : List Page.Frame} {pages : List (List (Option α))}
    (atGroup : snapshot.groupAt index = some g) (atColumn : g.columns[b.columnOrdinal]? = some c)
    (path : c.metadata.pathInSchema = [sel.name]) (physical : c.metadata.physicalType = sel.physical)
    (values : c.metadata.numValues = g.numRows) (pin : c.metadata.codec = codec.profile.id)
    (extent : Page.columnSpan snapshot.footer.start c.metadata = some span)
    (fits : ChunkFits limits.column g c)
    (wire : Page.HeaderWire.ChunkFrames limits.column.framing snapshot.bytes span frames)
    (rows : pages.flatten.length = g.numRows.toNat)
    (each : List.Forall₂ (fun f xs => Page.Checksum.PayloadWithin snapshot.bytes f →
      admitPage (ε := ε) codec.profile limits.column policy sel.layout f.value = .ok () ∧
      xs.length = pageSlots f.value ∧ runPage codec.profile limits.column decode b.leaf c.metadata snapshot.bytes f = .ok xs)
      frames pages) :
    FlatColumn.readColumnFor codec.profile b limits.column policy decode index = .ok pages.flatten := by
  have tags : ¬ ∃ x ∈ c.metadata.encodings, x ≠ 0 ∧ x ≠ 3 := by
    rintro ⟨x, hx, a, h⟩
    exact (fits.encodings x hx).elim a h
  have locate : FlatColumn.locateChunk codec.profile limits.column policy sel
      b.leaf g c.metadata snapshot.footer.start = .ok span := by
    simp [FlatColumn.locateChunk, b.leafName, path, physical, values, pin,
      policy, fits.plain, tags, fits.dictionary, fits.index, Int.not_lt.mpr fits.stored,
      Int.not_lt.mpr fits.expanded, extent]
  let failure := fun (e : Page.Frame × Nat) =>
    FlatColumn.Error.page (ε := ε) index b.columnOrdinal sel.name e.2 e.1.header.start
  have walk (start i : Nat) (chain : Page.Chain span start span.stop frames) :
      ((frames.zipIdx i).forM fun e =>
        (admitPage codec.profile limits.column policy sel.layout e.1.value).mapError (failure e)) = .ok () ∧
      (frames.map (pageSlots ∘ Page.Frame.value)).sum = pages.flatten.length ∧
      ((frames.zipIdx i).mapM fun e =>
        (runPage codec.profile limits.column decode b.leaf c.metadata snapshot.bytes e.1).mapError (failure e)) =
          .ok pages := by
    have bound := wire.2.1
    clear wire rows
    induction each generalizing start i with
    | nil => exact ⟨rfl, rfl, rfl⟩
    | cons page _ ih =>
      cases chain with
      | cons here rest =>
        obtain ⟨ok, len, read⟩ := page (Page.Checksum.payloadWithin_of_frameWithin here bound)
        obtain ⟨admit, count, decoded⟩ := ih _ (i + 1) rest
        simp [List.zipIdx_cons, List.forM_cons, List.mapM_cons, ok, read, count, decoded, len]
        exact ⟨admit, rfl⟩
  obtain ⟨admitted, count, decoded⟩ := walk _ 0 wire.2.2.2.toChain
  dsimp only [failure, Except.mapError] at admitted decoded
  simp only [FlatColumn.readColumnFor, atGroup, atColumn, Nat.not_lt.mpr fits.rows, ↓reduceIte,
    locate, Page.HeaderWire.readChunk_wire wire, Except.mapError, bind, Except.bind,
    admitted, count, rows, ne_eq, not_true_eq_false, decoded, pure, Except.pure]

public theorem readBound_complete {field : String × Kind} (b : FlatColumn.Binding snapshot (Ordered.selection field))
    {xs : List (Option (Value field.2))}
    (atGroup : snapshot.groupAt index = some g) (atColumn : g.columns[b.columnOrdinal]? = some c)
    (path : c.metadata.pathInSchema = [field.1]) (physical : c.metadata.physicalType = field.2.physical)
    (rows : xs.length = g.numRows.toNat) (w : Column limits snapshot.bytes snapshot.footer.start g c field.2 xs) :
    readBound limits index ⟨field, b⟩ = .ok xs := by
  obtain ⟨count, fits, codec, span, frames, pages, pin, extent, wire, slots, rfl⟩ := w
  have selected : chunkCodec snapshot index b.columnOrdinal = .ok codec := by
    simp only [chunkCodec, atGroup, atColumn, pin]
    cases codec <;> rfl
  obtain ⟨name, k⟩ := field
  cases k with
  | int32 layout =>
    have decoded := read_frames (decode := decodeInt32 limits layout codec)
      b atGroup atColumn path physical count pin extent fits wire rows (List.Forall₂.imp (fun f vs h within =>
        run_int32 h.1 h.2.2.1 h.2.1 within b.leafRepetition) slots)
    simp only [readBound, selected, decoded, bind, Except.bind, Except.mapError]
    rfl
  | byteArray layout =>
    have decoded := read_frames (decode := decodeByteArray limits layout)
      b atGroup atColumn path physical count pin extent fits wire rows (List.Forall₂.imp (fun f vs h within =>
        run_byteArray h.1 h.2.2.1 h.2.1 within b.leafRepetition pin h.2.2.2) slots)
    simp only [readBound, selected, decoded, bind, Except.bind, Except.mapError]
    rfl

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain

module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Sizes.Defs
import Silmaril.Formats.Parquet.RecursiveSchema.Repeated.Chunk.Thms
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Thms
import Silmaril.Formats.Parquet.Footer.Wire.Thms
import Silmaril.Formats.Parquet.Footer.Thms
import Silmaril.Prelude.Bytes.Digits.Thms
import Batteries.Data.List.Lemmas

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Sizes

open Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Formats.Parquet.WholeFile
open Ordered.Codec (ChunkCodec)
open Ordered.Codec.V2Plain Ordered.Codec.V2Plain.Sizes
open RecursiveSchema.Repeated.Chunk (storedChunkBytes rawChunkBytes chain_storedSize)
open Int32ByteArrayGroup (Limits)
open Page.HeaderWire (ChunkFrames readChunk_wire)

variable {k : Kind} {xs : List (Option (Value k))} {codec : ChunkCodec} {source : Bytes} {f : Page.Frame}

private theorem value_size {raw : List UInt8} (w : Values k raw xs) : raw.length = values k xs := by
  cases k with
  | int32 => exact FlatColumn.Expanded.plainInt32_length w
  | byteArray =>
    rw [w.1]
    simp [values, Int32ByteArrayGroup.V2Plain.ByteArray.slotWire, Plain.ByteArray.wire, List.length_flatMap,
      Plain.ByteArray.valueWire, Plain.ByteArray.encodedSize, KBytes.length_unpack]

private theorem values_append (ys : List (Option (Value k))) :
    values k (xs ++ ys) = values k xs + values k ys := by
  cases k with
  | int32 => simp [values, List.filterMap_append, Nat.mul_add]
  | byteArray =>
    change List (Option Bytes) at xs ys
    change Plain.ByteArray.encodedSize ((xs ++ ys).filterMap id) = _
    rw [List.filterMap_append]
    simp [values, Plain.ByteArray.encodedSize]

public theorem page_sizes (w : Slots codec source f k xs) :
    ∃ (i : Page.DataV2) (ds stored raw : List UInt8),
      f.value.kind = .dataV2 i ∧ i.repetitionBytes = 0 ∧ ds.length = levels f ∧
      (FlatColumn.frameBody source f).toList = ds ++ stored ∧
      PageBody.CodecSlice (ScalarPage.v2Codec codec.profile.id (some i.isCompressed))
        stored.length raw.length stored raw ∧ Values k raw xs ∧
      f.value.compressedSize = ds.length + stored.length ∧
      f.value.uncompressedSize = ds.length + raw.length ∧ raw.length = values k xs := by
  obtain ⟨i, _, ds, raw, kind, _, reps, _, _, _, _, body, vals⟩ := w
  obtain ⟨_, _, _, _, _, ver, c, u, size, suffix, split, cs, us, meaning⟩ := body
  cases ver
  refine ⟨i, ds.toList, suffix, raw, kind, reps, by simpa [levels, kind] using size,
    split, ⟨rfl, rfl, meaning⟩, vals, ?_, ?_, value_size vals⟩ <;> dsimp only at c u cs us <;> omega

variable {fs : List Page.Frame} {span : Footer.Span} {footerStart : Nat} {m : Footer.ColumnMetadata}
  {framing : Page.Limits}

public theorem stored_total (atSpan : Page.columnSpan footerStart m = some span)
    (w : ChunkFrames framing source span fs) : m.totalCompressedSize = (storedChunkBytes fs : Int) := by
  obtain ⟨start, stop, _⟩ := Footer.checkDataSpan_some_iff.mp atSpan
  have size := chain_storedSize w.2.2.2.toChain
  omega

public theorem expanded_iff (atSpan : Page.columnSpan footerStart m = some span)
    (w : ChunkFrames framing source span fs) :
    ExactExpanded framing source footerStart m ↔ m.totalUncompressedSize = (rawChunkBytes fs : Int) := by
  constructor
  · rintro ⟨_, _, pos, other, eq⟩
    cases Option.some.inj (pos.symm.trans atSpan)
    rw [other.unique w] at eq
    exact eq
  · exact fun eq => ⟨span, fs, atSpan, w, eq⟩

private theorem parts {pages : List (List (Option (Value k)))}
    (w : List.Forall₂ (fun f vs => Slots codec source f k vs) fs pages) :
    storedChunkBytes fs = overhead fs + encoded fs ∧ rawChunkBytes fs = overhead fs + values k pages.flatten := by
  induction w with
  | nil => cases k <;> exact ⟨rfl, rfl⟩
  | cons w _ ih =>
    obtain ⟨_, _, _, _, _, _, ds, _, _, _, c, u, len⟩ := page_sizes w
    simp only [storedChunkBytes, rawChunkBytes, overhead, encoded, List.map_cons, List.sum_cons,
      List.flatten_cons, values_append] at ih ⊢
    omega

variable {limits : Limits} {g : Footer.RowGroup} {c : Footer.ColumnChunk}

public theorem column_parts (w : Column limits source footerStart g c k xs)
    (atSpan : Page.columnSpan footerStart c.metadata = some span)
    (framed : ChunkFrames limits.column.framing source span fs) :
    storedChunkBytes fs = overhead fs + encoded fs ∧ rawChunkBytes fs = overhead fs + values k xs := by
  obtain ⟨_, _, codec, _, _, _, _, pos, other, pages, rfl⟩ := w
  cases Option.some.inj (pos.symm.trans atSpan)
  rw [other.unique framed] at pages
  exact parts (codec := codec) (source := source) (pages.imp fun _ _ h => h.1)

public theorem column_accounting (w : Column limits source footerStart g c k xs)
    (atSpan : Page.columnSpan footerStart c.metadata = some span)
    (framed : ChunkFrames limits.column.framing source span fs)
    (eq : ExactExpanded limits.column.framing source footerStart c.metadata) :
    Accounting limits.column.maxChunkBytes c.metadata fs k xs := by
  have stored := stored_total atSpan framed
  have expanded := (expanded_iff atSpan framed).mp eq
  obtain ⟨cs, us⟩ := column_parts w atSpan framed
  have ccap := w.2.1.stored
  have ucap := w.2.1.expanded
  exact ⟨stored, expanded, cs, us, by omega, by omega⟩

public theorem exactSizes_congr (a b : File limits) (bytes : a.bytes = b.bytes) :
    a.ExactSizes ↔ b.ExactSizes := by
  have parsed := Footer.readFooter_flat_wire (limits := limits.snapshot.footer) a.framed a.wire
  rw [bytes, Footer.readFooter_flat_wire (limits := limits.snapshot.footer) b.framed b.wire] at parsed
  obtain ⟨span, metadata⟩ := Prod.mk.inj (Except.ok.inj parsed.symm)
  rw [File.ExactSizes, File.ExactSizes, bytes, span, metadata]

public theorem accounted (file : File limits) (sizes : file.ExactSizes) : file.Accounted := by
  apply List.forall₂_of_length_eq_of_get file.ordered.length_eq
  intro j hj hj' i
  obtain ⟨c, at_, w⟩ := (file.ordered.get hj hj').2 i
  have eq := sizes _ (List.getElem_mem hj) _ (List.mem_of_getElem? at_)
  obtain ⟨_, span, fs, _, _, pos, framed, _⟩ := w.2.2
  exact ⟨c, span, fs, at_, pos, readChunk_wire framed, column_accounting w pos framed eq⟩

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Sizes

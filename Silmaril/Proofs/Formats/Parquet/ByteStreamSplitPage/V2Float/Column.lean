module

public import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Float.Defs
import Silmaril.Proofs.Formats.Parquet.ByteStreamSplitPage.V2Float.Page
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms
import all Silmaril.Formats.Parquet.FlatColumn.Defs
import all Silmaril.Formats.Parquet.MixedBooleanFloat.Defs

namespace Silmaril.Proofs.Formats.Parquet.ByteStreamSplitPage.V2Float

open Silmaril.Formats Silmaril.Formats.Parquet
open ByteStreamSplitPage.V2Float
open MixedBooleanFloat (floatPolicy decodeFloat DecodeError)

variable {l : ByteStreamSplitPage.Limits} {layout : FlatColumn.Layout}
  {s : Bytes} {span : Footer.Span} {fs : List Page.Frame} {pages : List (List (Option UInt32))}

public theorem readChunk_wire {framing : Page.Limits} {leaf : Footer.SchemaElement}
    (physical : leaf.physicalType = some .float) (arity : leaf.numChildren.getD 0 = 0)
    (framed : Page.HeaderWire.ChunkFrames framing s span fs)
    (slots : List.Forall₂ (FrameSlots l layout s) fs pages) :
    Page.readChunk framing s span = .ok fs ∧
    (fs.map (FlatColumn.pageSlots ∘ Page.Frame.value)).sum = pages.flatten.length ∧
    List.Forall₂ (fun f xs => ∃ a, FlatColumn.pageParameters layout 0 f.value = some a ∧
      ByteStreamSplitPage.decode leaf .float a l (FlatColumn.frameBody s f) = .ok ⟨.floatBits, xs⟩) fs pages := by
  refine ⟨Page.HeaderWire.readChunk_wire framed, ?_⟩
  clear framed
  induction slots with
  | nil => exact ⟨rfl, .nil⟩
  | cons first rest ih =>
    obtain ⟨count, decoded⟩ := decode_wire physical arity first
    exact ⟨by simp [count, ih.1], .cons decoded ih.2⟩

open FlatColumn (admitPage runPage)
open Int32ByteArrayGroup.V2Plain (dataSpan)

variable {col : FlatColumn.Limits} {m : Footer.ColumnMetadata}
  {e : Footer.SchemaElement} {xs : List (Option UInt32)}

private theorem mask_count (xs : List (Option UInt32)) :
    xs.countP Option.isNone = (xs.map Option.isSome).count false := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [ih]

private theorem page {f : Page.Frame} (physical : e.physicalType = some .float)
    (arity : e.numChildren.getD 0 = 0) (rep : e.repetition = some .optional)
    (kind : m.physicalType = .float) (codec : m.codec = 0)
    (w : FrameSlots (pageLimits col) .optional s f xs) :
    admitPage (ε := DecodeError) .uncompressed col floatPolicy .optional f.value = .ok () ∧
    runPage .uncompressed col (decodeFloat col) e m s f = .ok xs := by
  obtain ⟨len, a, params, read⟩ := decode_wire physical arity w
  have call : decodeFloat col e m f.value (FlatColumn.frameBody s f) = .ok xs := by
    unfold decodeFloat
    rw [codec, params, kind]
    dsimp only
    unfold pageLimits at read
    simp [MixedBooleanFloat.scalarLimits, read, Except.mapError, bind, Except.bind, pure, Except.pure]
  obtain ⟨defs, _, flag, hdr, _, _, _, _, cap, _, run, rows, _⟩ := w.sections
  have nulls : (xs.map Option.isSome).count false ≤ xs.length := by
    rw [← mask_count]; exact List.countP_le_length
  simp only [List.length_map, pageLimits] at cap run rows
  constructor
  · simp [admitPage, floatPolicy, FlatColumn.pageParameters, hdr, Nat.not_lt.mpr cap,
      Nat.not_lt.mpr rows, Nat.not_le.mpr run, Nat.not_lt.mpr nulls, pure, Except.pure]
    omega
  have checked : FlatColumn.wrongNullCount e f.value xs = false := by
    simp [FlatColumn.wrongNullCount, hdr, mask_count, rep]
  simp [runPage, FlatColumn.pageChecksum, call, checked, len, Except.mapError, bind, Except.bind]

private theorem walk {ps : List (List (Option UInt32))}
    (physical : e.physicalType = some .float) (arity : e.numChildren.getD 0 = 0)
    (rep : e.repetition = some .optional) (kind : m.physicalType = .float) (codec : m.codec = 0)
    (slots : List.Forall₂ (FrameSlots (pageLimits col) .optional s) fs ps)
    {ε : Type} (failure : Page.Frame × Nat → FlatColumn.PageError DecodeError → ε) (i : Nat) :
    ((fs.zipIdx i).forM fun t =>
      (admitPage .uncompressed col floatPolicy .optional t.1.value).mapError (failure t)) = .ok () ∧
    ((fs.zipIdx i).mapM fun t =>
      (runPage .uncompressed col (decodeFloat col) e m s t.1).mapError (failure t)) = .ok ps := by
  induction slots generalizing i with
  | nil => exact ⟨rfl, rfl⟩
  | cons w _ ih =>
    obtain ⟨accepted, read⟩ := page physical arity rep kind codec w
    obtain ⟨admits, reads⟩ := ih (i + 1)
    simp [List.zipIdx_cons, List.forM_cons, List.mapM_cons, accepted, read, reads]
    exact ⟨admits, rfl⟩

public theorem column {sn : Snapshot.Checked} {name : String}
    (b : FlatColumn.Binding sn ⟨name, .float, .optional⟩) {j : Nat} {g : Footer.RowGroup} {c : Footer.ColumnChunk}
    (arity : b.leaf.numChildren.getD 0 = 0)
    (atGroup : sn.groupAt j = some g) (atColumn : g.columns[b.columnOrdinal]? = some c)
    (path : c.metadata.pathInSchema = [name]) (physical : c.metadata.physicalType = .float)
    (bounds : Footer.ColumnBounds sn.footer.start c)
    (w : Chunk col sn.bytes g c.metadata xs) :
    FlatColumn.readColumn b col floatPolicy (decodeFloat col) j = .ok xs ∧
      FlatColumn.ColumnWireWith .uncompressed b col (fun _ => FrameSlots (pageLimits col) .optional) j g xs := by
  have rows := w.length
  have interval := bounds.2.2.1
  simp only [w.dictionary, Option.getD_none, Footer.DataInterval] at interval
  have extent : Page.columnSpan sn.footer.start c.metadata = some (dataSpan c.metadata) := by
    simp [Page.columnSpan, w.dictionary, Footer.checkDataSpan, interval, dataSpan]
  have tags : ¬ ∃ x ∈ c.metadata.encodings, x ≠ 9 ∧ x ≠ 3 := by
    rintro ⟨x, hx, a, h⟩
    exact (w.tags x hx).elim a h
  have locate : FlatColumn.locateChunk .uncompressed col floatPolicy ⟨name, .float, .optional⟩
      b.leaf g c.metadata sn.footer.start = .ok (dataSpan c.metadata) := by
    simp [FlatColumn.locateChunk, b.leafName, path, physical, w.count, w.codec, FlatColumn.CodecProfile.id,
      Payload.Codec.id, floatPolicy, w.declared, tags, w.dictionary, w.index, Int.not_lt.mpr w.stored,
      Int.not_lt.mpr w.expanded, extent]
  obtain ⟨fs, parts, chain, slots, rfl⟩ := w.pages
  obtain ⟨framed, count, _⟩ := readChunk_wire b.leafPhysical arity chain slots
  refine ⟨?_, c, dataSpan c.metadata, fs, parts, atGroup, atColumn, ?_, physical, w.count, w.codec,
    extent, framed, count.trans rows, slots, rfl, rows⟩
  swap
  · rw [b.leafName]; exact path
  let failure := fun (e : Page.Frame × Nat) =>
    FlatColumn.Error.page (ε := DecodeError) j b.columnOrdinal name e.2 e.1.header.start
  obtain ⟨admitted, decoded⟩ := walk b.leafPhysical arity b.leafRepetition physical w.codec slots failure 0
  dsimp only [failure, Except.mapError] at admitted decoded
  simp only [FlatColumn.readColumn, FlatColumn.readColumnFor, atGroup, atColumn, Nat.not_lt.mpr w.rows, ↓reduceIte,
    locate, framed, Except.mapError, bind, Except.bind, admitted, count, rows, ne_eq, not_true_eq_false,
    decoded, pure, Except.pure]

end Silmaril.Proofs.Formats.Parquet.ByteStreamSplitPage.V2Float

module

public import Silmaril.Formats.Parquet.DeltaPage.V2Bytes.Defs
import Silmaril.Proofs.Formats.Parquet.DeltaPage.V2Bytes.Page
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms
import all Silmaril.Formats.Parquet.FlatColumn.Defs

namespace Silmaril.Proofs.Formats.Parquet.DeltaPage.V2Bytes

open Silmaril.Formats Silmaril.Formats.Parquet
open DeltaPage.V2Bytes

variable {l : DeltaPage.Limits} {layout : FlatColumn.Layout}
  {s : Bytes} {span : Footer.Span} {fs : List Page.Frame} {pages : List (List (Option Bytes))}

public theorem readChunk_wire {framing : Page.Limits}
    (framed : Page.HeaderWire.ChunkFrames framing s span fs)
    (slots : List.Forall₂ (FrameSlots l layout s) fs pages) :
    Page.readChunk framing s span = .ok fs ∧
    (fs.map (FlatColumn.pageSlots ∘ Page.Frame.value)).sum = pages.flatten.length ∧
    List.Forall₂ (fun f xs => ∃ a, FlatColumn.pageParameters layout 0 f.value = some a ∧
      DeltaPage.decode .byteArray a l (FlatColumn.frameBody s f) = .ok xs) fs pages := by
  refine ⟨Page.HeaderWire.readChunk_wire framed, ?_⟩
  clear framed
  induction slots with
  | nil => exact ⟨rfl, .nil⟩
  | cons first rest ih =>
    obtain ⟨count, decoded⟩ := decode_wire first
    exact ⟨by simp [count, ih.1], .cons decoded ih.2⟩

open FlatColumn (admitPage runPage)
open Int32ByteArrayGroup.V2Plain (dataSpan)

variable {col : FlatColumn.Limits} {m : Footer.ColumnMetadata}
  {e : Footer.SchemaElement} {xs : List (Option Bytes)}

private theorem mask_count (xs : List (Option Bytes)) :
    xs.countP Option.isNone = (xs.map Option.isSome).count false := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [ih]

private theorem page {f : Page.Frame} (rep : e.repetition = some layout.repetition)
    (codec : m.codec = 0) (w : FrameSlots l layout s f xs)
    (cap : f.value.compressedSize ≤ col.maxPageBytes) (rows : xs.length ≤ col.maxRows) :
    admitPage (ε := Option DeltaPage.Error) .uncompressed col policy layout f.value = .ok () ∧
    runPage .uncompressed col (decodePage l layout) e m s f = .ok xs := by
  obtain ⟨len, a, params, read⟩ := decode_wire w
  have call : decodePage l layout e m f.value (FlatColumn.frameBody s f) = .ok xs := by
    simp [decodePage, codec, params, read, Except.mapError]
  obtain ⟨raw, ⟨defs, flat, flag, hdr, _, schema, mask, _, _, _, run, _⟩, _⟩ := w
  have required (h : layout = .required) :
      defs.length = 0 ∧ (xs.map Option.isSome).count false = 0 ∧ xs.all Option.isSome = true := by
    subst layout
    have eq : flat = .required := Option.some.inj schema.symm
    subst flat
    obtain ⟨empty, present⟩ := mask
    refine ⟨by simp [empty], by rw [present]; simp [List.count_replicate], ?_⟩
    apply List.all_eq_true.mpr
    intro v mem
    have yes := List.mem_map_of_mem (f := Option.isSome) mem
    rw [present] at yes
    exact (List.mem_replicate.mp yes).2
  have nulls : (xs.map Option.isSome).count false ≤ xs.length := by
    rw [← mask_count]; exact List.countP_le_length
  simp only [hdr, List.length_map] at cap run
  constructor
  · simp [admitPage, policy, FlatColumn.pageParameters, hdr, Nat.not_lt.mpr cap,
      Nat.not_lt.mpr rows, Nat.not_le.mpr run, Nat.not_lt.mpr nulls]
    cases layout with
    | required => simp [(required rfl).1, (required rfl).2.1, pure, Except.pure]
    | optional => simp [show ¬ defs.length + raw.length < defs.length by omega, pure, Except.pure]
  have checked : FlatColumn.wrongNullCount e f.value xs = false := by
    simp only [FlatColumn.wrongNullCount, hdr, mask_count, rep]
    cases layout with
    | required => simp [(required rfl).2.2]
    | optional => simp [FlatColumn.Layout.repetition]
  simp [runPage, FlatColumn.pageChecksum, call, checked, len, Except.mapError, bind, Except.bind]

private theorem walk {fs : List Page.Frame} {ps : List (List (Option Bytes))}
    (rep : e.repetition = some layout.repetition) (codec : m.codec = 0)
    (slots : List.Forall₂ (fun f slots => FrameSlots l layout s f slots ∧
      f.value.compressedSize ≤ col.maxPageBytes) fs ps)
    (rows : ps.flatten.length ≤ col.maxRows)
    {ε : Type} (failure : Page.Frame × Nat → FlatColumn.PageError (Option DeltaPage.Error) → ε) (i : Nat) :
    ((fs.zipIdx i).forM fun t =>
      (admitPage .uncompressed col policy layout t.1.value).mapError (failure t)) = .ok () ∧
    ((fs.zipIdx i).mapM fun t =>
      (runPage .uncompressed col (decodePage l layout) e m s t.1).mapError (failure t)) = .ok ps := by
  induction slots generalizing i with
  | nil => exact ⟨rfl, rfl⟩
  | cons w _ ih =>
    simp only [List.flatten_cons, List.length_append] at rows
    obtain ⟨admit, read⟩ := page rep codec w.1 w.2 (by omega)
    obtain ⟨admits, reads⟩ := ih (by omega) (i + 1)
    simp [List.zipIdx_cons, List.forM_cons, List.mapM_cons, admit, read, reads]
    exact ⟨admits, rfl⟩

public theorem column {sn : Snapshot.Checked} {name : String}
    (b : FlatColumn.Binding sn ⟨name, .byteArray, layout⟩) {j : Nat} {g : Footer.RowGroup} {c : Footer.ColumnChunk}
    (atGroup : sn.groupAt j = some g) (atColumn : g.columns[b.columnOrdinal]? = some c)
    (path : c.metadata.pathInSchema = [name]) (physical : c.metadata.physicalType = .byteArray)
    (bounds : Footer.ColumnBounds sn.footer.start c)
    (w : Chunk col l sn.bytes layout g c.metadata xs) :
    FlatColumn.readColumn b col policy (decodePage l layout) j = .ok xs ∧
      FlatColumn.ColumnWireWith .uncompressed b col (fun _ => FrameSlots l layout) j g xs := by
  have rows := w.length
  have interval := bounds.2.2.1
  simp only [w.dictionary, Option.getD_none, Footer.DataInterval] at interval
  have extent : Page.columnSpan sn.footer.start c.metadata = some (dataSpan c.metadata) := by
    simp [Page.columnSpan, w.dictionary, Footer.checkDataSpan, interval, dataSpan]
  have tags : ¬ ∃ x ∈ c.metadata.encodings, x ≠ 7 ∧ x ≠ 3 := by
    rintro ⟨x, hx, a, h⟩
    exact (w.tags x hx).elim a h
  have locate : FlatColumn.locateChunk .uncompressed col policy ⟨name, .byteArray, layout⟩
      b.leaf g c.metadata sn.footer.start = .ok (dataSpan c.metadata) := by
    simp [FlatColumn.locateChunk, b.leafName, path, physical, w.count, w.codec, FlatColumn.CodecProfile.id,
      Payload.Codec.id, policy, w.declared, tags, w.dictionary, w.index, Int.not_lt.mpr w.stored,
      Int.not_lt.mpr w.expanded, extent]
  obtain ⟨fs, parts, chain, slots, rfl⟩ := w.pages
  obtain ⟨framed, count, _⟩ := readChunk_wire chain (List.Forall₂.imp (fun _ _ h => h.1) slots)
  refine ⟨?_, c, dataSpan c.metadata, fs, parts, atGroup, atColumn, ?_, physical, w.count, w.codec,
    extent, framed, count.trans rows, List.Forall₂.imp (fun _ _ h => h.1) slots, rfl, rows⟩
  swap
  · rw [b.leafName]; exact path
  let failure := fun (e : Page.Frame × Nat) =>
    FlatColumn.Error.page (ε := Option DeltaPage.Error) j b.columnOrdinal name e.2 e.1.header.start
  obtain ⟨admitted, decoded⟩ := walk b.leafRepetition w.codec slots (rows.symm ▸ w.rows) failure 0
  dsimp only [failure, Except.mapError] at admitted decoded
  simp only [FlatColumn.readColumn, FlatColumn.readColumnFor, atGroup, atColumn, Nat.not_lt.mpr w.rows, ↓reduceIte,
    locate, framed, Except.mapError, bind, Except.bind, admitted, count, rows, ne_eq, not_true_eq_false,
    decoded, pure, Except.pure]

end Silmaril.Proofs.Formats.Parquet.DeltaPage.V2Bytes

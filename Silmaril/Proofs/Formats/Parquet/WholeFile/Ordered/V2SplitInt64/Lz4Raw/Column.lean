module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Defs
import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int64.Lz4Raw.Thms
import all Silmaril.Formats.Parquet.FlatColumn.Defs

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw

open Silmaril.Formats Silmaril.Formats.Parquet
open WholeFile.Ordered.V2SplitInt64 (policy pageLimits decodePage DecodeError)
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw
open ByteStreamSplitPage.V2Int64.Lz4Raw (FrameSlots decode_wire readChunk_wire)
open FlatColumn (admitPage runPage)
open Int32ByteArrayGroup.V2Plain (dataSpan)

variable {layout : FlatColumn.Layout} {s : Bytes} {fs : List Page.Frame}
  {caps : PageCaps} {col : FlatColumn.Limits} {m : Footer.ColumnMetadata} {e : Footer.SchemaElement}
  {xs : List (Option Int64)}

private theorem mask_count (xs : List (Option Int64)) :
    xs.countP Option.isNone = (xs.map Option.isSome).count false := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [ih]

public theorem required_mask {f : Page.Frame} (w : FrameSlots (pageLimits col) layout s f xs)
    (req : layout = .required) : xs.all Option.isSome = true := by
  obtain ⟨_, ⟨_, flat, _, _, _, _, _, levels, mask, _⟩, _⟩ := w.sections
  subst layout
  have eq : flat = .required := Option.some.inj levels.symm
  subst flat
  apply List.all_eq_true.mpr
  intro v hv
  have yes := List.mem_map_of_mem (f := Option.isSome) hv
  rw [mask.2] at yes
  exact (List.mem_replicate.mp yes).2

private theorem page {f : Page.Frame} (physical : e.physicalType = some .int64)
    (arity : e.numChildren.getD 0 = 0) (rep : e.repetition = some layout.repetition)
    (kind : m.physicalType = .int64) (codec : m.codec = 7)
    (sizes : f.value.compressedSize ≤ caps.stored ∧ f.value.uncompressedSize ≤ caps.expanded)
    (w : FrameSlots (pageLimits col) layout s f xs) :
    admitPage (ε := DecodeError) .lz4Raw col policy layout f.value = .ok () ∧
    runPage .lz4Raw col (boundedPage caps col layout) e m s f = .ok xs := by
  obtain ⟨len, a, params, read⟩ := decode_wire physical arity w
  have call : boundedPage caps col layout e m f.value (FlatColumn.frameBody s f) = .ok xs := by
    simp [boundedPage, Nat.not_lt.mpr sizes.1, Nat.not_lt.mpr sizes.2, decodePage, codec, params, kind,
      read, Except.mapError, bind, Except.bind, pure, Except.pure]
  obtain ⟨_, ⟨defs, _, _, _, hdr, _, _, _, _, _, _, cap, output, run, rows, _⟩, _⟩ := w.sections
  have req (h : layout = .required) : defs.length = 0 ∧ (xs.map Option.isSome).count false = 0 := by
    obtain ⟨v2, _, _, tag, _, _, _, _, _, _, _, _, _, _, _, fields⟩ := w.extent
    rw [hdr] at tag
    cases Page.Kind.dataV2.inj tag
    exact fields h
  have nulls : (xs.map Option.isSome).count false ≤ xs.length := by
    rw [← mask_count]; exact List.countP_le_length
  simp only [List.length_map, pageLimits] at cap output run rows
  constructor
  · simp [admitPage, policy, FlatColumn.pageParameters, hdr, Nat.not_lt.mpr cap, Nat.not_lt.mpr output,
      Nat.not_lt.mpr rows, Nat.not_le.mpr run, Nat.not_lt.mpr nulls]
    cases layout with
    | optional => simp [pure, Except.pure]
    | required => simp [(req rfl).1, (req rfl).2, pure, Except.pure]
  have checked : FlatColumn.wrongNullCount e f.value xs = false := by
    simp only [FlatColumn.wrongNullCount, hdr, mask_count, rep]
    cases layout with
    | optional => simp [FlatColumn.Layout.repetition]
    | required => simp [required_mask w rfl]
  simp [runPage, FlatColumn.pageChecksum, call, checked, len, Except.mapError, bind, Except.bind]

private theorem walk {ps : List (List (Option Int64))}
    (physical : e.physicalType = some .int64) (arity : e.numChildren.getD 0 = 0)
    (rep : e.repetition = some layout.repetition) (kind : m.physicalType = .int64) (codec : m.codec = 7)
    (slots : List.Forall₂ (FrameSlots (pageLimits col) layout s) fs ps)
    (sizes : ∀ f ∈ fs, f.value.compressedSize ≤ caps.stored ∧ f.value.uncompressedSize ≤ caps.expanded)
    {ε : Type} (failure : Page.Frame × Nat → FlatColumn.PageError DecodeError → ε) (i : Nat) :
    ((fs.zipIdx i).forM fun t =>
      (admitPage .lz4Raw col policy layout t.1.value).mapError (failure t)) = .ok () ∧
    ((fs.zipIdx i).mapM fun t =>
      (runPage .lz4Raw col (boundedPage caps col layout) e m s t.1).mapError (failure t)) = .ok ps := by
  induction slots generalizing i with
  | nil => exact ⟨rfl, rfl⟩
  | cons w _ ih =>
    obtain ⟨accepted, read⟩ := page physical arity rep kind codec (sizes _ (.head _)) w
    obtain ⟨admits, reads⟩ := ih (fun f h => sizes f (.tail _ h)) (i + 1)
    simp [List.zipIdx_cons, List.forM_cons, List.mapM_cons, accepted, read, reads]
    exact ⟨admits, rfl⟩

public theorem column {sn : Snapshot.Checked} {name : String}
    (b : FlatColumn.Binding sn ⟨name, .int64, layout⟩) {j : Nat} {g : Footer.RowGroup} {c : Footer.ColumnChunk}
    (arity : b.leaf.numChildren.getD 0 = 0)
    (atGroup : sn.groupAt j = some g) (atColumn : g.columns[b.columnOrdinal]? = some c)
    (path : c.metadata.pathInSchema = [name]) (physical : c.metadata.physicalType = .int64)
    (bounds : Footer.ColumnBounds sn.footer.start c)
    (w : Chunk caps col sn.bytes layout g c.metadata xs) :
    FlatColumn.readColumnFor .lz4Raw b col policy (boundedPage caps col layout) j = .ok xs ∧
      FlatColumn.ColumnWireWith .lz4Raw b col (fun _ => FrameSlots (pageLimits col) layout) j g xs := by
  have rows := w.length
  have interval := bounds.2.2.1
  simp only [w.dictionary, Option.getD_none, Footer.DataInterval] at interval
  have extent : Page.columnSpan sn.footer.start c.metadata = some (dataSpan c.metadata) := by
    simp [Page.columnSpan, w.dictionary, Footer.checkDataSpan, interval, dataSpan]
  have tags : ¬ ∃ x ∈ c.metadata.encodings, x ≠ 9 ∧ x ≠ 3 := by
    rintro ⟨x, hx, a, h⟩
    exact (w.tags x hx).elim a h
  have locate : FlatColumn.locateChunk .lz4Raw col policy ⟨name, .int64, layout⟩
      b.leaf g c.metadata sn.footer.start = .ok (dataSpan c.metadata) := by
    simp [FlatColumn.locateChunk, b.leafName, path, physical, w.count, w.codec, FlatColumn.CodecProfile.id,
      Payload.Codec.id, policy, w.declared, tags, w.dictionary, w.index, Int.not_lt.mpr w.stored,
      Int.not_lt.mpr w.expanded, extent]
  obtain ⟨fs, parts, chain, slots, sizes, rfl⟩ := w.pages
  obtain ⟨framed, _, count, _⟩ := readChunk_wire b.leafPhysical arity chain slots
  refine ⟨?_, c, dataSpan c.metadata, fs, parts, atGroup, atColumn, ?_, physical, w.count, w.codec,
    extent, framed, count.trans rows, slots, rfl, rows⟩
  swap
  · rw [b.leafName]; exact path
  let failure := fun (e : Page.Frame × Nat) =>
    FlatColumn.Error.page (ε := DecodeError) j b.columnOrdinal name e.2 e.1.header.start
  obtain ⟨admitted, decoded⟩ := walk b.leafPhysical arity b.leafRepetition physical w.codec slots sizes failure 0
  dsimp only [failure, Except.mapError] at admitted decoded
  simp only [FlatColumn.readColumnFor, atGroup, atColumn, Nat.not_lt.mpr w.rows, ↓reduceIte,
    locate, framed, Except.mapError, bind, Except.bind, admitted, count, rows, ne_eq, not_true_eq_false,
    decoded, pure, Except.pure]

public theorem wrong_codec {sn : Snapshot.Checked} {name : String} {layout : FlatColumn.Layout}
    (b : FlatColumn.Binding sn ⟨name, .int64, layout⟩) (l : Limits)
    {j : Nat} {g : Footer.RowGroup} {c : Footer.ColumnChunk}
    (found : sn.groupAt j = some g) (rows : g.numRows.toNat ≤ l.column.maxRows)
    (atColumn : g.columns[b.columnOrdinal]? = some c) (path : c.metadata.pathInSchema = [name])
    (kind : c.metadata.physicalType = .int64) (count : c.metadata.numValues = g.numRows)
    (wrong : c.metadata.codec ≠ 7) :
    FlatColumn.readColumnFor .lz4Raw b l.column policy (boundedPage l.page l.column layout) j =
      .error (.column j b.columnOrdinal name (.codec c.metadata.codec)) := by
  simp [FlatColumn.readColumnFor, found, Nat.not_lt.mpr rows, atColumn,
    FlatColumn.locateChunk, b.leafName, path, kind, count, FlatColumn.CodecProfile.id,
    Payload.Codec.id, wrong, Except.mapError, bind, Except.bind]

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw

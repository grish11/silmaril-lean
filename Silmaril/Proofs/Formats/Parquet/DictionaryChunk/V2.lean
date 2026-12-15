module

public import Silmaril.Formats.Parquet.DictionaryChunk.V2.Defs
public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.Defs
import Silmaril.Formats.Parquet.DictionaryIndex.Thms
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Thms
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms
import Silmaril.Formats.Parquet.PageBody.Thms
import Silmaril.Formats.Parquet.ScalarPage.Thms
import Silmaril.Formats.Parquet.FlatPage.Thms

namespace Silmaril.Proofs.Formats.Parquet.DictionaryChunk.V2

open Silmaril.Formats Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.DictionaryChunk Silmaril.Formats.Parquet.DictionaryChunk.V2

variable {l : Limits} {s : Bytes} {layout : FlatPage.Layout} {d : Dictionary} {b : Block}

private theorem counts (xs : List (Option Int32)) :
    (xs.map Option.isSome).count true = (xs.filterMap id).length ∧
      (xs.filterMap id).length + xs.countP Option.isNone = xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => cases x <;> simp_all <;> omega

public theorem indices {entries : Array Int32} (w : b.Wire s layout entries) (fits : b.Fits l) :
    DictionaryIndex.readIndices l.indices (b.slots.filterMap id).length
      (.ofList (b.width :: b.runs)) = .ok b.indices ∧
    b.indices.length = (b.slots.filterMap id).length ∧ ∀ i ∈ b.indices, i < entries.size := by
  refine ⟨DictionaryIndex.readIndices_ok_iff.mpr ?_, ?_, ?_⟩
  · have := (counts b.slots).2
    have := fits.count
    exact ⟨by simpa using fits.bytes, b.width, b.runs, by simp, w.width, by omega, fits.values, w.ids⟩
  · simpa using congrArg List.length w.lookup
  · exact fun _ mem => DictionaryIndex.select_indices_lt (DictionaryIndex.select_ok_iff.mpr w.lookup) mem

private theorem prepare (w : b.Wire s layout d.entries) (fits : b.Fits l) :
    ScalarPage.prepareFor 8 (b.page layout).params l.scalar (body s b.frame) =
      .ok ⟨b.slots.map Option.isSome, .ofList (b.width :: b.runs)⟩ := by
  let p := (b.page layout).params
  have size : (body s b.frame).length = b.size := by
    rw [← Bytes.length_toList, w.payload, List.length_append, Bytes.length_toList]
    rfl
  have shape : p.schema.layout? = some layout := by cases layout <;> rfl
  have valid : ScalarPage.validateFor 8 p l.scalar (body s b.frame) = .ok layout := by
    simp [ScalarPage.validateFor, p, Block.page, size, Nat.not_le.mpr fits.size,
      Nat.not_lt.mpr fits.stored, Nat.not_lt.mpr fits.expanded, Nat.not_le.mpr fits.count,
      Nat.not_lt.mpr fits.slots] at shape ⊢
    rw [shape]
  have extent : b.definitions.length ≤ b.size := Nat.le_add_right _ _
  have split : ScalarPage.splitV2 p.sizes l.scalar.levels.bytes 0 b.definitions.length
      (body s b.frame) = .ok (b.definitions, b.width :: b.runs) :=
    ScalarPage.splitV2_ok_iff.mpr ⟨rfl, extent, extent, size, fits.levels, rfl, w.payload⟩
  have mask := FlatPage.readMask_ok_iff.mpr ⟨fits.count, fits.slots, fits.levels, w.mask⟩
  have codec : ScalarPage.v2Codec 0 (some b.isCompressed) = Payload.Codec.uncompressed.id := by
    cases b.isCompressed <;> rfl
  have len : (b.width :: b.runs).length = b.size - b.definitions.length := by simp [Block.size]
  have raw : Payload.decode (l.scalar.payloadBounds p.sizes b.definitions.length)
      (ScalarPage.v2Codec 0 (some b.isCompressed)) (b.width :: b.runs) = .ok (b.width :: b.runs) := by
    rw [codec]
    exact (PageBody.decode_specified_iff (codec := .uncompressed) trivial).mpr
      ⟨rfl, len, Nat.le_trans (Nat.sub_le _ _) fits.stored, len, Nat.le_trans (Nat.sub_le _ _) fits.expanded⟩
  obtain ⟨yes, total⟩ := counts b.slots
  have present : (b.slots.map Option.isSome).count true = b.slots.length - b.slots.countP Option.isNone := by omega
  change ScalarPage.prepareFor 8 p _ _ = _
  simp only [ScalarPage.prepareFor, valid, bind, Except.bind]
  change ScalarPage.prepareV2 p _ _ (b.slots.countP Option.isNone) b.slots.length 0
    b.definitions.length (some b.isCompressed) _ = _
  simp only [ScalarPage.prepareV2, show p.numValues = b.slots.length from rfl,
    show p.codec = 0 from rfl, show ¬ b.slots.length < b.slots.countP Option.isNone by omega,
    split, mask, present, raw, ne_eq, not_true_eq_false, ↓reduceIte,
    Except.mapError, bind, Except.bind, pure, Except.pure]

public theorem page (w : b.Wire s layout d.entries) (fits : b.Fits l) :
    Internal.admitData l layout (some d) b.frame = .ok (b.page layout) ∧
      Internal.decodePage l s (some d) (b.page layout) = .ok b.slots := by
  constructor
  · simp [Internal.admitData, Internal.dataParameters, w.header, Block.detail, Block.page,
      Nat.not_lt.mpr fits.stored, Nat.not_lt.mpr fits.expanded, bind, Except.bind]
  · have decode : DictionaryIndex.decode d.entries (b.page layout).params l.scalar l.indices
        (body s b.frame) = .ok b.slots := by
      apply DictionaryIndex.decode_ok_iff.mpr
      refine ⟨.inl rfl, _, b.indices, prepare w fits, ?_, rfl, w.lookup⟩
      simpa only [(counts b.slots).1] using (indices w fits).1
    change (DictionaryIndex.decode _ _ _ _ (body s b.frame)).mapError _ = _
    rw [decode]
    rfl

variable {footerStart rows : Nat} {field : FlatScan.Field} {column : Footer.ColumnMetadata}
  {span : Footer.Span} {blocks : List Block}

private theorem readDictionary (w : ColumnWire l s footerStart field rows column span d blocks) :
    Internal.readDictionary l s d.frame = .ok d := by
  obtain ⟨sorted, header⟩ := w.header
  have words := (FlatColumn.Expanded.plainInt32_iff_decode _ _).mp w.words
  simp only [Bytes.ofList_toList, Array.length_toList] at words
  simp [Internal.readDictionary, header, Nat.not_lt.mpr w.entryLimit, Nat.not_lt.mpr w.byteLimit,
    words, Except.mapError, bind, Except.bind, pure, Except.pure]

private theorem pages (wire : ∀ b ∈ blocks, b.Wire s layout d.entries)
    (fits : ∀ b ∈ blocks, b.Fits l) :
    let data := blocks.map (·.page layout)
    (blocks.map Block.frame).mapM (fun f => Internal.admitData l layout (some d) f) = .ok data ∧
    data.mapM (Internal.decodePage l s (some d)) = .ok (blocks.map Block.slots) ∧
    (data.map (·.params.numValues)).sum = (blocks.flatMap Block.slots).length ∧
    (layout = .required → (blocks.flatMap Block.slots).any Option.isNone = false) := by
  induction blocks with
  | nil => simp [pure, Except.pure]
  | cons b bs ih =>
    have here := wire b (by simp)
    obtain ⟨admit, read⟩ := page here (fits b (by simp))
    obtain ⟨more, rest, sum, required⟩ := ih (fun c h => wire c (.tail _ h)) (fun c h => fits c (.tail _ h))
    simp only [List.map_cons, List.mapM_cons, admit, read, more, rest, bind, Except.bind,
      pure, Except.pure, List.sum_cons, List.flatMap_cons, List.length_append,
      show (b.page layout).params.numValues = b.slots.length from rfl, sum, true_and]
    intro req
    have mask := here.mask
    rw [req] at mask
    have absent : b.slots.any Option.isNone = false := by
      apply List.any_eq_false.mpr
      intro x mem
      have yes := List.mem_map_of_mem (f := Option.isSome) mem
      rw [mask.2] at yes
      cases x <;> simp_all
    simp [absent, required req]

private theorem span_eq (w : ColumnWire l s footerStart field rows column span d blocks) :
    Page.columnSpan footerStart column = some span := by
  obtain ⟨_, _, _, _, _, _⟩ := w.frames.within
  have := w.start
  have := w.stop
  unfold Page.columnSpan Footer.checkDataSpan
  rw [w.leading, w.stored, Option.getD_some]
  split
  · congr 1
    cases span
    simp; omega
  · omega

public theorem read (w : ColumnWire l s footerStart field rows column span d blocks) :
    DictionaryChunk.read l s footerStart field rows column =
      .ok ⟨span, some d, blocks.map (·.page field.layout)⟩ := by
  have first : (blocks.map Block.frame).head?.map (fun f => (f.header.start : Int)) =
      some column.dataPageOffset := by
    cases blocks with
    | nil => exact (w.nonempty rfl).elim
    | cons b bs =>
      have chain := w.frames.data
      simp only [List.map_cons] at chain
      generalize span.stop = stop at chain
      cases chain with
      | cons h _ => simp [h.within.headerStart, w.firstData]
  obtain ⟨sorted, header⟩ := w.header
  obtain ⟨admitted, _, total, _⟩ := pages w.data w.dataLimits
  simp only [DictionaryChunk.read, Internal.readCore, w.path, w.physical, w.codec, w.count,
    Nat.not_lt.mpr w.rowLimit, w.noIndex, Option.isSome_none, Bool.false_eq_true, span_eq w,
    Page.HeaderWire.readChunk_dictionary w.frames, Except.mapError, bind, Except.bind,
    Internal.admit, Internal.splitLeading, header, w.leading, Option.map_some, w.frames.within.headerStart,
    first, Option.isNone_none, Option.mapM, readDictionary w, Functor.map, Except.map, admitted,
    total, w.total, ne_eq, not_true_eq_false, ↓reduceIte]

public theorem scanColumn (w : ColumnWire l s footerStart field rows column span d blocks) :
    DictionaryChunk.scanColumn l s footerStart field rows column = .ok (blocks.flatMap Block.slots) := by
  have opened := read w
  unfold DictionaryChunk.read at opened
  obtain ⟨_, decoded, _, required⟩ := pages w.data w.dataLimits
  have noNull : ¬ (field.layout = .required ∧ (blocks.flatMap Block.slots).any Option.isNone) := by
    rintro ⟨req, bad⟩
    simp [required req] at bad
  simp only [DictionaryChunk.scanColumn, Internal.scanColumnCore, opened, decoded, bind, Except.bind,
    show (blocks.map Block.slots).flatten = blocks.flatMap Block.slots from rfl,
    w.total, ne_eq, not_true_eq_false, ↓reduceIte, noNull]

public theorem readColumn {limits : Snapshot.FlatInt32Dictionary.Limits} {chunk : Footer.ColumnChunk}
    (w : ColumnWire limits.dictionary s footerStart field rows chunk.metadata span d blocks) :
    ∃ values, Snapshot.FlatInt32Dictionary.Internal.readColumn limits s footerStart field rows chunk =
      .ok values ∧ values.cells.toList = blocks.flatMap Block.slots := by
  let xs := blocks.flatMap Block.slots
  have size : xs.toArray.size = rows := by simpa [xs] using w.total
  refine ⟨⟨xs.toArray, size⟩, ?_, by simp [xs]⟩
  simp [Snapshot.FlatInt32Dictionary.Internal.readColumn, w.path, w.physical, w.count, w.codec,
    w.leading, scanColumn w, w.total, Except.mapError, bind, Except.bind, xs]

end Silmaril.Proofs.Formats.Parquet.DictionaryChunk.V2

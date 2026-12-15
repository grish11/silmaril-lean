module

public import Silmaril.Formats.Parquet.DictionaryChunk.V2.Fallback.Defs
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Thms
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms
import Silmaril.Formats.Parquet.PageBody.Thms
import Silmaril.Formats.Parquet.ScalarPage.Thms
import Silmaril.Formats.Parquet.FlatPage.Thms

namespace Silmaril.Proofs.Formats.Parquet.DictionaryChunk.V2.Fallback

open Silmaril.Formats Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.DictionaryChunk
open Silmaril.Formats.Parquet.DictionaryChunk.V2.Fallback (Leading)

variable {l : Limits} {s : Bytes} {layout : FlatPage.Layout} {d : Dictionary}

public theorem counts (xs : List (Option Int32)) :
    (xs.map Option.isSome).count true = (xs.filterMap id).length ∧
      (xs.filterMap id).length + xs.countP Option.isNone = xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => cases x <;> simp_all <;> omega

/-- Both encodings have the same raw definitions and V2 size checks. -/
private theorem prepareBody {xs : List (Option Int32)} {defs : Bytes} {suffix out : List UInt8} {f : Page.Frame}
    (codec : Payload.Codec) (tag : Int) (flag : Bool)
    (supported : codec = .uncompressed ∨ codec = .snappy)
    (wire : PageBody.Expands (if flag then codec else .uncompressed) suffix out)
    (payload : (body s f).toList = defs.toList ++ suffix)
    (levels : FlatPage.MaskWire layout xs.length defs (xs.map Option.isSome))
    (small : defs.length + suffix.length < 2 ^ 31)
    (outSmall : defs.length + out.length < 2 ^ 31)
    (stored : defs.length + suffix.length ≤ l.scalar.compressedBytes)
    (expanded : defs.length + out.length ≤ l.scalar.uncompressedBytes)
    (count : xs.length < Hybrid.runLimit) (slots : xs.length ≤ l.scalar.levels.values)
    (cap : defs.length ≤ l.scalar.levels.bytes) :
    let n := defs.length + suffix.length
    let k := defs.length + out.length
    let p : ScalarPage.Parameters :=
      ⟨⟨n, k⟩, ⟨0, if layout == .required then 0 else 1⟩, xs.length, codec.id, tag,
        .v2 (xs.countP Option.isNone) xs.length 0 defs.length (some flag)⟩
    ScalarPage.prepareFor tag p l.scalar (body s f) = .ok ⟨xs.map Option.isSome, .ofList out⟩ := by
  intro n k p
  have size : (body s f).length = n := by
    rw [← Bytes.length_toList, payload, List.length_append, Bytes.length_toList]
  have shape : p.schema.layout? = some layout := by cases layout <;> rfl
  have valid : ScalarPage.validateFor tag p l.scalar (body s f) = .ok layout := by
    simp [ScalarPage.validateFor, p, n, k, size, Nat.not_le.mpr small, Nat.not_le.mpr outSmall,
      Nat.not_lt.mpr stored, Nat.not_lt.mpr expanded, Nat.not_le.mpr count,
      Nat.not_lt.mpr slots] at shape ⊢
    rw [shape]
  have extent : defs.length ≤ n := Nat.le_add_right _ _
  have split : ScalarPage.splitV2 p.sizes l.scalar.levels.bytes 0 defs.length
      (body s f) = .ok (defs, suffix) :=
    ScalarPage.splitV2_ok_iff.mpr ⟨rfl, extent, Nat.le_add_right _ _, size, cap, rfl, payload⟩
  have mask := FlatPage.readMask_ok_iff.mpr ⟨count, slots, cap, levels⟩
  have len : suffix.length = n - defs.length := by simp [n]
  have len' : out.length = k - defs.length := by simp [k]
  have decode (c : Payload.Codec) (ok : c = .uncompressed ∨ c = .snappy)
      (expands : PageBody.Expands c suffix out) :
      Payload.decode (l.scalar.payloadBounds p.sizes defs.length) c.id suffix = .ok out := by
    rcases ok with rfl | rfl
    · exact (PageBody.decode_specified_iff (codec := .uncompressed) trivial).mpr
        ⟨expands, len, Nat.le_trans (Nat.sub_le _ _) stored, len', Nat.le_trans (Nat.sub_le _ _) expanded⟩
    · exact PageBody.decode_snappy_iff.mpr
        ⟨expands, len, Nat.le_trans (Nat.sub_le _ _) stored, len', Nat.le_trans (Nat.sub_le _ _) expanded⟩
  have raw : Payload.decode (l.scalar.payloadBounds p.sizes defs.length)
      (ScalarPage.v2Codec codec.id (some flag)) suffix = .ok out := by
    cases flag with
    | false => exact decode .uncompressed (.inl rfl) wire
    | true => exact decode codec supported wire
  obtain ⟨yes, total⟩ := counts xs
  have present : (xs.map Option.isSome).count true = xs.length - xs.countP Option.isNone := by omega
  change ScalarPage.prepareFor tag p _ _ = _
  simp only [ScalarPage.prepareFor, valid, bind, Except.bind]
  change ScalarPage.prepareV2 p _ _ (xs.countP Option.isNone) xs.length 0
    defs.length (some flag) _ = _
  simp only [ScalarPage.prepareV2, show p.numValues = xs.length from rfl,
    show p.codec = codec.id from rfl, show ¬ xs.length < xs.countP Option.isNone by omega,
    split, mask, present, raw, ne_eq, not_true_eq_false, ↓reduceIte,
    Except.mapError, bind, Except.bind, pure, Except.pure]

public theorem prepare {xs : List (Option Int32)} {defs : Bytes} {suffix : List UInt8} {f : Page.Frame}
    (tag : Int) (flag : Bool) (payload : (body s f).toList = defs.toList ++ suffix)
    (levels : FlatPage.MaskWire layout xs.length defs (xs.map Option.isSome))
    (small : defs.length + suffix.length < 2 ^ 31)
    (stored : defs.length + suffix.length ≤ l.scalar.compressedBytes)
    (expanded : defs.length + suffix.length ≤ l.scalar.uncompressedBytes)
    (count : xs.length < Hybrid.runLimit) (slots : xs.length ≤ l.scalar.levels.values)
    (cap : defs.length ≤ l.scalar.levels.bytes) :
    let n := defs.length + suffix.length
    let p : ScalarPage.Parameters :=
      ⟨⟨n, n⟩, ⟨0, if layout == .required then 0 else 1⟩, xs.length, 0, tag,
        .v2 (xs.countP Option.isNone) xs.length 0 defs.length (some flag)⟩
    ScalarPage.prepareFor tag p l.scalar (body s f) = .ok ⟨xs.map Option.isSome, .ofList suffix⟩ :=
  prepareBody .uncompressed tag flag (.inl rfl) (by cases flag <;> rfl) payload levels
    small small stored expanded count slots cap

public theorem required {xs : List (Option Int32)} {defs : Bytes}
    (mask : FlatPage.MaskWire layout xs.length defs (xs.map Option.isSome)) (h : layout = .required) :
    xs.any Option.isNone = false := by
  rw [h] at mask
  apply List.any_eq_false.mpr
  intro x mem
  have yes := List.mem_map_of_mem (f := Option.isSome) mem
  rw [mask.2] at yes
  cases x <;> simp_all

variable {footerStart rows : Nat} {field : FlatScan.Field} {column : Footer.ColumnMetadata}
  {span : Footer.Span} {fs : List Page.Frame}

public theorem leading {bs : List V2.Block} (w : V2.ColumnWire l s footerStart field rows column span d bs) :
    Leading l s footerStart field rows column span d (bs.map V2.Block.frame) :=
  ⟨w.path, w.physical, w.codec, w.count, w.noIndex, w.start, w.stop, w.stored, w.leading,
    w.firstData, w.frames, w.header, w.words, by simpa using w.nonempty, w.rowLimit, w.entryLimit, w.byteLimit⟩

private theorem readDictionary (w : Leading l s footerStart field rows column span d fs) :
    Internal.readDictionary l s d.frame = .ok d := by
  obtain ⟨sorted, header⟩ := w.header
  have words := (FlatColumn.Expanded.plainInt32_iff_decode _ _).mp w.words
  simp only [Bytes.ofList_toList, Array.length_toList] at words
  simp [Internal.readDictionary, header, Nat.not_lt.mpr w.entryLimit, Nat.not_lt.mpr w.byteLimit,
    words, Except.mapError, bind, Except.bind, pure, Except.pure]

private theorem span_eq (w : Leading l s footerStart field rows column span d fs) :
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

variable {α : Type} {bs : List α} {frame : α → Page.Frame} {page : α → DataPage}
  {slots : α → List (Option Int32)}

private theorem pages (each : ∀ b ∈ bs,
    Internal.admitData l layout (some d) (frame b) = .ok (page b) ∧
    Internal.decodePage l s (some d) (page b) = .ok (slots b) ∧
    (page b).params.numValues = (slots b).length ∧
    (layout = .required → (slots b).any Option.isNone = false)) :
    (bs.map frame).mapM (fun f => Internal.admitData l layout (some d) f) = .ok (bs.map page) ∧
    (bs.map page).mapM (Internal.decodePage l s (some d)) = .ok (bs.map slots) ∧
    ((bs.map page).map (·.params.numValues)).sum = (bs.flatMap slots).length ∧
    (layout = .required → (bs.flatMap slots).any Option.isNone = false) := by
  induction bs with
  | nil => simp [pure, Except.pure]
  | cons b bs ih =>
    obtain ⟨admit, read, count, absent⟩ := each b (.head _)
    obtain ⟨more, rest, sum, present⟩ := ih (fun c h => each c (.tail _ h))
    simp only [List.map_cons, List.mapM_cons, admit, read, more, rest, bind, Except.bind,
      pure, Except.pure, List.sum_cons, List.flatMap_cons, List.length_append, count, sum, true_and]
    intro req
    simp [absent req, present req]

public theorem chunk (w : Leading l s footerStart field rows column span d (bs.map frame))
    (length : (bs.flatMap slots).length = rows)
    (each : ∀ b ∈ bs, Internal.admitData l field.layout (some d) (frame b) = .ok (page b) ∧
      Internal.decodePage l s (some d) (page b) = .ok (slots b) ∧
      (page b).params.numValues = (slots b).length ∧
      (field.layout = .required → (slots b).any Option.isNone = false)) :
    DictionaryChunk.read l s footerStart field rows column = .ok ⟨span, some d, bs.map page⟩ ∧
    DictionaryChunk.scanColumn l s footerStart field rows column = .ok (bs.flatMap slots) := by
  have first : (bs.map frame).head?.map (fun f => (f.header.start : Int)) =
      some column.dataPageOffset := by
    cases bs with
    | nil => exact (w.nonempty rfl).elim
    | cons b bs =>
      have chain := w.frames.data
      simp only [List.map_cons] at chain
      generalize span.stop = stop at chain
      cases chain with
      | cons h _ => simp [h.within.headerStart, w.firstData]
  obtain ⟨sorted, header⟩ := w.header
  obtain ⟨admitted, decoded, total, present⟩ := pages each
  have opened : DictionaryChunk.read l s footerStart field rows column = .ok ⟨span, some d, bs.map page⟩ := by
    simp only [DictionaryChunk.read, Internal.readCore, w.path, w.physical, w.codec, w.count,
      Nat.not_lt.mpr w.rowLimit, w.noIndex, Option.isSome_none, Bool.false_eq_true, span_eq w,
      Page.HeaderWire.readChunk_dictionary w.frames, Except.mapError, bind, Except.bind,
      Internal.admit, Internal.splitLeading, header, w.leading, Option.map_some, w.frames.within.headerStart,
      first, Option.isNone_none, Option.mapM, readDictionary w, Functor.map, Except.map, admitted,
      total, length, ne_eq, not_true_eq_false, ↓reduceIte]
  refine ⟨opened, ?_⟩
  unfold DictionaryChunk.read at opened
  have noNull : ¬ (field.layout = .required ∧ (bs.flatMap slots).any Option.isNone) := by
    rintro ⟨req, bad⟩
    simp [present req] at bad
  simp only [DictionaryChunk.scanColumn, Internal.scanColumnCore, opened, decoded, bind, Except.bind,
    show (bs.map slots).flatten = bs.flatMap slots from rfl,
    length, ne_eq, not_true_eq_false, ↓reduceIte, noNull]

end Silmaril.Proofs.Formats.Parquet.DictionaryChunk.V2.Fallback

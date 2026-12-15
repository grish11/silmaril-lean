module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Defs
import Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Frame.Thms
import Silmaril.Formats.Parquet.Page.Checksum.Thms
import Silmaril.Formats.Parquet.Hybrid.Thms
import Silmaril.Formats.Parquet.Plain.ByteArray.Thms
import Silmaril.Formats.Parquet.Plain.Thms
import Silmaril.Formats.Parquet.FlatPage.Thms
import all Silmaril.Formats.Parquet.FlatColumn.Defs
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Thms
import Silmaril.Formats.Parquet.PageBody.Collection.Thms
import Silmaril.Formats.Compression.Lossless.Thms

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical

open Silmaril.Formats Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical
open Int32ByteArrayGroup.V2Plain (FrameFacts)
open RecursiveSchema
open ListPath.Chunk (State ScanLevels)
open Repeated.Chunk (bytesAt)

variable {α : Type} {layout : FlatColumn.Layout} {source : Bytes} {f : Page.Frame}
  {i : Page.DataV2} {slots : List (Option α)}

/-- Recover both absolute slices from the witnessed split of the relative body. -/
private theorem slices {start stop : Nat} {ds vs : List UInt8}
    (width : stop = start + ds.length + vs.length)
    (split : (Footer.fileBytes source start stop).toList = ds ++ vs) :
    Footer.fileBytes source start (start + ds.length) = .ofList ds ∧
      Footer.fileBytes source (start + ds.length) stop = .ofList vs := by
  have slice (a b : Nat) : (Footer.fileBytes source a b).toList =
      (source.toList.drop a).take (b - a) := by
    simp [Footer.fileBytes, Bytes.toList, ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
  rw [slice, show stop - start = ds.length + vs.length by omega] at split
  constructor <;> apply Bytes.ext <;> rw [slice]
  · simpa [List.take_take] using congrArg (List.take ds.length) split
  · simpa [List.drop_take, List.drop_drop, width] using congrArg (List.drop ds.length) split

private theorem omitted (caps : Hybrid.Limits) {n : Nat} (run : n < Hybrid.runLimit) (cap : n ≤ caps.values) :
    Repeated.Chunk.readV2Levels caps 0 n .empty = .ok (List.replicate n 0) := by
  simp [Repeated.Chunk.readV2Levels, Nat.not_le.mpr run, Nat.not_lt.mpr cap]

private theorem definitions {caps : Hybrid.Limits} {n : Nat} {ds : Bytes} {flat : FlatPage.Layout}
    (schema : layout.levels.layout? = some flat) (mask : FlatPage.MaskWire flat n ds (slots.map Option.isSome))
    (run : n < Hybrid.runLimit) (cap : n ≤ caps.values) (size : ds.length ≤ caps.bytes) :
    Repeated.Chunk.readV2Levels caps layout.levels.maxDefinition n ds = .ok (slots.map (definition layout)) ∧
      (slots.map (definition layout)).map (· == layout.levels.maxDefinition) = slots.map Option.isSome := by
  cases layout <;> simp [FlatColumn.Layout.levels, FlatPage.LevelSchema.layout?] at schema <;> subst flat
  · obtain ⟨rfl, all⟩ := mask
    have len : slots.length = n := by simpa using congrArg List.length all
    have zero : slots.map (definition .required) = List.replicate n 0 := by
      change slots.map (fun x => if x.isSome then 0 else 0) = _
      simp [List.map_const', len]
    rw [zero, all]
    exact ⟨omitted caps run cap, by simp [FlatColumn.Layout.levels]⟩
  · obtain ⟨levels, wire, present⟩ := mask
    have read := Hybrid.decode_ok_iff.mpr ⟨by decide, run, cap, size, wire⟩
    have eq : slots.map (definition .optional) = levels := by
      change slots.map (fun x => if x.isSome then 1 else 0) = _
      have mapped := congrArg (List.map fun b : Bool => if b then 1 else 0) present
      simp only [List.map_map, Function.comp_def] at mapped
      rw [mapped]
      conv_rhs => rw [← List.map_id levels]
      apply List.map_congr_left
      intro x hx
      have bound := Hybrid.decode_values_fit read x hx
      simp only [id_eq, beq_iff_eq]
      split <;> omega
    rw [eq]
    refine ⟨?_, present.symm⟩
    change (Hybrid.decode 1 n caps ds).mapError _ = _
    rw [read]
    rfl

private theorem sections {caps : Repeated.Chunk.Limits} {ds : Bytes} {vs : List UInt8}
    {flat : FlatPage.Layout} {remaining : Nat}
    (facts : FrameFacts layout f.value slots i) (within : Page.Checksum.PayloadWithin source f)
    (bounds : PageBounds caps.toLimits f) (run : FlatColumn.pageSlots f.value < Hybrid.runLimit)
    (room : slots.length ≤ remaining) (schema : layout.levels.layout? = some flat)
    (size : ds.length = i.definitionBytes) (split : (FlatColumn.frameBody source f).toList = ds.toList ++ vs)
    (mask : FlatPage.MaskWire flat i.numValues ds (slots.map Option.isSome)) :
    ∃ spans, Repeated.Chunk.admitV2Page .uncompressed f remaining = .ok i ∧
      Repeated.Chunk.readV2SectionsWith caps.toLimits 0 layout.levels.maxDefinition source f i =
        .ok ⟨spans, List.replicate slots.length 0, slots.map (definition layout)⟩ ∧
      (∀ extent, Repeated.Chunk.readV2SuffixWith caps .uncompressed f i
        (bytesAt source spans.values) extent = .ok (.ofList vs)) ∧
      (slots.map (definition layout)).map (· == layout.levels.maxDefinition) = slots.map Option.isSome := by
  have count : FlatColumn.pageSlots f.value = i.numValues := by simp [FlatColumn.pageSlots, facts.kind]
  have len : ds.length + vs.length = f.value.compressedSize := by
    have body := (Page.Checksum.payload_exact within).2
    change (FlatColumn.frameBody source f).length = _ at body
    rw [← Bytes.length_toList, split, List.length_append, Bytes.length_toList] at body
    exact body
  let a := f.payload.start
  let b := a + i.definitionBytes
  let spans : Page.V2Spans := ⟨⟨a, a⟩, ⟨a, b⟩, ⟨b, f.payload.stop⟩⟩
  have width := within.2.2.1
  have parts : f.v2Spans = some spans := by
    have : f.payload.start + i.definitionBytes ≤ f.payload.stop := by omega
    simp [Page.Frame.v2Spans, facts.kind, facts.repetitions, this, spans, a, b]
  have zero : bytesAt source spans.repetition = .empty := by
    apply Bytes.ext
    simp [bytesAt, spans, Footer.fileBytes, Bytes.toList, Bytes.empty]
  have cut := slices (source := source) (start := f.payload.start) (stop := f.payload.stop)
    (ds := ds.toList) (vs := vs) (by rw [Bytes.length_toList]; omega) split
  rw [Bytes.ofList_toList, Bytes.length_toList, size] at cut
  have defBytes : bytesAt source spans.definition = ds := cut.1
  have valBytes : bytesAt source spans.values = .ofList vs := cut.2
  have crc := Page.Checksum.verify_absent_iff.mpr ⟨bounds.body, within, bounds.crc⟩
  have reps := omitted caps.levels (count ▸ run) (count ▸ bounds.levels)
  obtain ⟨defs, present⟩ := definitions schema mask (count ▸ run) (count ▸ bounds.levels)
    (size ▸ bounds.definitions i facts.kind)
  refine ⟨spans, ?_, ?_, ?_, present⟩
  · simp [Repeated.Chunk.admitV2Page, facts.kind, facts.plain, facts.sizes,
      ← facts.length, Nat.not_lt.mpr room]
  · simp only [Repeated.Chunk.readV2SectionsWith, crc, parts, zero, defBytes, reps, defs,
      facts.length, Except.mapError, bind, Except.bind, pure, Except.pure]
  · intro extent
    have identity : Repeated.Chunk.ColumnCodec.uncompressed.v2 i = 0 := PageBody.v2Codec_zero _
    have suffix : vs.length = f.value.compressedSize - i.definitionBytes := by omega
    simp [Repeated.Chunk.readV2SuffixWith, Repeated.Chunk.v2ValueBounds, Repeated.Chunk.v2LevelBytes,
      facts.repetitions, ← facts.sizes, Nat.not_lt.mpr facts.definitions, identity, valBytes, suffix]
    rfl

private theorem scan {P : Type} [ScanLevels P] (plan : P) (ws : List Nat) (ceiling : Nat)
    (defs : ScanLevels.definitions plan = layout.levels.maxDefinition) (start : State)
    (room : start.rows + slots.length ≤ ceiling) :
    ∃ stop, ListPath.Chunk.scan plan ws ceiling
      ((List.replicate slots.length 0).zip (slots.map (definition layout))) start = .ok stop ∧
      stop.close = ⟨start.slots + slots.length, start.rows + slots.length, 0⟩ := by
  induction slots generalizing start with
  | nil => exact ⟨start, rfl, rfl⟩
  | cons x xs ih =>
    let d := definition layout x
    have valid : d ≤ ScanLevels.definitions plan := by unfold d definition; split <;> omega
    let next := start.advance 0 (ListPath.Chunk.reached ws d)
    have rows : next.rows = start.rows + 1 := rfl
    simp only [List.length_cons] at room
    have step : ListPath.Chunk.step plan ws ceiling start 0 d = .ok next := by
      have cap : ¬next.rows > ceiling := by omega
      simp [ListPath.Chunk.step, Nat.not_lt.mpr valid, next] at cap ⊢
      exact cap
    obtain ⟨stop, tail, endAt⟩ := ih next (by omega)
    refine ⟨stop, ?_, ?_⟩
    · simp only [List.length_cons, List.replicate_succ, List.map_cons, List.zip_cons_cons,
        ListPath.Chunk.scan, show definition layout x = d from rfl, step, bind, Except.bind, tail]
    · simp [endAt, next, State.advance, Nat.add_assoc, Nat.add_comm 1]

private theorem counts {β ε : Type} {report : Repeated.Chunk.PageCause → ε} {absent : β → Nat}
    {slot n : Nat} {decode : Unit → Except ε β} {obj : β}
    (rows : n = i.numRows) (read : decode () = .ok obj) (nulls : absent obj = i.numNulls) :
    Repeated.Chunk.checkV2Counts i (List.replicate n 0) slot report absent decode = .ok obj := by
  have first : (List.replicate n 0).head?.getD 0 = 0 := by cases n <;> rfl
  simp [Repeated.Chunk.checkV2Counts, first, ← rows, read, nulls, bind, Except.bind]

private theorem arity (xs : List (Option α)) : (xs.filterMap id).length = (xs.map Option.isSome).count true :=
  ((FlatPage.reconstruct_exists_iff _ _).mp ⟨xs, FlatPage.reconstruct_ok_iff.mpr ⟨rfl, rfl⟩⟩).symm

public theorem binaryPage {limits : Int32ByteArrayGroup.Limits} {caps : RecursiveSchema.ByteArray.Limits}
    {plan : Repeated.PlainLeaf.Plan} {xs : List (Option Bytes)} {start : State} {remaining ceiling : Nat}
    (rep : plan.maxRepetition = 0) (defn : plan.maxDefinition = layout.levels.maxDefinition)
    (wire : PageSlots limits source f (.byteArray layout) xs)
    (within : Page.Checksum.PayloadWithin source f) (bounds : PageBounds caps.chunk.toLimits f)
    (total : (Int32ByteArrayGroup.V2Plain.ByteArray.slotWire xs).length ≤ caps.values.totalBytes)
    (values : limits.maxValueBytes ≤ caps.values.valueBytes)
    (room : xs.length ≤ remaining) (rows : start.rows + xs.length ≤ ceiling) :
    ∃ spans, Repeated.PlainLeaf.Chunk.decodePage (Plain.ByteArray.decode caps.values) caps.chunk plan
      source f start remaining ceiling = .ok ⟨.ofV2 spans, List.replicate xs.length 0,
        xs.map (definition layout), xs, ⟨start.slots + xs.length, start.rows + xs.length, 0⟩⟩ := by
  obtain ⟨w, fits, cap⟩ := wire
  obtain ⟨i, facts⟩ := w.facts
  obtain ⟨j, flat, ds, kind, _, _, _, _, _, _, _, size, split, schema, mask⟩ := w.1
  cases Page.Kind.dataV2.inj (facts.kind.symm.trans kind)
  obtain ⟨spans, admit, parts, suffix, present⟩ := sections (caps := caps.chunk.payload)
    facts within bounds fits.2.2.2.2.1 room schema size split mask
  obtain ⟨stop, walk, endAt⟩ := scan plan plan.wrappers ceiling defn start.close rows
  let raw := Bytes.ofList (Int32ByteArrayGroup.V2Plain.ByteArray.slotWire xs)
  have plain : Plain.ByteArray.decode caps.values ((xs.map Option.isSome).count true) raw = .ok (xs.filterMap id) :=
    Plain.ByteArray.decode_ok_iff.mpr ⟨by simpa [raw] using total,
      by simp [raw, Int32ByteArrayGroup.V2Plain.ByteArray.slotWire],
      arity xs, fun x hx => ⟨w.2 x hx, (cap x hx).trans values⟩⟩
  let obj : Repeated.PlainLeaf.Chunk.Decoded Bytes :=
    ⟨.ofV2 spans, List.replicate xs.length 0, xs.map (definition layout), xs, stop⟩
  have align := FlatPage.reconstruct_ok_iff (slots := xs) |>.mpr ⟨rfl, rfl⟩
  have decode : Repeated.PlainLeaf.Chunk.decodeSlots (Plain.ByteArray.decode caps.values) plan
      (.ofV2 spans) start.close ceiling (List.replicate xs.length 0) (xs.map (definition layout)) raw = .ok obj := by
    simp only [Repeated.PlainLeaf.Chunk.decodeSlots, walk, Repeated.PlainLeaf.Chunk.mask, defn, present, plain,
      align, Except.mapError, bind, Except.bind, pure, Except.pure, obj]
  change Repeated.Chunk.readV2SectionsWith caps.chunk.toLimits _ _ _ _ _ = _ at parts
  refine ⟨spans, ?_⟩
  simp only [Repeated.PlainLeaf.Chunk.decodePage, facts.kind, Repeated.PlainLeaf.Chunk.decodeV2,
    admit, rep, defn, parts, suffix, Except.mapError, bind, Except.bind]
  rw [counts (obj := obj) (absent := Repeated.PlainLeaf.Chunk.Decoded.absent)
    (facts.length.trans facts.rows.symm) decode facts.nulls]
  simp only [pure, Except.pure, Repeated.PlainLeaf.Chunk.Decoded.close, obj, endAt]
  rfl

open FlatColumn.Expanded

private theorem assembly {ds ints xs} (h : Assemble ds ints xs) :
    xs.map Option.isSome = ds.map (· == 1) ∧ xs.filterMap id = ints := by
  induction h <;> simp_all

private theorem signedBody {xs : List (Option Int32)}
    (w : Int32ByteArrayGroup.V2Plain.FrameSlots layout 0 source f xs)
    (facts : FrameFacts layout f.value xs i) :
    ∃ flat ds vs, layout.levels.layout? = some flat ∧ ds.length = i.definitionBytes ∧
      (FlatColumn.frameBody source f).toList = ds.toList ++ vs ∧
      FlatPage.MaskWire flat i.numValues ds (xs.map Option.isSome) ∧ PlainInt32 vs (xs.filterMap id) := by
  cases layout <;> obtain ⟨m, hm, levels, values, stored, meaning⟩ := w
  all_goals
    simp [pageMeta, OptionalChunk.pageMeta, facts.kind, facts.plain] at hm
    subst m
    obtain ⟨_, _, _, _, _, version, _, _, size, encoded, split, slice⟩ := stored
    cases version
    rw [PageBody.v2Codec_zero] at slice
    have identity : values = encoded := Compression.Lossless.decodes_iff_interpret.mp slice.2.2
    refine ⟨_, Bytes.ofList levels, values, rfl, by simpa [facts.repetitions] using size,
      by simpa [identity] using split, ?_⟩
  · obtain ⟨_, rfl, ints, len, plain, rfl⟩ := meaning
    exact ⟨⟨rfl, by simp [Function.comp_def, List.map_const', len]⟩, by simpa using plain⟩
  · obtain ⟨_, _, ds, ints, wire, _, _, plain, assembled⟩ := meaning
    obtain ⟨mask, present⟩ := assembly assembled
    exact ⟨⟨ds, by simpa using wire, mask⟩, by rwa [present]⟩

private theorem readWords {vs : List UInt8} {ints : List Int32} (h : PlainInt32 vs ints) :
    RecursiveSchema.Chunk.readWords .int32 ints.length (.ofList vs) =
      .ok (ints.map RecursiveSchema.Chunk.Word.int32) := by
  obtain ⟨words, rfl, hw⟩ := h
  apply Plain.decodeFixedWidth_ok_iff.mpr
  refine ⟨by decide, words, by simp, hw.length_eq, ?_⟩
  induction hw with
  | nil => simp
  | cons rel _ ih =>
    obtain ⟨width, rfl⟩ := rel
    simp [RecursiveSchema.Chunk.readWord, RecursiveSchema.Chunk.wordWidth, width] at ih ⊢
    exact ih

public theorem zipAtoms {β : Type} (wrap : α → β) (xs : List (Option α)) :
    ListPath.Chunk.atoms ((List.replicate xs.length 0).zip (xs.map (definition layout)))
      (xs.map (·.map wrap)) = xs.map (atom layout wrap) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [ListPath.Chunk.atoms, List.replicate_succ, atom] using ih

private theorem aligned {β : Type} (wrap : α → β) (xs : List (Option α)) :
    FlatPage.reconstruct (xs.map Option.isSome) ((xs.filterMap id).map wrap) =
      .ok (xs.map (·.map wrap)) := by
  apply FlatPage.reconstruct_ok_iff.mpr
  induction xs with
  | nil => simp
  | cons x xs ih => cases x <;> simp_all

public theorem signedPage {limits : Int32ByteArrayGroup.Limits} {caps : ListPath.Chunk.Limits}
    {plan : ListPath.Shape} {xs : List (Option Int32)} {start : State} {remaining ceiling : Nat}
    (kind : plan.leaf.2 = .int32) (rep : plan.repetitions = 0)
    (defn : plan.definitions = layout.levels.maxDefinition)
    (wire : PageSlots limits source f (.int32 layout) xs)
    (within : Page.Checksum.PayloadWithin source f) (bounds : PageBounds caps.toLimits f)
    (room : xs.length ≤ remaining) (rows : start.rows + xs.length ≤ ceiling) :
    ∃ spans, ListPath.Chunk.decodeDataPage caps plan (ListPath.Chunk.wrappers plan) source f start remaining ceiling =
      .ok ⟨.ofV2 spans, xs.map (atom layout RecursiveSchema.Chunk.Word.int32),
        ⟨start.slots + xs.length, start.rows + xs.length, 0⟩⟩ := by
  obtain ⟨w, fits⟩ := wire
  obtain ⟨i, facts⟩ := w.facts
  obtain ⟨flat, ds, vs, schema, size, split, mask, plain⟩ := signedBody w facts
  obtain ⟨spans, admit, parts, suffix, present⟩ := sections (caps := caps.payload)
    facts within bounds fits.2.2.2.2.1 room schema size split mask
  obtain ⟨stop, walk, endAt⟩ := scan plan (ListPath.Chunk.wrappers plan) ceiling defn start.close rows
  let obj : ListPath.Chunk.Decoded := ⟨.ofV2 spans, xs.map (atom layout RecursiveSchema.Chunk.Word.int32), stop⟩
  have shape : ListPath.Chunk.ScanShape.shape plan = plan := rfl
  have decode : ListPath.Chunk.decodeSlots plan (ListPath.Chunk.wrappers plan) (.ofV2 spans)
      start.close ceiling (List.replicate xs.length 0) (xs.map (definition layout)) (.ofList vs) caps = .ok obj := by
    simp only [ListPath.Chunk.decodeSlots, walk, ListPath.Chunk.mask, shape, defn, present, kind,
      ListPath.Chunk.ValueEncoding.read, ← arity, readWords plain, aligned, zipAtoms,
      Except.mapError, bind, Except.bind, pure, Except.pure, obj]
  have nulls : ListPath.Chunk.absentSlots obj = i.numNulls := by
    simpa [ListPath.Chunk.absentSlots, obj, List.countP_map, Function.comp_def, atom] using facts.nulls
  change Repeated.Chunk.readV2SectionsWith caps.toLimits _ _ _ _ _ = _ at parts
  refine ⟨spans, ?_⟩
  simp only [ListPath.Chunk.decodeDataPage, facts.kind, ListPath.Chunk.ValueEncoding.select, facts.plain,
    show (0 : Int) ≠ 8 by decide, ↓reduceIte, ListPath.Chunk.decodeV2Page, ListPath.Chunk.Codec.column,
    ListPath.Chunk.ValueEncoding.tag, admit, shape, rep, defn, parts, suffix, Except.mapError, bind, Except.bind]
  rw [counts (facts.length.trans facts.rows.symm) decode nulls]
  simp only [pure, Except.pure, ListPath.Chunk.Decoded.close, obj, endAt]
  rfl

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical

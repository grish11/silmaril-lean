module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed.Defs
import all Silmaril.Formats.Parquet.FlatScan.Defs
import all Silmaril.Formats.Parquet.FlatScan.Scalar.Defs
import Silmaril.Formats.Parquet.DictionaryChunk.V2.Fallback.Thms
import Silmaril.Formats.Parquet.DictionaryChunk.Thms
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms

namespace Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed

open Silmaril.Formats Silmaril.Formats.Parquet
open Snapshot.FlatInt32Dictionary Snapshot.FlatInt32Dictionary.V2.Mixed
open DictionaryChunk.V2.Fallback (PlainBlock)
open FlatScan (AdapterError decodeInt32Page checkPage readFrame frameColumn admitsValueEncoding)

variable {l : Snapshot.FlatInt32.Limits} {s : Bytes} {start rows : Nat} {field : FlatScan.Field}
  {span : Footer.Span} {bs : List PlainBlock} {c : Footer.ColumnChunk}

private theorem located {m : Footer.ColumnMetadata} (w : PlainWire l s start field rows m span bs) :
    Page.columnSpan start m = some span := by
  have := w.start
  have := w.positive
  have := w.stop
  unfold Page.columnSpan Footer.checkDataSpan
  rw [w.noDictionary, Option.getD_none, w.firstData, w.stored]
  split
  · congr 1
    cases span
    simp; omega
  · omega

private theorem framed (w : PlainWire l s start field rows c.metadata span bs) :
    frameColumn (ε := AdapterError) none false 0 l.groups s start field rows c =
      .ok (bs.map PlainBlock.frame) := by
  simp [frameColumn, admitsValueEncoding, w.path, w.physical, w.codec, w.count,
    Nat.not_lt.mpr w.rowLimit, w.noDictionary, w.noIndex, located w,
    Page.HeaderWire.readChunk_wire w.frames, Except.mapError]
  exact ⟨fun x hx nz => (w.allowed x hx).resolve_left nz, w.plain⟩

private theorem readPlain {b : PlainBlock} (w : b.Wire s field.layout) (fits : b.Fits { scalar := l.pages })
    (bound : b.size ≤ l.groups.maxPageBytes) (codes : List Int) {n : Nat} (enough : b.slots.length ≤ n) :
    readFrame l.groups (decodeInt32Page l.pages) s field b.frame n true false codes 0 =
      .ok (b.slots.length, b.slots) := by
  have present (h : field.layout = .required) :
      b.definitions.length = 0 ∧ none ∉ b.slots := by
    have mask := w.mask
    rw [h] at mask
    have nn : none ∉ b.slots := by
      intro mem
      have := List.mem_map_of_mem (f := Option.isSome) mem
      simp [mask.2] at this
    exact ⟨by simp [mask.1], nn⟩
  have checked : checkPage (ε := AdapterError) l.groups field b.frame.value true false codes 0 =
      .ok (b.slots.length, some (b.slots.countP Option.isNone)) := by
    simp [checkPage, w.header, PlainBlock.detail, admitsValueEncoding, Nat.not_lt.mpr bound,
      Pure.pure, Except.pure]
    intro req
    simp [(present req).1, (present req).2]
  have decoded : decodeInt32Page l.pages field b.frame.value
      (Footer.fileBytes s b.frame.payload.start b.frame.payload.stop) = .ok b.slots := by
    have h := (DictionaryChunk.V2.Fallback.plain_wire w fits none).2
    change (ScalarPage.decode .int32 (b.page field.layout).params l.pages
      (DictionaryChunk.body s b.frame)).mapError _ = _ at h
    rw [w.header]
    change (ScalarPage.decode .int32 (b.page field.layout).params l.pages
      (DictionaryChunk.body s b.frame)).mapError _ = _
    cases run : ScalarPage.decode .int32 (b.page field.layout).params l.pages
      (DictionaryChunk.body s b.frame) <;> simp_all [Except.mapError]
  simp [readFrame, checked, Nat.not_lt.mpr enough, decoded, Except.mapError,
    Bind.bind, Except.bind, Pure.pure, Except.pure]
  exact fun h => (present h).2

private def step (l : Snapshot.FlatInt32.Limits) (s : Bytes) (field : FlatScan.Field) (codes : List Int)
    (entry : Page.Frame × Nat) (state : Nat × Array (Option Int32)) :
    Except (FlatScan.ColumnFailure AdapterError) (ForInStep (Nat × Array (Option Int32))) := do
  let (frame, i) := entry
  let (n, xs) ← (readFrame l.groups (decodeInt32Page l.pages) s field frame state.1 true false codes 0).mapError
    (.atPage i frame.header.start)
  return .yield (state.1 - n, state.2 ++ xs.toArray)

-- The remaining count is the length of the unconsumed suffix.
private theorem walk (wire : ∀ b ∈ bs, b.Wire s field.layout)
    (fits : ∀ b ∈ bs, b.Fits { scalar := l.pages } ∧ b.size ≤ l.groups.maxPageBytes)
    (codes : List Int) (i : Nat) (acc : Array (Option Int32)) :
    forIn ((bs.map PlainBlock.frame).zipIdx i) ((bs.flatMap PlainBlock.slots).length, acc)
      (step l s field codes) = .ok (0, acc ++ (bs.flatMap PlainBlock.slots).toArray) := by
  induction bs generalizing i acc with
  | nil => simp [Pure.pure, Except.pure]
  | cons b bs ih =>
    obtain ⟨cap, bound⟩ := fits b (.head _)
    have first := readPlain (wire b (.head _)) cap bound codes
      (Nat.le_add_right b.slots.length (bs.flatMap PlainBlock.slots).length)
    have rest := ih (fun x h => wire x (.tail _ h)) (fun x h => fits x (.tail _ h))
      (i + 1) (acc ++ b.slots.toArray)
    simpa [-List.length_flatMap, List.forIn_cons, step, first, Except.mapError, Bind.bind, Except.bind,
      Pure.pure, Except.pure, Array.append_assoc] using rest

public theorem scanPlain (w : PlainWire l s start field rows c.metadata span bs) :
    ∃ v, FlatScan.scanColumn l.groups (decodeInt32Page l.pages) s start field rows c = .ok v ∧
      v.cells.toList = bs.flatMap PlainBlock.slots := by
  let xs := bs.flatMap PlainBlock.slots
  refine ⟨⟨xs.toArray, by simpa [xs] using w.total⟩, ?_, by simp [xs]⟩
  have loop := walk w.data w.dataLimits c.metadata.encodings 0 #[]
  rw [w.total] at loop
  unfold step at loop
  simp [Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure] at loop
  simp [FlatScan.scanColumn, FlatScan.scanColumnCore, framed w, loop, Except.mapError,
    Bind.bind, Except.bind, Pure.pure, Except.pure, xs, w.total]

variable {limits : Limits} {m : Footer.ColumnMetadata} {chunk : Chunk}

public theorem frames (w : chunk.Wire limits s start field rows m) :
    m.dictionaryPageOffset = chunk.dictionaryOffset ∧ m.dataPageOffset = (chunk.dataStart : Int) ∧
    Page.columnSpan start m = some chunk.span ∧
    Page.readChunk (chunk.framing limits) s chunk.span = .ok chunk.frames ∧ chunk.slots.length = rows := by
  cases chunk with
  | plain _ _ => exact ⟨w.noDictionary, w.firstData, located w, Page.HeaderWire.readChunk_wire w.frames, w.total⟩
  | dictionary _ _ _ =>
    exact ⟨w.first.leading, w.first.firstData,
      (DictionaryChunk.read_admitted (DictionaryChunk.V2.Fallback.read_wire w)).interval,
      Page.HeaderWire.readChunk_dictionary w.first.frames, w.total⟩

public theorem readColumn (w : chunk.Wire limits s start field rows c.metadata) :
    ∃ v, Internal.readColumn limits s start field rows c = .ok v ∧ v.cells.toList = chunk.slots := by
  cases chunk with
  | dictionary _ _ _ => exact DictionaryChunk.V2.Fallback.readColumn_wire w
  | plain _ _ =>
    obtain ⟨v, scanned, slots⟩ := scanPlain w
    refine ⟨v, ?_, slots⟩
    simp [Internal.readColumn, w.path, w.physical, w.count, w.codec, w.noDictionary, scanned, Except.mapError]

/-- The false offset leaves the interval intact, but selects the dictionary
scanner. With the same framing budget it fails before any slot is decoded. -/
public theorem spurious_dictionary (w : PlainWire limits.plain s start field rows c.metadata span bs)
    (budget : limits.dictionary.page = limits.plain.groups.page) (cap : rows ≤ limits.dictionary.maxRows) :
    let bad := { c with metadata := { c.metadata with dictionaryPageOffset := some c.metadata.dataPageOffset } }
    Internal.readColumn limits s start field rows bad = .error (.dictionary .dictionaryOffset) := by
  intro bad
  have pos : Page.columnSpan start bad.metadata = some span := by
    simpa [Page.columnSpan, bad, w.noDictionary] using located w
  have first : DictionaryChunk.Internal.splitLeading (bs.map PlainBlock.frame) =
      (none, bs.map PlainBlock.frame) := by
    cases bs with
    | nil => rfl
    | cons b bs => simp [DictionaryChunk.Internal.splitLeading, (w.data b (.head _)).header]
  have refusal : DictionaryChunk.scanColumn limits.dictionary s start field rows bad.metadata =
      .error .dictionaryOffset := by
    simp only [DictionaryChunk.scanColumn, DictionaryChunk.Internal.scanColumnCore, DictionaryChunk.Internal.readCore]
    rw [pos]
    simp [bad, w.path, w.physical, w.count, w.codec, w.noIndex, Nat.not_lt.mpr cap, budget,
      Page.HeaderWire.readChunk_wire w.frames, DictionaryChunk.Internal.admit, first, Except.mapError,
      Bind.bind, Except.bind]
  unfold Internal.readColumn
  simp only [show bad.metadata.pathInSchema = _ from w.path, show bad.metadata.physicalType = _ from w.physical,
    show bad.metadata.numValues = _ from w.count, show bad.metadata.codec = _ from w.codec,
    show bad.metadata.dictionaryPageOffset = some c.metadata.dataPageOffset from rfl, refusal,
    ne_eq, not_true_eq_false, ↓reduceIte, Except.mapError, Bind.bind, Except.bind]

end Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Mixed

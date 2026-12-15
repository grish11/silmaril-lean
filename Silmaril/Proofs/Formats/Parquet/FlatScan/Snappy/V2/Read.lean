module

public import Silmaril.Formats.Parquet.FlatScan.Snappy.V2.Defs
import all Silmaril.Formats.Parquet.FlatScan.Defs
import all Silmaril.Formats.Parquet.FlatScan.Scalar.Defs
import all Silmaril.Formats.Parquet.FlatScan.Snappy.Defs
import Silmaril.Formats.Parquet.DictionaryChunk.V2.Snappy.Thms
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Thms
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms

namespace Silmaril.Proofs.Formats.Parquet.FlatScan.Snappy.V2

open Silmaril.Formats Silmaril.Formats.Parquet
open FlatScan.Snappy.V2
open DictionaryChunk.V2.Snappy (Data)
open FlatScan (AdapterError checkPage readFrame frameColumn admitsValueEncoding)

variable {l : FlatScan.Limits} {pages : ScalarPage.Limits} {s : Bytes} {footerStart rows : Nat} {field : FlatScan.Field}
  {span : Footer.Span} {bs : List Data} {c : Footer.ColumnChunk}

public theorem located {m : Footer.ColumnMetadata} (w : ColumnWire l pages s footerStart field rows m span bs) :
    Page.columnSpan footerStart m = some span := by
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

private theorem framedColumn (w : ColumnWire l pages s footerStart field rows c.metadata span bs) :
    frameColumn (ε := AdapterError) none false 1 l s footerStart field rows c =
      .ok (bs.map Data.frame) := by
  simp [frameColumn, admitsValueEncoding, w.path, w.physical, w.codec, w.count,
    Nat.not_lt.mpr w.rowLimit, w.noDictionary, w.noIndex, located w,
    Page.HeaderWire.readChunk_wire w.frames, Except.mapError]
  exact ⟨fun x hx nz => (w.allowed x hx).resolve_left nz, w.plain⟩

public theorem length {b : Data} (w : PlainPage l pages s field.layout b) :
    b.expanded.length = 4 * (b.slots.filterMap id).length := by
  rcases w.wire.values with h | h
  · exact FlatColumn.Expanded.plainInt32_length h.2
  · have := w.plain
    omega

public theorem page {b : Data} (w : PlainPage l pages s field.layout b) :
    FlatScan.Snappy.decodePage pages field b.frame.value (DictionaryChunk.body s b.frame) = .ok b.slots := by
  -- Tag 0 selects the scalar branch independently of any dictionary.
  have run := (DictionaryChunk.V2.Snappy.decodePage_wire
    (d := ⟨b.frame, #[]⟩) w.wire).2
  have tag : (b.page field.layout).params.encoding = 0 := w.plain
  simp only [DictionaryChunk.Internal.decodePage, tag, ↓reduceIte] at run
  rw [w.wire.header]
  change (ScalarPage.decode .int32 (b.page field.layout).params pages
    (DictionaryChunk.body s b.frame)).mapError _ = _
  change (ScalarPage.decode .int32 (b.page field.layout).params pages
    (DictionaryChunk.body s b.frame)).mapError _ = _ at run
  cases result : ScalarPage.decode .int32 (b.page field.layout).params pages (DictionaryChunk.body s b.frame)
    <;> simp_all [Except.mapError]

private theorem readPlain {b : Data} (w : PlainPage l pages s field.layout b)
    (codes : List Int) {n : Nat} (enough : b.slots.length ≤ n) :
    readFrame l (FlatScan.Snappy.decodePage pages) s field b.frame n true false codes 1 =
      .ok (b.slots.length, b.slots) := by
  have present (h : field.layout = .required) :
      b.definitions.length = 0 ∧ none ∉ b.slots := by
    have mask := w.wire.mask
    rw [h] at mask
    have nn : none ∉ b.slots := by
      intro mem
      have := List.mem_map_of_mem (f := Option.isSome) mem
      simp [mask.2] at this
    exact ⟨by simp [mask.1], nn⟩
  have checked : checkPage (ε := AdapterError) l field b.frame.value true false codes 1 =
      .ok (b.slots.length, some (b.slots.countP Option.isNone)) := by
    simp [checkPage, w.wire.header, Data.detail, w.plain, admitsValueEncoding, Nat.not_lt.mpr w.stored,
      Nat.not_lt.mpr w.expanded, Pure.pure, Except.pure]
    intro req
    simp [(present req).1, (present req).2]
  have decoded := page w
  unfold DictionaryChunk.body at decoded
  simp [readFrame, checked, Nat.not_lt.mpr enough, decoded, Except.mapError,
    Bind.bind, Except.bind, Pure.pure, Except.pure]
  exact fun h => (present h).2

private def step (l : FlatScan.Limits) (pages : ScalarPage.Limits) (s : Bytes) (field : FlatScan.Field) (codes : List Int)
    (entry : Page.Frame × Nat) (state : Nat × Array (Option Int32)) :
    Except (FlatScan.ColumnFailure AdapterError) (ForInStep (Nat × Array (Option Int32))) := do
  let (frame, i) := entry
  let (n, xs) ← (readFrame l (FlatScan.Snappy.decodePage pages) s field frame state.1 true false codes 1).mapError
    (.atPage i frame.header.start)
  return .yield (state.1 - n, state.2 ++ xs.toArray)

-- The remaining count is the length of the unconsumed suffix.
private theorem walk (wire : ∀ b ∈ bs, PlainPage l pages s field.layout b)
    (codes : List Int) (i : Nat) (acc : Array (Option Int32)) :
    forIn ((bs.map Data.frame).zipIdx i) ((bs.flatMap Data.slots).length, acc)
      (step l pages s field codes) = .ok (0, acc ++ (bs.flatMap Data.slots).toArray) := by
  induction bs generalizing i acc with
  | nil => simp [Pure.pure, Except.pure]
  | cons b bs ih =>
    have first := readPlain (wire b (.head _)) codes
      (Nat.le_add_right b.slots.length (bs.flatMap Data.slots).length)
    have rest := ih (fun x h => wire x (.tail _ h))
      (i + 1) (acc ++ b.slots.toArray)
    simpa [-List.length_flatMap, List.forIn_cons, step, first, Except.mapError, Bind.bind, Except.bind,
      Pure.pure, Except.pure, Array.append_assoc] using rest

public theorem bare (w : ColumnWire l pages s footerStart field rows c.metadata span bs) :
    ∃ v, FlatScan.scanColumnSnappy l (FlatScan.Snappy.decodePage pages) s footerStart field rows c = .ok v ∧
      v.cells.toList = bs.flatMap Data.slots := by
  let xs := bs.flatMap Data.slots
  refine ⟨⟨xs.toArray, by simpa [xs] using w.total⟩, ?_, by simp [xs]⟩
  have loop := walk w.data c.metadata.encodings 0 #[]
  rw [w.total] at loop
  unfold step at loop
  simp [Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure] at loop
  simp [FlatScan.scanColumnSnappy, FlatScan.scanColumnCore, framedColumn w, loop, Except.mapError,
    Bind.bind, Except.bind, Pure.pure, Except.pure, xs, w.total]

end Silmaril.Proofs.Formats.Parquet.FlatScan.Snappy.V2

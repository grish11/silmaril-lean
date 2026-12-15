module

public import Silmaril.Formats.Feather.V2.ByteView.File.Defs
import Silmaril.Formats.Feather.V2.ByteView.Thms
import Silmaril.Formats.Arrow.BinaryView.Column.Thms
import Silmaril.Formats.Arrow.BinaryView.Thms
import Silmaril.Prelude.Bytes.Thms
import Silmaril.Formats.Arrow.Framing.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.ByteView.File

open Silmaril.Formats.Arrow (Limits FileBlock)
open Silmaril.Formats.Arrow.BinaryView
open Silmaril.Formats.Feather.V2.ByteView
open Silmaril.Formats.Feather.V2.ByteView.File

variable {ipc : Limits} {limits : Column.Limits} {input : KBytes} {f : Schema.Field}
  {b : FileBlock} {rec : Record}

private theorem framed_read (minSize : 8 ≤ b.metadataLength)
    (w : Frame ipc limits.dataBuffers input f b) :
    readBlock ipc limits input f b =
      (Stream.readBatch ipc limits input f b.offset (b.metadataLength - 8)).map
        (fun pair => original b f w.frame.metadata pair.1) := by
  obtain ⟨env, _, _, extent⟩ := frame_exact (limits := limits) (f := f) w
  have size : 8 + (b.metadataLength - 8) = b.metadataLength := by omega
  simp only [readBlock, Stream.readBatch, env, size, metadata_eq w.metadata, extent,
    ne_eq, not_true_eq_false, ↓reduceIte, Except.mapError, bind, Except.bind, pure, Except.pure]
  split <;> simp [Except.map]
  split <;> rfl

public theorem block_eq (h : BlockAt ipc limits input f b rec) :
    readBlock ipc limits input f b = .ok rec := by
  obtain ⟨size, w, values, slots, rfl⟩ := h
  rw [framed_read size w, (record_iff (f := f) w values _).mpr ⟨slots, rfl⟩]
  rfl

public theorem block_iff (fr : Framed ipc limits.dataBuffers input f b) :
    readBlock ipc limits input f b = .ok rec ↔ BlockAt ipc limits input f b rec := by
  refine ⟨?_, block_eq⟩
  obtain ⟨size, ⟨w⟩⟩ := fr
  rw [framed_read size w]
  cases h : Stream.readBatch ipc limits input f b.offset (b.metadataLength - 8) with
  | error e => simp [Except.map]
  | ok pair =>
    intro eq
    exact ⟨size, w, pair.1, ((record_iff (f := f) w ..).mp h).1, (Except.ok.inj eq).symm⟩

private theorem text_cost {buffers : Column.Buffers} {max : Nat}
    {xs : List (Option KBytes)} {ys : List (Option String)} (text : List.Forall₂ TextSlot xs ys)
    {ids : List Nat} (slots : Column.SlotsWire buffers max ids xs) :
    Column.valueByteCount xs = bytes .utf8 ys := by
  induction text generalizing ids with
  | nil => rfl
  | @cons x y xs ys pair tail ih =>
    cases ids with
    | nil => cases slots
    | cons i is =>
      have head : (x.map KBytes.len).getD 0 = (y.map String.utf8ByteSize).getD 0 := by
        cases x <;> cases y <;> simp [TextSlot] at pair ⊢
        rename_i raw str
        have wf := (readBinary_extent ((readBinary_iff ..).mpr slots.1.2)).1
        have same := congrArg ByteArray.size pair
        change raw.toList.length = str.utf8ByteSize at same
        rwa [KBytes.length_toList raw wf] at same
      exact congrArg₂ (· + ·) head (ih slots.2)

private theorem resize {node : Silmaril.Formats.Arrow.FieldNode} {nullable : Bool}
    {buffers : Column.Buffers} {rows out : Nat} (hr : rows ≤ limits.rows)
    (ho : out ≤ limits.outputBytes) (kind : Schema.Kind) (values : Schema.Values kind) :
    ValuesAt { limits with rows, outputBytes := out } node nullable buffers kind values ↔
      ValuesAt limits node nullable buffers kind values ∧ node.length ≤ rows ∧ bytes kind values ≤ out := by
  have raw (xs : List (Option KBytes)) :
      Column.Wire { limits with rows, outputBytes := out } node nullable buffers xs ↔
        Column.Wire limits node nullable buffers xs ∧ node.length ≤ rows ∧ Column.valueByteCount xs ≤ out := by
    constructor
    · rintro ⟨⟨r, rest⟩, slots, n, o⟩
      exact ⟨⟨⟨r.trans hr, rest⟩, slots, n, o.trans ho⟩, r, o⟩
    · rintro ⟨⟨⟨_, rest⟩, slots, n, _⟩, r, o⟩
      exact ⟨⟨r, rest⟩, slots, n, o⟩
  cases kind
  · exact raw values
  · constructor
    · rintro ⟨xs, wire, text⟩
      obtain ⟨full, r, o⟩ := (raw xs).mp wire
      exact ⟨⟨xs, full, text⟩, r, (text_cost text full.2.1) ▸ o⟩
    · rintro ⟨⟨xs, wire, text⟩, r, o⟩
      exact ⟨xs, (raw xs).mpr ⟨wire, r, (text_cost text wire.2.1).symm ▸ o⟩, text⟩

public theorem remaining_iff {rows out : Nat} (hr : rows ≤ limits.rows) (ho : out ≤ limits.outputBytes) :
    BlockAt ipc { limits with rows, outputBytes := out } input f b rec ↔
      BlockAt ipc limits input f b rec ∧ rec.node.length ≤ rows ∧ rec.output ≤ out := by
  constructor
  · rintro ⟨size, w, values, slots, rfl⟩
    obtain ⟨full, r, o⟩ := (resize hr ho ..).mp slots
    exact ⟨⟨size, w, values, full, rfl⟩, r, o⟩
  · rintro ⟨⟨size, w, values, slots, rfl⟩, r, o⟩
    exact ⟨size, w, values, (resize hr ho ..).mpr ⟨slots, r, o⟩, rfl⟩

private theorem text_counts {xs : List (Option KBytes)} {ys : List (Option String)}
    (text : List.Forall₂ TextSlot xs ys) :
    xs.countP Option.isNone = ys.countP Option.isNone := by
  induction text with
  | nil => rfl
  | @cons x y _ _ h _ ih =>
    cases x <;> cases y <;> simp [TextSlot] at h <;> simp [ih]

private theorem slot_counts {node : Silmaril.Formats.Arrow.FieldNode} {nullable : Bool}
    {buffers : Column.Buffers} {kind : Schema.Kind} {values : Schema.Values kind}
    (h : ValuesAt limits node nullable buffers kind values) :
    counts kind values = (node.length, node.nullCount) := by
  cases kind
  · obtain ⟨_, len, nulls, _⟩ := Column.readBinary_bounds ((Column.readBinary_iff ..).mpr h)
    exact Prod.ext len nulls
  · obtain ⟨xs, wire, text⟩ := h
    obtain ⟨_, len, nulls, _⟩ := Column.readBinary_bounds ((Column.readBinary_iff ..).mpr wire)
    exact Prod.ext (text.length_eq.symm.trans len) ((text_counts text).symm.trans nulls)

public theorem storage (h : BlockAt ipc limits input f b rec) :
    rec.block = b ∧ rec.field = f ∧
    counts rec.field.kind rec.values = (rec.node.length, rec.node.nullCount) ∧
    (input.slice (b.offset + 8) (b.metadataLength - 8)).readLE rec.countOffset 8 = some rec.data.length ∧
    Silmaril.Formats.Arrow.BuffersFit b.bodyLength 0 (rec.validity :: rec.views :: rec.data) := by
  obtain ⟨_, w, values, slots, rfl⟩ := h
  refine ⟨rfl, rfl, slot_counts slots, ?_, ?_⟩
  · simpa [original] using w.frame.metadata.countWord
  · simpa [original, Batch.descriptors, KBytes.len_slice] using w.frame.layout

public theorem count_refusal {size length rows total first n : Nat}
    (wf : input.wf = true) (env : Silmaril.Formats.Arrow.EnvelopeWire ipc input.toList b.offset (.metadata size))
    (extent : 8 + size = b.metadataLength)
    (w : VectorsAt ipc (input.slice (b.offset + 8) size) length rows total first)
    (word : (input.slice (b.offset + 8) size).readLE first 8 = some n)
    (bad : ¬ (n < 2^63 ∧ n ≤ limits.dataBuffers ∧ total = 2 + n)) :
    readBlock ipc limits input f b = .error (.metadata
      (if 2^63 ≤ n then .negativeCount else if limits.dataBuffers < n then .dataBufferLimit
        else .descriptorCount (2 + n) total)) := by
  have envelope := (Silmaril.Formats.Arrow.readEnvelope_iff _ _ _ _ wf).mpr env
  simp [readBlock, envelope, extent, count_error w word bad, Except.mapError, bind, Except.bind]

end Silmaril.Proofs.Formats.Feather.V2.ByteView.File

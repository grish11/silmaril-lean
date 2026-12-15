module

public import Silmaril.Formats.Parquet.DictionaryChunk.V2.Snappy.Defs
public import Silmaril.Formats.Parquet.Date.Leaf.Dictionary.Snappy.Defs
import all Silmaril.Proofs.Formats.Parquet.DictionaryChunk.V2.Fallback.Admission
import Silmaril.Formats.Parquet.Page.Checksum.Thms
import Silmaril.Formats.Parquet.PageBody.Thms
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Thms
import Silmaril.Formats.Parquet.DictionaryIndex.Thms
import Silmaril.Formats.Parquet.FlatPage.Thms

namespace Silmaril.Proofs.Formats.Parquet.DictionaryChunk.V2.Snappy

open Silmaril.Formats Silmaril.Formats.Parquet
open DictionaryChunk DictionaryChunk.V2.Snappy
open Date.Leaf.Dictionary.Snappy (readEntries dictionaryBounds)

variable {l : Limits} {s : Bytes} {d : Dictionary} {layout : FlatPage.Layout} {b : Data}

-- The existing signed-word reader needs no DATE annotation or leaf binding.
public theorem entries (w : Entries l s d) (extent : Page.Checksum.PayloadWithin s d.frame) :
    readEntries { toLimits := l } s d.frame = .ok d.entries.toList := by
  let bounds := dictionaryBounds { toLimits := l } d.frame
  obtain ⟨sorted, kind⟩ := w.header
  obtain ⟨raw, snappy, wire⟩ := w.words
  have check : Page.Checksum.verify bounds.compressedLimit s d.frame = .ok .absent :=
    Page.Checksum.verify_absent_iff.mpr ⟨w.stored, extent, w.crc⟩
  have len : raw.length = d.frame.value.uncompressedSize := by
    rw [FlatColumn.Expanded.plainInt32_length wire, Array.length_toList, w.size]
  have expand : Payload.decode bounds Payload.Codec.snappy.id
      (Page.Checksum.payloadBytes s d.frame).toList = .ok raw :=
    PageBody.decode_snappy_iff.mpr ⟨snappy, by rw [Bytes.length_toList]; exact (Page.Checksum.payload_exact extent).2,
      w.stored, len, w.expanded⟩
  have words := (FlatColumn.Expanded.plainInt32_iff_decode raw d.entries.toList).mp wire
  rw [Array.length_toList] at words
  have cap : ¬ bounds.outputLimit < bounds.expectedSize := Nat.not_lt.mpr w.expanded
  unfold bounds at cap check expand
  simp [readEntries, kind, Nat.not_lt.mpr w.count, cap, check, expand, words, Except.mapError, bind, Except.bind]

public theorem holds (w : b.Wire l s layout d.entries) :
    PageBody.Holds 1 b.sizes (b.page layout).params.version (body s b.frame).toList
      (.v2 b.definitions.toList b.expanded) ∧ PageBody.Fits l.scalar b.sizes := by
  refine ⟨⟨_, _, 0, b.definitions.length, some b.compressed, rfl, ?_, ?_, ?_, b.stored, w.payload, ?_⟩,
    w.storedLimit, w.expandedLimit⟩
  · simp [Data.sizes]
  · simp [Data.sizes]
  · simp
  · refine ⟨by simp [Data.sizes], by simp [Data.sizes], if b.compressed then .snappy else .uncompressed, ?_,
      w.suffix⟩
    cases b.compressed <;> rfl

public theorem prepare (w : b.Wire l s layout d.entries) :
    ScalarPage.prepareFor b.tag (b.page layout).params l.scalar (body s b.frame) =
      .ok ⟨b.slots.map Option.isSome, .ofList b.expanded⟩ :=
  Fallback.prepareBody .snappy b.tag b.compressed (.inr rfl) w.suffix w.payload w.mask
    w.storedWidth w.expandedWidth w.storedLimit w.expandedLimit w.count w.slots w.levels

public theorem page (w : b.Wire l s layout d.entries) :
    (Internal.dataParameters layout b.frame.value).map (fun p => { p with codec := 1 }) =
      .ok (b.page layout).params ∧
    Internal.decodePage l s (some d) (b.page layout) = .ok b.slots := by
  constructor
  · rw [w.header]
    rfl
  · have ready := prepare w
    have count := (Fallback.counts b.slots).1
    have tag : (b.page layout).params.encoding = b.tag := rfl
    rcases w.values with ⟨plain, words⟩ | ⟨ids, width, runs, indices, bytes, bits, cap, n, small, hybrid, _, lookup⟩
    · rw [plain] at ready
      have values := (FlatColumn.Expanded.plainInt32_iff_decode _ _).mp words
      have fill := FlatPage.reconstruct_ok_iff.mpr (show b.slots.map Option.isSome = _ ∧
        b.slots.filterMap id = _ from ⟨rfl, rfl⟩)
      simp only [Internal.decodePage, tag, plain, ↓reduceIte, ScalarPage.decode, ScalarPage.prepare,
        show (b.page layout).frame = b.frame from rfl, ready, ScalarPage.Kind.readPlain, count,
        values, fill, bind, Except.bind, Except.mapError]
    · have read := DictionaryIndex.readIndices_ok_iff.mpr ⟨cap, width, runs, bytes, bits, small, n, hybrid⟩
      have decoded : DictionaryIndex.decode d.entries (b.page layout).params l.scalar l.indices
          (body s b.frame) = .ok b.slots := by
        refine DictionaryIndex.decode_ok_iff.mpr ⟨.inl (tag.trans ids), _, indices, ready, ?_, rfl, lookup⟩
        simpa only [count] using read
      simp [Internal.decodePage, tag, ids, show (b.page layout).frame = b.frame from rfl, decoded, Except.mapError]

end Silmaril.Proofs.Formats.Parquet.DictionaryChunk.V2.Snappy

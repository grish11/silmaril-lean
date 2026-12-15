module

public import Silmaril.Formats.Parquet.DictionaryChunk.V2.Defs
public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.Defs
import Silmaril.Formats.Parquet.DictionaryIndex.Thms
import Silmaril.Proofs.Formats.Parquet.DictionaryChunk.V2.Fallback.Admission

namespace Silmaril.Proofs.Formats.Parquet.DictionaryChunk.V2

open Silmaril.Formats Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.DictionaryChunk Silmaril.Formats.Parquet.DictionaryChunk.V2

variable {l : Limits} {s : Bytes} {layout : FlatPage.Layout} {d : Dictionary} {b : Block}

public theorem indices {entries : Array Int32} (w : b.Wire s layout entries) (fits : b.Fits l) :
    DictionaryIndex.readIndices l.indices (b.slots.filterMap id).length
      (.ofList (b.width :: b.runs)) = .ok b.indices ∧
    b.indices.length = (b.slots.filterMap id).length ∧ ∀ i ∈ b.indices, i < entries.size := by
  refine ⟨DictionaryIndex.readIndices_ok_iff.mpr ?_, ?_, ?_⟩
  · have := (Fallback.counts b.slots).2
    have := fits.count
    exact ⟨by simpa using fits.bytes, b.width, b.runs, by simp, w.width, by omega, fits.values, w.ids⟩
  · simpa using congrArg List.length w.lookup
  · exact fun _ mem => DictionaryIndex.select_indices_lt (DictionaryIndex.select_ok_iff.mpr w.lookup) mem

private theorem prepare (w : b.Wire s layout d.entries) (fits : b.Fits l) :
    ScalarPage.prepareFor 8 (b.page layout).params l.scalar (body s b.frame) =
      .ok ⟨b.slots.map Option.isSome, .ofList (b.width :: b.runs)⟩ :=
  Fallback.prepare 8 b.isCompressed w.payload w.mask fits.size fits.stored fits.expanded
    fits.count fits.slots fits.levels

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
      simpa only [(Fallback.counts b.slots).1] using (indices w fits).1
    change (DictionaryIndex.decode _ _ _ _ (body s b.frame)).mapError _ = _
    rw [decode]
    rfl

variable {footerStart rows : Nat} {field : FlatScan.Field} {column : Footer.ColumnMetadata}
  {span : Footer.Span} {blocks : List Block}

private theorem chunk (w : ColumnWire l s footerStart field rows column span d blocks) :
    DictionaryChunk.read l s footerStart field rows column =
      .ok ⟨span, some d, blocks.map (·.page field.layout)⟩ ∧
    DictionaryChunk.scanColumn l s footerStart field rows column = .ok (blocks.flatMap Block.slots) := by
  apply Fallback.chunk (Fallback.leading w) w.total
  intro b mem
  obtain ⟨admit, decode⟩ := page (w.data b mem) (w.dataLimits b mem)
  exact ⟨admit, decode, rfl, Fallback.required (w.data b mem).mask⟩

public theorem read (w : ColumnWire l s footerStart field rows column span d blocks) :
    DictionaryChunk.read l s footerStart field rows column =
      .ok ⟨span, some d, blocks.map (·.page field.layout)⟩ :=
  (chunk w).1

public theorem scanColumn (w : ColumnWire l s footerStart field rows column span d blocks) :
    DictionaryChunk.scanColumn l s footerStart field rows column = .ok (blocks.flatMap Block.slots) :=
  (chunk w).2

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

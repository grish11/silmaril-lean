module

public import Silmaril.Formats.Parquet.DictionaryChunk.V2.Fallback.Defs
public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.Defs
import Silmaril.Formats.Parquet.DictionaryChunk.V2.Thms
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Thms
import Silmaril.Formats.Parquet.FlatPage.Thms
import Silmaril.Proofs.Formats.Parquet.DictionaryChunk.V2.Fallback.Admission

namespace Silmaril.Proofs.Formats.Parquet.DictionaryChunk.V2.Fallback

open Silmaril.Formats Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.DictionaryChunk Silmaril.Formats.Parquet.DictionaryChunk.V2.Fallback

variable {l : Limits} {s : Bytes} {layout : FlatPage.Layout} {b : PlainBlock}

public theorem plain (w : b.Wire s layout) (fits : b.Fits l) (dict : Option Dictionary) :
    Internal.admitData l layout dict b.frame = .ok (b.page layout) ∧
    Internal.decodePage l s dict (b.page layout) = .ok b.slots := by
  constructor
  · simp [Internal.admitData, Internal.dataParameters, w.header, PlainBlock.detail, PlainBlock.page,
      Nat.not_lt.mpr fits.stored, Nat.not_lt.mpr fits.expanded, bind, Except.bind]
  · have ready : ScalarPage.prepare (b.page layout).params l.scalar (body s b.frame) =
        .ok ⟨b.slots.map Option.isSome, .ofList b.words⟩ :=
      prepare 0 b.isCompressed w.payload w.mask fits.size fits.stored fits.expanded
        fits.count fits.slots fits.levels
    have values := (FlatColumn.Expanded.plainInt32_iff_decode _ _).mp w.values
    have fill := FlatPage.reconstruct_ok_iff.mpr (show b.slots.map Option.isSome = _ ∧
      b.slots.filterMap id = _ from ⟨rfl, rfl⟩)
    change (ScalarPage.decode .int32 _ _ (body s b.frame)).mapError _ = _
    simp only [ScalarPage.decode, ready, ScalarPage.Kind.readPlain, (counts b.slots).1, values,
      fill, bind, Except.bind, Except.mapError]

variable {footerStart rows : Nat} {field : FlatScan.Field} {column : Footer.ColumnMetadata}
  {span : Footer.Span} {d : Dictionary} {blocks : List Data}

public theorem of_indexed {bs : List V2.Block} (w : V2.ColumnWire l s footerStart field rows column span d bs) :
    ColumnWire l s footerStart field rows column span d (bs.map Data.indexed) := by
  constructor
  · rw [List.map_map]
    exact leading w
  · rw [List.forall_mem_map]
    exact w.data
  · rw [List.flatMap_map]
    exact w.total
  · rw [List.forall_mem_map]
    exact w.dataLimits

public theorem read (w : ColumnWire l s footerStart field rows column span d blocks) :
    DictionaryChunk.read l s footerStart field rows column =
      .ok ⟨span, some d, blocks.map (Data.page field.layout)⟩ ∧
    DictionaryChunk.scanColumn l s footerStart field rows column = .ok (blocks.flatMap Data.slots) := by
  apply chunk w.first w.total
  intro p mem
  have wire := w.data p mem
  have fits := w.dataLimits p mem
  cases p with
  | indexed b =>
    obtain ⟨admit, decode⟩ := V2.decodePage_wire wire fits
    exact ⟨admit, decode, rfl, required wire.mask⟩
  | plain b =>
    obtain ⟨admit, decode⟩ := plain wire fits (some d)
    exact ⟨admit, decode, rfl, required wire.mask⟩

public theorem readColumn {limits : Snapshot.FlatInt32Dictionary.Limits} {c : Footer.ColumnChunk}
    (w : ColumnWire limits.dictionary s footerStart field rows c.metadata span d blocks) :
    ∃ values, Snapshot.FlatInt32Dictionary.Internal.readColumn limits s footerStart field rows c =
      .ok values ∧ values.cells.toList = blocks.flatMap Data.slots := by
  let xs := blocks.flatMap Data.slots
  have size : xs.toArray.size = rows := by simpa [xs] using w.total
  refine ⟨⟨xs.toArray, size⟩, ?_, by simp [xs]⟩
  simp [Snapshot.FlatInt32Dictionary.Internal.readColumn, w.first.path, w.first.physical, w.first.count,
    w.first.codec, w.first.leading, (read w).2, w.total, Except.mapError, bind, Except.bind, xs]

end Silmaril.Proofs.Formats.Parquet.DictionaryChunk.V2.Fallback

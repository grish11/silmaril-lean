module

public import Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Defs

@[expose] public section

namespace Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.ByteArray

/-- A codec-0 flat V2 PLAIN body. The definition section ends exactly
at the declared offset. Either compression flag leaves the suffix raw. -/
def Sections (layout : FlatColumn.Layout) (source : Bytes) (frame : Page.Frame)
    (mask : List Bool) (scalars : List UInt8) : Prop :=
  ∃ (info : Page.DataV2) (flat : FlatPage.Layout) (definitions : Bytes),
    frame.value.kind = .dataV2 info ∧ info.encoding = 0 ∧
    frame.value.compressedSize = frame.value.uncompressedSize ∧
    (FlatColumn.frameBody source frame).length = frame.value.compressedSize ∧
    info.repetitionBytes = 0 ∧ info.numRows = info.numValues ∧
    mask.length = info.numValues ∧ mask.count false = info.numNulls ∧
    definitions.length = info.definitionBytes ∧
    (FlatColumn.frameBody source frame).toList = definitions.toList ++ scalars ∧
    layout.levels.layout? = some flat ∧ FlatPage.MaskWire flat info.numValues definitions mask

/-- Only present slots contribute a length word and opaque payload. -/
def slotWire (slots : List (Option Bytes)) : List UInt8 :=
  Plain.ByteArray.wire (slots.filterMap id)

/-- Meaning of the complete body at a given frame. Serialized header
evidence is supplied separately by the chunk's wire chain. -/
def FrameSlots (layout : FlatColumn.Layout) (source : Bytes) (frame : Page.Frame)
    (slots : List (Option Bytes)) : Prop :=
  Sections layout source frame (slots.map Option.isSome) (slotWire slots) ∧
    ∀ v ∈ slots.filterMap id, v.length < Plain.ByteArray.lengthLimit

end Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.ByteArray

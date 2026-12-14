module

public import Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.ByteArray.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.Defs
public import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Defs
import Silmaril.Proofs.Formats.Parquet.Int32ByteArrayGroup.V2Plain.ByteArray

public section

namespace Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.ByteArray

variable {limits : Limits} {layout : FlatColumn.Layout} {source : Bytes} {frame : Page.Frame}
  {leaf : Footer.SchemaElement} {metadata : Footer.ColumnMetadata} {mask : List Bool}
  {scalars : List UInt8} {slots : List (Option Bytes)}

/-- A slot boundary splits the value suffix without changing the order. -/
theorem slotWire_append (xs ys : List (Option Bytes)) :
    slotWire (xs ++ ys) = slotWire xs ++ slotWire ys := by
  simp only [slotWire, List.filterMap_append, Plain.ByteArray.wire, List.flatMap_append]

/-- A zero definition level contributes a row and no PLAIN bytes. -/
theorem slotWire_null (rest : List (Option Bytes)) :
    (none :: rest).map Option.isSome = false :: rest.map Option.isSome ∧
      slotWire (none :: rest) = slotWire rest := ⟨rfl, rfl⟩

/-- A present empty value consumes its four-byte little-endian length. -/
theorem slotWire_empty (rest : List (Option Bytes)) :
    (some Bytes.empty :: rest).map Option.isSome = true :: rest.map Option.isSome ∧
      slotWire (some Bytes.empty :: rest) = [0, 0, 0, 0] ++ slotWire rest := ⟨rfl, rfl⟩

/-- For witnessed sections, these bounds and exact projections characterize
callback success. The page bound also covers the whole PLAIN suffix. -/
theorem decodeByteArray_iff (codec : metadata.codec = 0) (sections : Sections layout source frame mask scalars) :
    decodeByteArray limits layout leaf metadata frame.value (FlatColumn.frameBody source frame) = .ok slots ↔
      PageFits limits.column frame.value ∧ slots.map Option.isSome = mask ∧ scalars = slotWire slots ∧
        ∀ v ∈ slots.filterMap id, v.length < Plain.ByteArray.lengthLimit ∧ v.length ≤ limits.maxValueBytes :=
  Proofs.Formats.Parquet.Int32ByteArrayGroup.V2Plain.ByteArray.decodeByteArray_iff codec sections

/-- If the extra bytes are inside the declared body and the caps hold,
the callback reports the specific PLAIN trailing-bytes error. -/
theorem decodeByteArray_trailing {extra : List UInt8} (codec : metadata.codec = 0)
    (sections : Sections layout source frame (slots.map Option.isSome) (slotWire slots ++ extra))
    (fits : PageFits limits.column frame.value) (nonempty : extra ≠ [])
    (caps : ∀ v ∈ slots.filterMap id, v.length < Plain.ByteArray.lengthLimit ∧ v.length ≤ limits.maxValueBytes) :
    decodeByteArray limits layout leaf metadata frame.value (FlatColumn.frameBody source frame) =
      .error (.scalar (.plain .trailingBytes)) :=
  Proofs.Formats.Parquet.Int32ByteArrayGroup.V2Plain.ByteArray.decodeByteArray_trailing codec sections fits nonempty caps

/-- An independent page supplies the callback and length evidence used by
the ordered whole-file relation. -/
theorem callbackWire (codec : metadata.codec = 0) (witness : FrameSlots layout source frame slots)
    (fits : PageFits limits.column frame.value) (cap : ∀ v ∈ slots.filterMap id, v.length ≤ limits.maxValueBytes) :
    FlatColumn.CallbackWire (decodeByteArray limits layout) leaf metadata source frame slots :=
  Proofs.Formats.Parquet.Int32ByteArrayGroup.V2Plain.ByteArray.callbackWire codec witness fits cap

/-- A required page has a present value at every position. -/
theorem FrameSlots.required (witness : FrameSlots .required source frame slots) :
    slots.map Option.isSome = List.replicate slots.length true :=
  Proofs.Formats.Parquet.Int32ByteArrayGroup.V2Plain.ByteArray.required witness

/-- The same frame within page bounds has at most one ordered slot list,
independently of the configured per-value limit. -/
theorem FrameSlots.unique {other : List (Option Bytes)} {bounds : FlatColumn.Limits}
    (fits : PageFits bounds frame.value) (a : FrameSlots layout source frame slots)
    (b : FrameSlots layout source frame other) : slots = other :=
  Proofs.Formats.Parquet.Int32ByteArrayGroup.V2Plain.ByteArray.unique fits a b

/-- Lift byte-bound frames to the BYTE_ARRAY premise of the mixed ordered
relation. The group length counts nulls. This supplies column evidence
and makes no assertion about opening a file or admitting column policy. -/
theorem columnWire {snapshot : Snapshot.Checked} {name : String}
    (binding : FlatColumn.Binding snapshot ⟨name, .byteArray, layout⟩)
    {index : Nat} {group : Footer.RowGroup} {c : Footer.ColumnChunk} {span : Footer.Span}
    {frames : List Page.Frame} {pages : List (List (Option Bytes))}
    (groupAt : snapshot.groupAt index = some group)
    (columnAt : group.columns[binding.columnOrdinal]? = some c)
    (path : c.metadata.pathInSchema = [name]) (physical : c.metadata.physicalType = .byteArray)
    (rows : c.metadata.numValues = group.numRows) (codec : c.metadata.codec = 0)
    (extent : Page.columnSpan snapshot.footer.start c.metadata = some span)
    (framed : Page.HeaderWire.ChunkFrames limits.column.framing snapshot.bytes span frames)
    (witnesses : List.Forall₂ (fun f xs => FrameSlots layout snapshot.bytes f xs ∧
      PageFits limits.column f.value ∧ ∀ v ∈ xs.filterMap id, v.length ≤ limits.maxValueBytes) frames pages)
    (count : pages.flatten.length = group.numRows.toNat) :
    WholeFile.Ordered.ColumnWire limits index group (name, .byteArray layout) binding pages.flatten :=
  Proofs.Formats.Parquet.Int32ByteArrayGroup.V2Plain.ByteArray.columnWire
    binding groupAt columnAt path physical rows codec extent framed witnesses count

end Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.ByteArray

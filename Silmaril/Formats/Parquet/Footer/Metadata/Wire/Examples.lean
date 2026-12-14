module

public import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Thms
public import Silmaril.Formats.Parquet.Footer.Metadata.Examples
import all Silmaril.Formats.Parquet.Footer.Metadata.Examples
import Silmaril.Formats.ThriftCompact.Wire.Thms

/-! Typed projection at the original y column metadata spans. -/

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.OrderedInt32.Examples

open ThriftCompact ThriftCompact.Wire Footer.Wire

private theorem pathWire : ListWire footerReader .binary (TextWire footerReader) [24, 1, 121] ["y"] := by
  refine ⟨[24], [1, 121], rfl, .short rfl rfl (by decide), .cons (bytes := [1, 121]) ?_ .nil, by decide⟩
  have utf8 : (Bytes.mk "y".toUTF8).toList = [121] := by decide +kernel
  simp only [TextWire, utf8]
  exact ⟨.binary (lengthBytes := [1]) (.last 1 (by decide)) (by decide) (by decide), by decide⟩

/-- Field 3 is a one-component UTF-8 path, ending at the codec field. -/
theorem yTypedPath : readPath footerReader 55 = .ok (["y"], 58) :=
  readPath_wire (suffix := footerBytes.drop 58) pathWire (by rw [slice]; rfl)

private theorem atY {α : Type} {id : Int} {type : ValueType} {wire : List UInt8 → α → Prop}
    {value : α} (start : Nat) (bytes : List UInt8)
    (span : yMetadataSpans.filter (·.id == id) = [⟨id, .payload type, start, start + bytes.length⟩])
    (pos : footerBytes.drop start = bytes ++ footerBytes.drop (start + bytes.length))
    (body : wire bytes value) : FieldAt footerReader yMetadataSpans id type wire value :=
  ⟨start, bytes, _, span, by rw [slice]; exact pos, body⟩

/-- Physical type code 1, encoding IDs 0 and 3, codec 0, two slots,
both sizes 27 and page offset 52. The four optional fields are absent. -/
theorem yColumnFields : Int32ColumnFields footerReader yMetadataSpans (column "y" 52).metadata := by
  refine ⟨rfl, atY 49 [2] rfl rfl ?_,
    atY 51 [37, 0, 6] rfl rfl ⟨[37], [0, 6], rfl, .short rfl rfl (by decide), encodingWire, by decide⟩,
    atY 55 [24, 1, 121] rfl rfl pathWire, atY 59 [0] rfl rfl ?_, atY 61 [4] rfl rfl ?_,
    atY 63 [54] rfl rfl ?_, atY 65 [54] rfl rfl ?_, atY 67 [104] rfl rfl ?_, rfl, rfl, rfl, rfl⟩
  all_goals exact .int _ (VarintWire.single (by decide) (by decide)) (by decide) (by decide)

/-- The reader returns the fixture's entire typed record and leaves the
enclosing ColumnChunk STOP at 69 unread. -/
theorem yTypedMetadata : readColumnMetadata footerReader 48 = .ok ((column "y" 52).metadata, 69) :=
  readColumnMetadata_wire (reader := footerReader) (suffix := footerBytes.drop 69)
    rfl (yMetadataWire 30) (by decide) (by rw [slice]; rfl) yColumnFields

end Silmaril.Formats.Parquet.FlatColumn.Expanded.OrderedInt32.Examples

namespace Silmaril.Formats.Parquet.Footer.Wire

open ThriftCompact ThriftCompact.Wire Traversal

/-- The path reader counts bytes. An empty component and a two-byte
character both survive at the exact binary and collection caps. -/
theorem pathComponents :
    let r : Reader := ⟨.ofList [0x28, 0, 2, 0xc3, 0xa9, 0xff],
      { maxBinaryBytes := 2, maxCollectionSize := 2 }, .canonical⟩
    readPath r 0 = .ok (["", "é"], 5) := by
  intro r
  have wire : ListWire r .binary (TextWire r) [0x28, 0, 2, 0xc3, 0xa9] ["", "é"] := by
    refine ⟨[0x28], [0, 2, 0xc3, 0xa9], rfl, .short rfl rfl (by decide),
      .cons (bytes := [0]) ?_ (.cons (bytes := [2, 0xc3, 0xa9]) ?_ .nil), by decide⟩
    · have utf8 : (Bytes.mk "".toUTF8).toList = [] := by decide +kernel
      simp only [TextWire, utf8]
      exact ⟨.binary (lengthBytes := [0]) (.last 0 (by decide)) (by decide) (by decide), by decide⟩
    · have utf8 : (Bytes.mk "é".toUTF8).toList = [0xc3, 0xa9] := by decide +kernel
      simp only [TextWire, utf8]
      exact ⟨.binary (lengthBytes := [2]) (.last 2 (by decide)) (by decide) (by decide), by decide⟩
  exact readPath_wire (suffix := [0xff]) wire (by simp [r])

end Silmaril.Formats.Parquet.Footer.Wire

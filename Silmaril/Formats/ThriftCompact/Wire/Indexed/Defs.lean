module

public import Silmaril.Formats.ThriftCompact.Wire.Defs
public import Silmaril.Formats.ThriftCompact.Wire.Collection.Defs

public section

namespace Silmaril.Formats.ThriftCompact.Wire

/-- A nonrecursive field rule for a header and its exact payload at the remaining traversal depth.
Lists have a separate collection header inside their payload. Their elements
use `PayloadWire`, so struct elements cannot themselves contain lists. -/
inductive FieldWire (mode : VarintMode) (limits : Traversal.Limits) :
    Nat → Int → Int → List UInt8 → List UInt8 → FieldType → Prop where
  | value {depth previous id header payload} {v : Value}
      (head : FieldHeaderWire mode previous header id v.tag)
      (body : PayloadWire mode payload v) (fits : Value.Fits limits depth v) :
      FieldWire mode limits depth previous id header payload v.fieldType
  | list {depth previous id header listHeader body type} {xs : List Value}
      (head : FieldHeaderWire mode previous header id 9)
      (collection : CollectionHeaderWire mode type listHeader xs.length)
      (items : ItemsWire (PayloadWire mode) body xs)
      (count : xs.length ≤ limits.maxCollectionSize)
      (elements : ∀ v ∈ xs, v.fieldType = .payload type ∧ Value.Fits limits depth v) :
      FieldWire mode limits (depth + 1) previous id header (listHeader ++ body) (.payload .list)

mutual
  /-- A contiguous sequence through STOP. Each absolute, half-open span
  excludes the field header. The next field starts at the payload end and
  inherits the current ID for delta decoding. -/
  inductive IndexedFieldsWire (mode : VarintMode) (limits : Traversal.Limits) :
      Nat → Int → Nat → List UInt8 → List Traversal.Field → Prop where
    | stop {depth previous offset} : IndexedFieldsWire mode limits depth previous offset [0] []
    | cons {depth previous offset id header payload type rest spans}
        (head : IndexedFieldWire mode limits depth previous offset id header payload type)
        (tail : IndexedFieldsWire mode limits depth id (offset + header.length + payload.length) rest spans) :
        IndexedFieldsWire mode limits depth previous offset (header ++ payload ++ rest)
          (⟨id, type, offset + header.length, offset + header.length + payload.length⟩ :: spans)

  /-- Recursively index a struct field or a list of structs at its actual
  source cursor. Each container consumes one level of depth. -/
  inductive IndexedFieldWire (mode : VarintMode) (limits : Traversal.Limits) :
      Nat → Int → Nat → Int → List UInt8 → List UInt8 → FieldType → Prop where
    | base {depth previous offset id header payload type}
        (wire : FieldWire mode limits depth previous id header payload type) :
        IndexedFieldWire mode limits depth previous offset id header payload type
    | struct {depth previous offset id header payload spans}
        (head : FieldHeaderWire mode previous header id 12)
        (body : IndexedFieldsWire mode limits depth 0 (offset + header.length) payload spans)
        (count : spans.length ≤ limits.maxStructFields) :
        IndexedFieldWire mode limits (depth + 1) previous offset id header payload (.payload .struct)
    | structList {depth previous offset id header listHeader payload groups}
        (head : FieldHeaderWire mode previous header id 9)
        (collection : CollectionHeaderWire mode .struct listHeader groups.length)
        (items : IndexedStructsWire mode limits depth (offset + header.length + listHeader.length) payload groups)
        (count : groups.length ≤ limits.maxCollectionSize) :
        IndexedFieldWire mode limits (depth + 1) previous offset id header (listHeader ++ payload) (.payload .list)

  /-- Each element starts with field ID zero and a fresh field budget.
  Its STOP is part of its bytes. The next element begins immediately after it. -/
  inductive IndexedStructsWire (mode : VarintMode) (limits : Traversal.Limits) :
      Nat → Nat → List UInt8 → List (List Traversal.Field) → Prop where
    | nil {depth offset} : IndexedStructsWire mode limits depth offset [] []
    | cons {depth offset bytes spans rest groups}
        (head : IndexedFieldsWire mode limits depth 0 offset bytes spans)
        (count : spans.length ≤ limits.maxStructFields)
        (tail : IndexedStructsWire mode limits (depth + 1) (offset + bytes.length) rest groups) :
        IndexedStructsWire mode limits (depth + 1) offset (bytes ++ rest) (spans :: groups)
end

/-- Use a scalar or homogeneous list field directly. -/
theorem IndexedFieldsWire.field {mode limits depth previous offset id header payload type rest spans}
    (head : FieldWire mode limits depth previous id header payload type)
    (tail : IndexedFieldsWire mode limits depth id (offset + header.length + payload.length) rest spans) :
    IndexedFieldsWire mode limits depth previous offset (header ++ payload ++ rest)
      (⟨id, type, offset + header.length, offset + header.length + payload.length⟩ :: spans) :=
  .cons (.base head) tail

end Silmaril.Formats.ThriftCompact.Wire

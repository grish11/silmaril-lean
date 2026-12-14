module

public import Silmaril.Formats.ThriftCompact.Wire.Defs
public import Silmaril.Formats.ThriftCompact.Wire.Collection.Defs

public section

namespace Silmaril.Formats.ThriftCompact.Wire

/-- A field header and its exact payload at the remaining traversal depth.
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

/-- A contiguous sequence through STOP. Each absolute, half-open span
excludes the field header. The next field starts at the payload end and
inherits the current ID for delta decoding. -/
inductive IndexedFieldsWire (mode : VarintMode) (limits : Traversal.Limits) (depth : Nat) :
    Int → Nat → List UInt8 → List Traversal.Field → Prop where
  | stop {previous offset} : IndexedFieldsWire mode limits depth previous offset [0] []
  | field {previous offset id header payload type rest spans}
      (head : FieldWire mode limits depth previous id header payload type)
      (tail : IndexedFieldsWire mode limits depth id (offset + header.length + payload.length) rest spans) :
      IndexedFieldsWire mode limits depth previous offset (header ++ payload ++ rest)
        (⟨id, type, offset + header.length, offset + header.length + payload.length⟩ :: spans)

end Silmaril.Formats.ThriftCompact.Wire
